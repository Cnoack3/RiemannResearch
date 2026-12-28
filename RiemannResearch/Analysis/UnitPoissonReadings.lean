import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.GramPoissonWindow
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.XiOverlapKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit coefficients in the width-one Poisson test

Source: user-provided argument, *Prime powers, zeta ordinates and the
twin-prime surplus*, p. 12, criterion (G). The estimate below compares
nearby centers by relative error before taking the exponential. It is
uniform even for arbitrarily large total multiplicity.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap PoissonWindow

/-- The paper uses the unit-mass kernel. -/
def basis (q : Center) := Probe.atom (loc q) 1 (1 / Real.pi) one_pos (by positivity)

private theorem relative {a b : ℝ} (h : |a-b| ≤ 1 / 4) :
    |K 1 a - K 1 b| ≤ 2*|a-b| * K 1 b := by
  have hm : |a+b| ≤ 2*(1+a^2) := by
    rw [abs_le] at h ⊢
    constructor <;> nlinarith [sq_nonneg (a-1/2),sq_nonneg (a+1/2)]
  have hs : |b^2-a^2| ≤ |a-b| * (2*(1+a^2)) := by
    rw [show b^2-a^2 = (b-a)*(a+b) by ring,abs_mul,abs_sub_comm b a]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have he : K 1 a - K 1 b = (b^2-a^2)/((1+a^2)*(1+b^2)) := by
    unfold K
    field_simp <;> ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (1+a^2)*(1+b^2)),K,one_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  apply hs.trans
  exact le_of_eq (by field_simp <;> ring)

private theorem weighted_relative (q r : Center) (h : |loc q - loc r| ≤ 1 / 4)
    (z m : ℝ) (hm : 0 ≤ m) :
    |m * (basis q).test z - m * (basis r).test z| ≤
      2*|loc q - loc r| * (m * (basis r).test z) := by
  have he : loc q - z - (loc r - z) = loc q - loc r := by ring
  have ht := relative (a := loc q - z) (b := loc r - z) (by rwa [he])
  rw [he] at ht
  simp only [basis,Probe.test,← mul_sub,abs_mul,abs_of_nonneg hm,
    abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  calc
    _ ≤ m * (1 / Real.pi * (2*|loc q - loc r| * K 1 (loc r - z))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hm
    _ = _ := by ring

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (X : Cloud Ω ι)

def readings (μ : Measure Ω) : Readings Ω where
  μ := μ
  sample u q := ⟨Real.exp (-X.value (basis q) u), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (X.value_nonneg _ _))⟩
  meas := measurable_pi_lambda _ fun q => (X.measurable_value (basis q)).neg.exp.subtype_mk

theorem readings_valid {μ : Measure Ω} (hp : IsProbabilityMeasure μ) (hf : X.finite μ) :
    (readings X μ).Valid := by
  refine ⟨hp, fun q r h => ?_⟩
  change ∀ᵐ u ∂μ, |Real.exp (-X.value (basis q) u) - Real.exp (-X.value (basis r) u)| ≤ _
  filter_upwards [hf (basis q),hf (basis r)] with u hq hr
  let d := 2 * |loc q - loc r|
  have hd : d ≤ 1/2 := by unfold d; linarith
  have hb : |X.value (basis q) u - X.value (basis r) u| ≤ d * X.value (basis r) u := by
    have hh (i : ι) := weighted_relative q r h (X.x u i) (X.mass i)
      (zero_le_one.trans (X.one_le i))
    rw [Cloud.value, Cloud.value, ← hq.tsum_sub hr, ← tsum_mul_left, abs_le]
    constructor
    · rw [← tsum_neg]
      exact (hr.mul_left d).neg.tsum_le_tsum (fun i => (abs_le.mp (hh i)).1) (hq.sub hr)
    · exact (hq.sub hr).tsum_le_tsum (fun i => (abs_le.mp (hh i)).2) (hr.mul_left d)
  have ht := GramPoisson.exp_stability (X.value_nonneg _ _) (by unfold d; positivity) hd hb
  exact ht.trans (le_of_eq (by unfold d; ring))

variable {J : Type}

/-- The Laplace test for a finite indexed family. Repetitions are allowed. -/
def transform (μ : Measure Ω) (Y : Ω → Center → ℝ)
    (s : Finset J) (q : J → Center) (w : J → ℝ) :=
  ∫ u, Real.exp (-(∑ i ∈ s, w i * Y u (q i))) ∂μ

def response (u : Ω) (q : Center) := X.value (basis q) u

theorem unit_transform (μ : Measure Ω) (s : Finset Center) :
    transform μ (response X) s id (fun _ => 1) = (readings X μ).avg (product s) := by
  unfold transform Readings.avg
  apply integral_congr_ae
  filter_upwards with u
  simp only [one_mul,id_eq,← Finset.sum_neg_distrib,Real.exp_sum,product_apply]
  rfl

def weighted (s : Finset J) (q : J → Center) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    C(Cube, ℝ) :=
  ⟨fun z => ∏ i ∈ s, coord (q i) z ^ w i, continuous_finsetProd _ fun i _ =>
    (coord (q i)).continuous.rpow_const (fun _ => Or.inr (hw i))⟩

theorem weighted_transform (μ : Measure Ω) (s : Finset J) (q : J → Center) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    transform μ (response X) s q w = (readings X μ).avg (weighted s q w hw) := by
  unfold transform Readings.avg
  apply integral_congr_ae
  filter_upwards with u
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  change Real.exp (-(w i * response X u (q i))) = Real.exp (-response X u (q i)) ^ w i
  rw [← Real.exp_mul,neg_mul,mul_comm]

end RiemannResearch.Analysis.UnitProbe
