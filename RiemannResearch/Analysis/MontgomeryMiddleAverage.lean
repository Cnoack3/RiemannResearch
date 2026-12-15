import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryIntegratedGapDensity
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryGapPrescribedMesh
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.HighDilationBounds
import Mathlib.Tactic

/-!
# A one-sided lower test involving only the middle interval

Only rational widths are sampled. A finite mesh, chosen before taking
the height limit, turns the sharp comparison into a signed comparison
of the two integrated deficits. There is no joint limit in height and
mesh size.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

def middleModel (r : ℝ) := sineGapMass (2*r) - sineGapMass r

def MiddleLower : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    middleModel q ≤ middleMass T q + ε

def AveragedMiddleLower : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    integratedGapDeficit T (2*q) ≤ integratedGapDeficit T q + ε

theorem PositiveGapPCC.middleLower (h : PositiveGapPCC) : MiddleLower := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hh : (q:ℝ) ≤ 2*q := by linarith
  filter_upwards [h q (2*q) hr hh (ε/2) (half_pos he)] with T ht
  unfold middleMass middleModel
  linarith only [(abs_le.mp (ht q ⟨le_rfl,hh⟩)).2,
    (abs_le.mp (ht (2*q) ⟨hh,le_rfl⟩)).1]

def meshDeficit (T r : ℝ) (n : ℕ) :=
  (2 / (n:ℝ)) * ∑ k ∈ Finset.range n,
    (sineGapMass ((k:ℝ)*(r/n)) - positiveGapMass T ((k:ℝ)*(r/n)))

theorem meshDeficit_eq (T : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    meshDeficit T r n = (2/r) * (gapMeshSum sineGapMass r n -
      gapMeshSum (positiveGapMass T) r n) := by
  rw [meshDeficit,Finset.sum_sub_distrib,gapMeshSum,gapMeshSum,← mul_sub,← mul_assoc]
  rw [show 2/r*(r/n) = 2/(n:ℝ) by field_simp]

theorem meshDeficit_bounds {T r : ℝ} (ht : 1 < T) (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    -(2/(n:ℝ))*positiveGapMass T r ≤ integratedGapDeficit T r - meshDeficit T r n ∧
    integratedGapDeficit T r - meshDeficit T r n ≤ 2/(n:ℝ)*sineGapMass r := by
  have hg := integral_sub_gapMeshSum_bounds sineGapMass_mono hr.le hn
  have hp := integral_sub_gapMeshSum_bounds (positiveGapMass_mono ht) hr.le hn
  rw [show sineGapMass 0 = 0 by simp [sineGapMass],sub_zero] at hg
  rw [meshDeficit_eq T hr,integratedGapDeficit,← mul_sub]
  have hmul : 2/(n:ℝ) = 2/r*(r/n) := by field_simp
  rw [hmul,neg_mul,mul_assoc,mul_assoc,← mul_neg]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hp.2,hg.1,mul_nonneg (by positivity : 0 ≤ r/(n:ℝ))
      (positiveGapMass_nonneg ht 0)]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hp.1,hg.2]

theorem MiddleLower.mesh (h : MiddleLower) (q : ℚ) (hq : 0 < q) {ε : ℝ} (he : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    ∀ᶠ T : ℝ in atTop, meshDeficit T (2*q) n - meshDeficit T q n ≤ 2*ε := by
  have hr (k : ℕ) : ∀ᶠ T : ℝ in atTop,
      middleModel (k*((q:ℝ)/n)) ≤ middleMass T (k*((q:ℝ)/n)) + ε := by
    by_cases hk : k = 0
    · subst k
      simp [middleModel,middleMass,he.le]
    have hk' := Nat.pos_of_ne_zero hk
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_div] using
      h ((k:ℚ)*(q/n)) (by positivity) ε he
  filter_upwards [(Filter.eventually_all_finset (Finset.range n)).mpr
    (fun k _ => hr k)] with T ht
  rw [meshDeficit,meshDeficit,← mul_sub,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ : ℕ => ε) ?_) (by positivity : 0 ≤ 2/(n:ℝ))).trans ?_
  · intro k hk
    have hu := ht k hk
    unfold middleModel middleMass at hu
    rw [show (k:ℝ)*(2*q/n) = 2*(k*((q:ℝ)/n)) by ring]
    linarith only [hu]
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact le_of_eq (by field_simp)

theorem MiddleLower.averaged (h : MiddleLower) : AveragedMiddleLower := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨C,hc,hb⟩ := energy_envelope
  let K := 2*C*(1+(q:ℝ))
  have hu : ∀ᶠ T : ℝ in atTop, positiveGapMass T q ≤ K := by
    filter_upwards [hb (2*q) (by positivity),eventually_gt_atTop (1:ℝ)] with T hT ht
    have hp := positiveGapMass_le_of_window ht hr.le (show (q:ℝ) ≤ 2*q by linarith)
    change _ ≤ unfoldedWindowEnergy T (2*q) at hp
    apply (mul_le_mul_iff_right₀ hr).mp
    unfold K
    linarith only [hp,hT,mul_nonneg hc hr.le]
  have hx : Tendsto (fun n : ℕ => (2/(n:ℝ))*(K+sineGapMass (2*q))) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (2:ℝ)).mul_const
      (K+sineGapMass (2*q))
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hx.eventually_le_const (half_pos he))).exists
  filter_upwards [hu,h.mesh q hq (show 0 < ε/4 by positivity) hn,
    eventually_gt_atTop (1:ℝ)] with T hp hm ht
  have hf := (meshDeficit_bounds ht hr hn).1
  have hg := (meshDeficit_bounds ht (show 0 < 2*(q:ℝ) by positivity) hn).2
  linarith only [hf,hg,hm,hn',mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 2/(n:ℝ))]

end RiemannResearch.Analysis.MontgomeryPositiveGap
