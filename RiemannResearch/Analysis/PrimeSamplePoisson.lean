import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeSamplePoisson
open SelbergSharp

/-! Weighted Poisson square, as in the supplied Prime Samples and Poisson
Peaks, p. 4. Integrating a pair of Poisson kernels against the weight
(1/4 + t²)⁻¹ gives the following rational function, with factor 2y/π
included. The integral expansion itself is an analytic hypothesis.
The width-one expansion already controls the whole small-width limit. -/

def pDen (a y : ℝ) : ℝ := a^2 + (1/2 + y)^2

def pNum (a b y : ℝ) : ℝ :=
  (a^2 + b^2)/2 + y*(a-b)^2 + 2*(1/2+2*y)*(1/2+y)^2

def pRes (a b y : ℝ) : ℝ := 4*y^2 / ((a-b)^2 + 4*y^2)

def pKernel (a b y : ℝ) : ℝ :=
  pRes a b y * (pNum a b y / (pDen a y * pDen b y))

private theorem pDen_pos (a : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 < pDen a y := by
  unfold pDen
  positivity

private theorem pNum_mono (a b : ℝ) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    pNum a b y ≤ pNum a b 1 := by
  unfold pNum
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  · exact mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by norm_num)

private theorem pRes_mono (a b : ℝ) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    pRes a b y ≤ pRes a b 1 := by
  unfold pRes
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : y^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (a-b))]

theorem pKernel_bound (a b : ℝ) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) :
    pKernel a b y ≤ 81 * pKernel a b 1 := by
  have hd (x : ℝ) : pDen x 1 ≤ 9 * pDen x y := by
    unfold pDen
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hden : pDen a 1 * pDen b 1 ≤ 81 * (pDen a y * pDen b y) := by
    calc
      _ ≤ (9 * pDen a y) * (9 * pDen b y) :=
        mul_le_mul (hd a) (hd b) (pDen_pos b (by norm_num : (0:ℝ) ≤ 1)).le
          (mul_nonneg (by norm_num) (pDen_pos a hy.le).le)
      _ = _ := by ring
  have hn : 0 ≤ pNum a b y := by unfold pNum; positivity
  have hq : pNum a b y / (pDen a y * pDen b y) ≤
      81 * (pNum a b 1 / (pDen a 1 * pDen b 1)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos (pDen_pos _ hy.le) (pDen_pos _ hy.le))
      (mul_pos (pDen_pos _ (by norm_num)) (pDen_pos _ (by norm_num)))).mpr
    calc
      _ ≤ pNum a b 1 * (81 * (pDen a y * pDen b y)) :=
        mul_le_mul (pNum_mono a b hy h1) hden
          (mul_pos (pDen_pos _ (by norm_num)) (pDen_pos _ (by norm_num))).le
          (hn.trans (pNum_mono a b hy h1))
      _ = _ := by ring
  unfold pKernel
  rw [mul_left_comm (81:ℝ)]
  exact mul_le_mul (pRes_mono a b hy h1) hq
    (div_nonneg hn (mul_pos (pDen_pos _ hy.le) (pDen_pos _ hy.le)).le)
    (by unfold pRes; positivity)

private theorem pRatio_cont (a b : ℝ) :
    ContinuousAt (fun y => pNum a b y / (pDen a y * pDen b y)) 0 :=
  (show ContinuousAt (pNum a b) 0 by unfold pNum; fun_prop).div
    (show ContinuousAt (fun y => pDen a y * pDen b y) 0 by unfold pDen; fun_prop)
    (mul_pos (pDen_pos a le_rfl) (pDen_pos b le_rfl)).ne'

theorem pKernel_diag (a : ℝ) :
    Tendsto (pKernel a a) (𝓝[>] 0) (𝓝 (1/(1/4+a^2))) := by
  have h : Tendsto (fun y => pNum a a y / (pDen a y * pDen a y))
      (𝓝[>] 0) (𝓝 (pNum a a 0 / (pDen a 0 * pDen a 0))) :=
    (pRatio_cont a a).continuousWithinAt
  rw [show pNum a a 0 = 1/4+a^2 by unfold pNum; ring,
      show pDen a 0 = 1/4+a^2 by unfold pDen; ring,
      show (1/4+a^2)/((1/4+a^2)*(1/4+a^2)) = 1/(1/4+a^2) by field_simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp : 0 < y := hy
  simp [pKernel, pRes, div_self (show 4*y^2 ≠ 0 by positivity)]

theorem pKernel_off {a b : ℝ} (h : a ≠ b) :
    Tendsto (pKernel a b) (𝓝[>] 0) (𝓝 0) := by
  have hd : (a-b)^2 + 4*(0:ℝ)^2 ≠ 0 := by
    simpa using pow_ne_zero 2 (sub_ne_zero.mpr h)
  have hr : ContinuousAt (pRes a b) 0 :=
    (show ContinuousAt (fun y : ℝ => 4*y^2) 0 by fun_prop).div
      (show ContinuousAt (fun y : ℝ => (a-b)^2 + 4*y^2) 0 by fun_prop) hd
  have hc : ContinuousAt (pKernel a b) 0 := hr.mul (pRatio_cont a b)
  have ht : Tendsto (pKernel a b) (𝓝[>] 0) (𝓝 (pKernel a b 0)) :=
    hc.continuousWithinAt
  rwa [show pKernel a b 0 = 0 by simp [pKernel, pRes]] at ht

def poissonPair (y : ℝ) (z : ZeroPoint × ZeroPoint) : ℝ :=
  ((mult z.1 : ℝ) * mult z.2) * pKernel z.1.val.im z.2.val.im y

/-- Tannery domination by the expansion at width one. This proves
summability of squared multiplicities as part of the conclusion. -/
theorem poissonLimit (rh : RiemannHypothesis) {S : ℝ → ℝ}
    (h : ∀ y : ℝ, 0 < y → HasSum (poissonPair y) (S y)) :
    Summable energy ∧ Tendsto S (𝓝[>] 0) (𝓝 (∑' z, energy z)) := by
  classical
  let D : ZeroPoint × ZeroPoint → ℝ := fun z =>
    if z.1 = z.2 then energy z.1 else 0
  have hd (z : ZeroPoint × ZeroPoint) :
      Tendsto (fun y => poissonPair y z) (𝓝[>] 0) (𝓝 (D z)) := by
    rcases z with ⟨a,b⟩
    by_cases he : a = b
    · subst b
      have hk := (pKernel_diag a.val.im).const_mul ((mult a : ℝ) * mult a)
      have hv : (mult a : ℝ) * mult a * (1 / (1/4 + a.val.im^2)) = energy a := by
        unfold energy
        ring
      rw [hv] at hk
      simpa only [D, if_true, poissonPair] using hk
    · have hi : a.val.im ≠ b.val.im := by
        intro h'
        exact he (Subtype.ext (Complex.ext ((location rh a).trans (location rh b).symm) h'))
      simpa only [D, he, if_false, poissonPair, mul_zero] using
        (pKernel_off hi).const_mul ((mult a : ℝ) * mult b)
  have hs : Summable (fun z => 81 * poissonPair 1 z) :=
    ((h 1 (by norm_num)).mul_left 81).summable
  have hu : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ z, ‖poissonPair y z‖ ≤ 81 * poissonPair 1 z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with y hy h1
    have hp : 0 < y := hy
    have hy1 : y < 1 := h1
    intro z
    have hn : 0 ≤ poissonPair y z := by
      unfold poissonPair pKernel pRes pNum pDen
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    unfold poissonPair
    rw [mul_left_comm (81:ℝ)]
    exact mul_le_mul_of_nonneg_left (pKernel_bound _ _ hp hy1.le) (by positivity)
  have hsD : Summable D :=
    Summable.of_norm_bounded hs fun z =>
      le_of_tendsto (hd z).norm (hu.mono fun _ hy => hy z)
  have hdiag (z : ZeroPoint) : (∑' w : ZeroPoint, D (z,w)) = energy z := by
    simp [D]
  have hsum : Summable energy := by
    simpa only [hdiag] using hsD.prod
  have ht := tendsto_tsum_of_dominated_convergence hs hd hu
  rw [hsD.tsum_prod] at ht
  simp_rw [hdiag] at ht
  refine ⟨hsum, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h y hy).tsum_eq

/-- The line Poisson sum with its natural factor π. -/
def poissonLine (y t : ℝ) : ℝ :=
  ∑' z : ZeroPoint, (mult z : ℝ) * y / ((t - z.val.im)^2 + y^2)

def poissonSquare (y : ℝ) : ℝ :=
  (2*y/Real.pi) * ∫ t : ℝ, (poissonLine y t)^2 / (1/4 + t^2)

/-- The only external analytic input here is a finite-width expansion,
including convergence. It does not assert any small-width limit. -/
def PoissonExpansion : Prop :=
  ∀ y : ℝ, 0 < y → HasSum (poissonPair y) (poissonSquare y)

theorem poissonSquare_limit (rh : RiemannHypothesis) (h : PoissonExpansion) :
    Summable energy ∧ Tendsto poissonSquare (𝓝[>] 0) (𝓝 (∑' z, energy z)) :=
  poissonLimit rh h


/-- Under RH identify the strip and exclusion conventions without losing multiplicity. -/
def stripEquiv (rh : RiemannHypothesis) : ZeroPoint ≃ LiCriterion.NontrivialZero where
  toFun z := ⟨z.val, z.property.1, by rw [location rh z]; norm_num,
    by rw [location rh z]; norm_num⟩
  invFun z := ⟨z.val, z.property.1, by
    rintro ⟨n,hn⟩
    have h := congrArg Complex.re hn
    norm_num at h
    linarith [z.property.2.1, Nat.cast_nonneg (α := ℝ) n], by
    intro h
    have ht := z.property.2.2
    rw [h,Complex.one_re] at ht
    exact lt_irrefl _ ht⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Zeta23 ActualZeroReciprocalConstant

/-- Hadamard's value, specialized from the repository's complex pairing theorem. -/
theorem hadamard (rh : RiemannHypothesis) : ProductIdentity := by
  have h := paired_reciprocal_summable.hasSum
  rw [paired_reciprocal_tsum] at h
  change HasSum (fun ρ : LiCriterion.NontrivialZero => (zeroMult ρ.val : ℂ) /
    (ρ.val * (1 - ρ.val))) (reciprocalConstant : ℂ) at h
  have hp : HasSum (fun z : ZeroPoint => (mult z : ℂ) /
      (z.val * (1 - z.val))) (baseline : ℂ) := (stripEquiv rh).hasSum_iff.mpr h
  have hh : HasSum (fun z : ZeroPoint =>
      ((mult z : ℂ) / (z.val * (1 - z.val))).re) baseline := by
    simpa only [HasSum, Function.comp_def, Complex.re_sum, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hp
  refine hh.congr_fun ?_
  intro z
  have he : z.val * (1 - z.val) = ((1 / 4 + z.val.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.ofReal_re, location rh z]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.ofReal_im, location rh z]
      ring
  rw [he]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rfl

theorem xi_peak (rh : RiemannHypothesis) (z : ZeroPoint) :
    Tendsto (fun h : ℝ => h * XiOverlap.A h z.val.im) (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
  have h := XiOverlap.A_profile rh (stripEquiv rh z) 0
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), div_one] at h
  exact h

def discrepancy (x : ℝ) : ℝ := chebyshev x - x + Real.sqrt x

/-! ## Local Poisson recovery and the Mellin test
The probe is taken from *Prime samples and Poisson peaks*, pp. 4–5.
Only the direct prime series uses (6) as an input. The local pole
calculation for the actual zeta function uses RH alone. -/

/-- The full principal part, with no derivative nonvanishing assumption. -/
theorem zeta_principal_part (rh : RiemannHypothesis) (z : ZeroPoint) :
    ∃ r : ℂ → ℂ, ContinuousAt r z.val ∧ ∀ᶠ w in 𝓝 z.val, w ≠ z.val →
      deriv riemannZeta w / riemannZeta w = (mult z : ℂ) / (w - z.val) + r w := by
  obtain ⟨g,hg,hg0,hfac⟩ := (SelbergSharp.analytic z).analyticOrderAt_ne_top.mp (finite_order rh z)
  have he : riemannZeta =ᶠ[𝓝 z.val] (fun w => (w - z.val) ^ mult z * g w) := by
    exact hfac
  refine ⟨fun w => deriv g w / g w, hg.deriv.continuousAt.div hg.continuousAt hg0, ?_⟩
  have hg' : ∀ᶠ w in 𝓝 z.val, g w ≠ 0 :=
    hg.continuousAt.eventually_ne hg0
  filter_upwards [he, he.deriv, hg.eventually_analyticAt, hg'] with w hf hd hw hn
  intro hne
  have hsub : w - z.val ≠ 0 := sub_ne_zero.mpr hne
  have hd1 : HasDerivAt (fun v : ℂ => v - z.val) 1 w := (hasDerivAt_id' w).sub_const _
  have hdg : deriv (fun v : ℂ => (v - z.val)^mult z * g v) w =
      (mult z : ℂ) * (w - z.val)^(mult z - 1) * 1 * g w +
        (w - z.val)^mult z * deriv g w :=
    ((hd1.pow (mult z)).mul hw.differentiableAt.hasDerivAt).deriv
  have hm : mult z ≠ 0 := by have := mult_pos rh z; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [hd, hdg, hf]
  simp only [hk, Nat.succ_sub_one, pow_succ]
  field_simp
  <;> ring

private theorem tendsto_from_right (s : ℂ) :
    Tendsto (fun y : ℝ => s + (y : ℂ)) (𝓝[>] 0) (𝓝 s) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using
    ((Complex.continuous_ofReal.tendsto 0).comp hy).const_add s

/-- Local Poisson recovery survives every continuous correction. -/
theorem poisson_peak_corrected (rh : RiemannHypothesis) (z : ZeroPoint)
    (G : ℂ → ℂ) (hG : ContinuousAt G z.val) :
    Tendsto (fun y : ℝ => y * (deriv riemannZeta (z.val + y) / riemannZeta (z.val + y)
      + G (z.val + y)).re) (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
  obtain ⟨r,hr,hpole⟩ := zeta_principal_part rh z
  have hs := tendsto_from_right z.val
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℝ => (r (z.val + y) + G (z.val + y)).re)
      (𝓝[>] 0) (𝓝 (r z.val + G z.val).re) :=
    (Complex.continuous_re.tendsto _).comp ((hr.add hG).tendsto.comp hs)
  have hb : Tendsto (fun y : ℝ => (mult z : ℝ) + y * (r (z.val + y) + G (z.val + y)).re)
      (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
    simpa only [zero_mul, add_zero] using (hy.mul ht).const_add (mult z : ℝ)
  refine hb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hs.eventually hpole] with y hy0 h
  have hy' : y ≠ 0 := (show 0 < y from hy0).ne'
  have hne : z.val + (y : ℂ) ≠ z.val := by simpa using hy'
  have hc : (mult z : ℂ) / (y : ℂ) = (((mult z : ℝ) / y : ℝ) : ℂ) := by simp
  rw [h hne, add_sub_cancel_left, add_assoc, hc]
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [mul_add y ((mult z : ℝ) / y), mul_comm y ((mult z : ℝ) / y), div_mul_cancel₀ _ hy']

theorem zeta_poisson_peak (rh : RiemannHypothesis) (z : ZeroPoint) :
    Tendsto (fun y : ℝ => y * (deriv riemannZeta (z.val + y) /
      riemannZeta (z.val + y)).re) (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
  simpa only [add_zero] using poisson_peak_corrected rh z (fun _ => 0) continuousAt_const

/-- Ordinary primes only. The discrepancy includes the jump at p. -/
def primeMellinTerm (w : ℂ) (p : ℕ) : ℂ :=
  if p.Prime then ((Real.log p * discrepancy p : ℝ) : ℂ) / (p : ℂ) ^ (w + 1) else 0

def primeMellin (w : ℂ) : ℂ := ∑' p : ℕ, primeMellinTerm w p

/-- Local form of equation (6). HasSum includes convergence of the prime series. -/
def MellinBoundary : Prop :=
  ∀ s : ℂ, s.re = 1/2 → ∃ G : ℂ → ℂ, ContinuousAt G s ∧
    ∀ᶠ y : ℝ in 𝓝[>] 0, let w := s + (y : ℂ)
    HasSum (primeMellinTerm w)
      (-(deriv riemannZeta w / riemannZeta w) / w - 1 / (w - 1) + G w)

def mellinProbe (s : ℂ) (y : ℝ) : ℝ :=
  -y * ((s + y) * primeMellin (s + y)).re

theorem mellin_peak (rh : RiemannHypothesis) (hb : MellinBoundary) (z : ZeroPoint) :
    Tendsto (mellinProbe z.val) (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
  obtain ⟨G,hG,hA⟩ := hb z.val (location rh z)
  let R : ℂ → ℂ := fun w => w / (w - 1) - w * G w
  have h1 : z.val - 1 ≠ 0 := sub_ne_zero.mpr z.property.2.2
  have h0 : z.val ≠ 0 := by
    intro e
    have h := location rh z
    rw [e, Complex.zero_re] at h
    norm_num at h
  have hr : ContinuousAt R z.val :=
    (continuousAt_id.div (continuousAt_id.sub continuousAt_const) h1).sub
      (continuousAt_id.mul hG)
  refine (poisson_peak_corrected rh z R hr).congr' ?_
  have hs := tendsto_from_right z.val
  have hn : ∀ᶠ y : ℝ in 𝓝[>] 0, z.val + (y : ℂ) ≠ 0 :=
    hs.eventually (isOpen_ne.mem_nhds h0)
  filter_upwards [hA, hn] with y ha hw
  let w := z.val + (y : ℂ)
  have he : primeMellin w = -(deriv riemannZeta w / riemannZeta w) / w
      - 1 / (w - 1) + G w := HasSum.tsum_eq ha
  have hi (a b : ℂ) : -(w * (-a / w - 1 / (w - 1) + b)) =
      a + (w / (w - 1) - w * b) := by
    rw [mul_add, mul_sub, mul_comm w (-a / w), div_mul_cancel₀ _ (show w ≠ 0 from hw),
      mul_one_div]
    ring
  change y * (deriv riemannZeta w / riemannZeta w + (w / (w - 1) - w * G w)).re =
    -y * (w * primeMellin w).re
  rw [he, ← hi, Complex.neg_re, neg_mul, mul_neg]

/-- Open prime-only estimate, allowing a different cofinal set of widths per probe. -/
def MellinPeakCap : Prop :=
  ∀ s : ℂ, s.re = 1/2 → ∃ᶠ y : ℝ in 𝓝[>] 0, mellinProbe s y ≤ 3/2

theorem simple_of_mellin (rh : RiemannHypothesis) (hb : MellinBoundary)
    (hc : MellinPeakCap) : Simple := by
  intro s hz
  let z : ZeroPoint := ⟨s,hz⟩
  apply (mult_one_iff rh z).mp
  have hp := mult_pos rh z
  by_contra hbad
  have hm : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  have ht := (mellin_peak rh hb z).eventually
    (lt_mem_nhds (show (3 : ℝ)/2 < mult z by linarith))
  exact (hc z.val (location rh z)) (ht.mono fun _ h => not_le.mpr h)


/-- The unscaled Mellin transform is regular at a nonzero value of zeta. -/
theorem mellin_regular (hb : MellinBoundary) (s : ℂ) (hs : s.re = 1 / 2)
    (hz : riemannZeta s ≠ 0) :
    Tendsto (mellinProbe s) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hs
    norm_num at hs
  obtain ⟨G,hG,hA⟩ := hb s hs
  let F := fun w : ℂ => -(deriv riemannZeta w / riemannZeta w) / w - 1 / (w - 1) + G w
  have hz' : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta _ hs1
  have hd : ContinuousAt F s :=
    ((((hz'.deriv.continuousAt.div hz'.continuousAt hz).neg).div continuousAt_id hs0).sub
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hs1))).add hG
  have ht := tendsto_from_right s
  have hk : Tendsto (fun y : ℝ => ((s + y) * F (s + y)).re)
      (𝓝[>] 0) (𝓝 (s * F s).re) :=
    (Complex.continuous_re.tendsto _).comp (ht.mul (hd.tendsto.comp ht))
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun y : ℝ => -y * ((s + y) * F (s + y)).re)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using hy.neg.mul hk
  refine hu.congr' ?_
  filter_upwards [hA] with y ha
  have he : primeMellin (s + y) = F (s + y) := HasSum.tsum_eq ha
  rw [mellinProbe, he]

theorem mellin_cap_iff (rh : RiemannHypothesis) (hb : MellinBoundary) :
    MellinPeakCap ↔ Simple := by
  refine ⟨simple_of_mellin rh hb, ?_⟩
  intro hsimple s hs
  by_cases hz : riemannZeta s = 0
  · have hp : SelbergSharp.IsZero s := by
      refine ⟨hz, ?_, ?_⟩
      · rintro ⟨n,hn⟩
        rw [hn] at hs
        simp [Complex.mul_re] at hs
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · intro e
        rw [e, Complex.one_re] at hs
        norm_num at hs
    let z : ZeroPoint := ⟨s,hp⟩
    have hm : mult z = 1 := (mult_one_iff rh z).mpr (hsimple s hp)
    have hu := mellin_peak rh hb z
    rw [hm, Nat.cast_one] at hu
    have hlt : ∀ᶠ x in 𝓝 (1 : ℝ), x ≤ 3/2 :=
      Iic_mem_nhds (show (1 : ℝ) < 3/2 by norm_num)
    exact (hu.eventually hlt).frequently
  · have hlt : ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ 3/2 :=
      Iic_mem_nhds (show (0 : ℝ) < 3/2 by norm_num)
    exact ((mellin_regular hb s hs hz).eventually hlt).frequently


open Zeta23.XiPrime Zeta23.XiPrime.ZeroFree XiOverlap
open LiCriterion (NontrivialZero)

/-- Identify the spectral definition in the paper with the actual
completed zeta logarithmic derivative, at every positive width. -/
theorem line_xi_sum (rh : RiemannHypothesis) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasSum (fun z : ZeroPoint => (mult z : ℝ) * y / ((t - z.val.im)^2 + y^2)) (A y t) := by
  have hx : xi (point y t) ≠ 0 := fun e =>
    (right hy t).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
  have ha : HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * (y / (y^2 + (t-ρ.val.im)^2))) (A y t) := by
    rw [A,re_logDeriv_xi_eq_tsum hx]
    refine (summable_re_one_div hx).hasSum.congr_fun ?_
    intro ρ
    simp [point,Complex.normSq_apply,RH_implies_on_line rh ρ.property,pow_two]
  refine ((stripEquiv rh).hasSum_iff.mpr ha).congr_fun ?_
  intro z
  change _ = (mult z : ℝ) * (y / (y^2 + (t-z.val.im)^2))
  rw [add_comm (y^2), ← mul_div_assoc]

theorem line_eq (rh : RiemannHypothesis) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    poissonLine y t = A y t := (line_xi_sum rh hy t).tsum_eq

theorem line_hasSum (rh : RiemannHypothesis) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasSum (fun z : ZeroPoint => (mult z : ℝ) * y / ((t - z.val.im)^2 + y^2))
      (poissonLine y t) := by
  rw [line_eq rh hy]
  exact line_xi_sum rh hy t

theorem poisson_peak (rh : RiemannHypothesis) (z : ZeroPoint) :
    Tendsto (fun y : ℝ => y * poissonLine y z.val.im) (𝓝[>] 0) (𝓝 (mult z : ℝ)) := by
  refine (xi_peak rh z).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [line_eq rh (show 0 < y from hy)]

/-- Pointwise cofinal widths suffice. No bound over all heights at one
fixed width is needed. -/
def PoissonCap : Prop :=
  ∀ t : ℝ, ∃ᶠ y : ℝ in 𝓝[>] 0, y * poissonLine y t ≤ 3/2

theorem simple_of_poisson (rh : RiemannHypothesis) (h : PoissonCap) : Simple := by
  intro s hz
  let z : ZeroPoint := ⟨s,hz⟩
  apply (mult_one_iff rh z).mp
  have hp := mult_pos rh z
  by_contra hn
  have h2 : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  have ht := (poisson_peak rh z).eventually
    (lt_mem_nhds (show (3 : ℝ)/2 < mult z by linarith))
  exact (h z.val.im) (ht.mono fun _ hv => not_le.mpr hv)

theorem poisson_regular (rh : RiemannHypothesis) (t : ℝ)
    (ht : ∀ z : ZeroPoint, t ≠ z.val.im) :
    Tendsto (fun y : ℝ => y * poissonLine y t) (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ZeroPoint → ℝ := fun y z =>
    y * ((mult z : ℝ) * y / ((t-z.val.im)^2 + y^2))
  have hl (z : ZeroPoint) : Tendsto (fun y => f y z) (𝓝[>] 0) (𝓝 0) := by
    have hd : (t-z.val.im)^2 + (0:ℝ)^2 ≠ 0 := by
      simpa using pow_ne_zero 2 (sub_ne_zero.mpr (ht z))
    have hc : ContinuousAt (fun y => f y z) 0 := by
      unfold f
      fun_prop (disch := exact hd)
    simpa only [f, zero_mul] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hm := (line_hasSum rh (by norm_num : (0:ℝ) < 1) t).summable
  have hu : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ z : ZeroPoint,
      ‖f y z‖ ≤ (mult z : ℝ) * 1 / ((t-z.val.im)^2 + 1^2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with y hy
    have hp := hy.1
    have hs : y^2 ≤ 1 := by nlinarith [hy.2]
    intro z
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (mult z)) (sq_nonneg (t-z.val.im)))]
  have htend := tendsto_tsum_of_dominated_convergence hm hl hu
  simp only [tsum_zero] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((line_hasSum rh hy t).mul_left y).tsum_eq

theorem poisson_cap_iff (rh : RiemannHypothesis) : PoissonCap ↔ Simple := by
  refine ⟨simple_of_poisson rh, ?_⟩
  intro hs t
  by_cases h : ∃ z : ZeroPoint, t = z.val.im
  · obtain ⟨z,rfl⟩ := h
    have hu := poisson_peak rh z
    rw [(mult_one_iff rh z).mpr (hs _ z.property), Nat.cast_one] at hu
    exact (hu.eventually (Iic_mem_nhds (show (1 : ℝ) < 3/2 by norm_num))).frequently
  · push Not at h
    exact ((poisson_regular rh t h).eventually
      (Iic_mem_nhds (show (0 : ℝ) < 3/2 by norm_num))).frequently
open MeasureTheory

def pLineTerm (y t : ℝ) (z : ZeroPoint) : ℝ :=
  (mult z : ℝ) * y / ((t - z.val.im)^2 + y^2)

def pMixed (y : ℝ) (z : ZeroPoint × ZeroPoint) (t : ℝ) : ℝ :=
  pLineTerm y t z.1 * pLineTerm y t z.2 / (1/4+t^2)

theorem pMixed_sum (rh : RiemannHypothesis) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasSum (fun z => pMixed y z t) (poissonLine y t ^ 2 / (1/4+t^2)) := by
  have ha : HasSum (pLineTerm y t) (poissonLine y t) := line_hasSum rh hy t
  have ht := ha.summable
  have hs : Summable (fun z : ZeroPoint × ZeroPoint =>
      pLineTerm y t z.1 * pLineTerm y t z.2) := by
    have hn : 0 ≤ pLineTerm y t := by
      intro z
      change 0 ≤ pLineTerm y t z
      unfold pLineTerm
      positivity
    exact ht.mul_of_nonneg ht hn hn
  rw [sq (poissonLine y t)]
  simpa only [div_eq_mul_inv, pMixed] using
    (ha.mul ha hs).mul_right ((1/4+t^2)⁻¹)

/-- A scalar integral of two unweighted Poisson kernels. -/
def PoissonPairIntegral : Prop := ∀ y : ℝ, 0 < y → ∀ a b : ℝ,
  (2*y/Real.pi) * (∫ t : ℝ, (y / ((t-a)^2+y^2)) *
    (y / ((t-b)^2+y^2)) / (1/4+t^2)) = pKernel a b y

def PoissonIntegrable : Prop := ∀ y : ℝ, 0 < y →
  Integrable (fun t : ℝ => (poissonLine y t)^2 / (1/4+t^2))

theorem poissonExpansion_of_integral (rh : RiemannHypothesis)
    (hk : PoissonPairIntegral) (hi : PoissonIntegrable) : PoissonExpansion := by
  have h0 : HasSum (pLineTerm 1 0) (poissonLine 1 0) := line_hasSum rh (by norm_num) 0
  have hcount := h0.summable.countable_support
  have hsup : Function.support (pLineTerm 1 0) = Set.univ := by
    ext z
    have hp := mult_pos rh z
    have hn : 0 < pLineTerm 1 0 z := by unfold pLineTerm; positivity
    exact iff_of_true hn.ne' (Set.mem_univ z)
  rw [hsup] at hcount
  let : Countable ZeroPoint := Set.countable_univ_iff.mp hcount
  intro y hy
  have he : (fun z => (2*y/Real.pi) * ∫ t : ℝ, pMixed y z t) = poissonPair y := by
    funext z
    have hx : pMixed y z = fun t =>
        ((mult z.1 : ℝ) * mult z.2) *
          ((y / ((t-z.1.val.im)^2 + y^2)) * (y / ((t-z.2.val.im)^2+y^2)) / (1/4+t^2)) := by
      funext t
      unfold pMixed pLineTerm
      ring
    rw [hx, integral_const_mul, mul_left_comm, hk y hy]
    rfl
  rw [← he]
  unfold poissonSquare
  apply HasSum.mul_left
  apply hasSum_integral_of_dominated_convergence (F := pMixed y)
    (f := fun t : ℝ => (poissonLine y t)^2 / (1/4+t^2)) (pMixed y)
  · intro z
    exact (show Continuous (pMixed y z) by
      unfold pMixed pLineTerm
      fun_prop (disch := intros; positivity)).aestronglyMeasurable
  · intro z
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold pMixed pLineTerm; positivity)]
  · exact Eventually.of_forall fun t => (pMixed_sum rh hy t).summable
  · simp_rw [fun t => (pMixed_sum rh hy t).tsum_eq]
    exact hi y hy
  · exact Eventually.of_forall fun t => pMixed_sum rh hy t

/-- Equation (5), including the exact constant. The two analytic
prerequisites here concern positive widths only. -/
theorem poisson_excess (rh : RiemannHypothesis) (hk : PoissonPairIntegral)
    (hi : PoissonIntegrable) :
    ∃ d : ℝ, HasSum (fun z : ZeroPoint =>
      (mult z : ℝ) * ((mult z : ℝ)-1) / (1/4+z.val.im^2)) d ∧
      Tendsto (fun y => poissonSquare y - 2 * A (1/2+y) 0) (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨hs,ht⟩ := poissonSquare_limit rh (poissonExpansion_of_integral rh hk hi)
  have hb : HasSum mass baseline := hadamard rh
  have h0 : 2 * A (1/2) 0 = baseline := by
    apply HasSum.unique _ hb
    refine ((line_xi_sum rh (by norm_num : (0:ℝ)<1/2) 0).mul_left 2).congr_fun ?_
    intro z
    simp only [mass, zero_sub, neg_sq]
    ring
  have hh : ContinuousAt (fun y => A (1/2+y) 0) 0 := by
    have hc : ContinuousAt (fun y => point (1/2+y) 0) 0 := by unfold point; fun_prop
    have hn : xi (point (1/2+0) 0) ≠ 0 := fun he =>
      (right (by norm_num : (0:ℝ)<1/2+0) 0).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp he))
    have hlog : ContinuousAt (logDeriv xi) (point (1/2+0) 0) :=
      (xiDeriv_analyticAt _).continuousAt.div (xi_analyticAt _).continuousAt hn
    have hcomp : ContinuousAt (fun y => logDeriv xi (point (1/2+y) 0)) 0 :=
      hlog.comp (f := fun y => point (1/2+y) 0) hc
    exact Complex.continuous_re.continuousAt.comp hcomp
  have hb' : Tendsto (fun y : ℝ => 2 * A (1/2+y) 0) (𝓝[>] 0) (𝓝 baseline) := by
    simpa only [add_zero,h0] using (hh.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).const_mul 2
  exact ⟨_,(hs.hasSum.sub hb).congr_fun (fun z => (excess_exact z).symm),ht.sub hb'⟩

/-- Limiting upper bound on the weighted integral, sampled along any
sequence of widths tending to zero. -/
def PoissonSquareCap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ y : ℝ in 𝓝[>] 0, poissonSquare y ≤ baseline + ε

theorem poisson_square_iff (rh : RiemannHypothesis) (hk : PoissonPairIntegral)
    (hi : PoissonIntegrable) : PoissonSquareCap ↔ Simple := by
  classical
  obtain ⟨hs,ht⟩ := poissonSquare_limit rh (poissonExpansion_of_integral rh hk hi)
  have hb : HasSum mass baseline := hadamard rh
  constructor
  · intro hu s hz
    let z : ZeroPoint := ⟨s,hz⟩
    apply (mult_one_iff rh z).mp
    have hp := mult_pos rh z
    by_contra hn
    have hm : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
    have hpos : 0 < energy z - mass z := by
      rw [excess_exact]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have hsum : HasSum (fun w => energy w - mass w) ((∑' w,energy w) - baseline) :=
      hs.hasSum.sub hb
    have he := hsum.summable.le_tsum z (fun w _ => excess_nonneg rh w)
    rw [hsum.tsum_eq] at he
    have hh := ht.eventually (lt_mem_nhds
      (show baseline + (energy z - mass z)/2 < ∑' w, energy w by linarith))
    exact (hu _ (half_pos hpos)) (hh.mono fun _ h => not_le.mpr h)
  · intro hsimp ε hε
    have he : energy = mass := by
      funext z
      simp [energy,mass,(mult_one_iff rh z).mpr (hsimp _ z.property)]
    rw [he,hb.tsum_eq] at ht
    exact (ht.eventually (Iic_mem_nhds (show baseline < baseline+ε by linarith))).frequently

/-- The pointwise limits of Poisson smoothing and of the repository's
divided differences of absolutely convergent prime-power series agree.
No Mellin boundary or mean-square hypothesis is needed. -/
theorem common_limit (rh : RiemannHypothesis) (t : ℝ) :
    Tendsto (fun y : ℝ => y * poissonLine y t) (𝓝[>] 0)
      (𝓝 (PrimeMultiplicity.atom t)) ∧
    Tendsto (fun n : ℕ => PrimeMultiplicity.row n 1 t) atTop
      (𝓝 (PrimeMultiplicity.atom t)) := by
  refine ⟨?_, PrimeMultiplicity.row_limit rh t⟩
  by_cases hz : ∃ z : ZeroPoint, t = z.val.im
  · obtain ⟨z,rfl⟩ := hz
    let w := stripEquiv rh z
    have h : z.val.im = w.val.im := rfl
    unfold PrimeMultiplicity.atom
    rw [tsum_eq_single w, if_pos h]
    · exact poisson_peak rh z
    intro v hv
    apply if_neg
    intro he
    exact hv (Subtype.ext (Complex.ext
      ((RH_implies_on_line rh v.property).trans (RH_implies_on_line rh w.property).symm)
      (he.symm.trans h)))
  · push Not at hz
    have ht (v : NontrivialZero) : t ≠ v.val.im := hz ((stripEquiv rh).symm v)
    simpa [PrimeMultiplicity.atom,ht] using poisson_regular rh t hz

/-- This cap only uses arithmetic evaluations with real part at least 3/2.
One finite order of divided differences per real center suffices. -/
def PrimePowerCap : Prop :=
  ∀ t : ℝ, ∃ n : ℕ, PrimeMultiplicity.row n 1 t ≤ 3/2

theorem powers_iff (rh : RiemannHypothesis) : PrimePowerCap ↔ Simple := by
  constructor
  · intro h s hs
    let z : ZeroPoint := ⟨s,hs⟩
    obtain ⟨n,hn⟩ := h z.val.im
    have hle : (mult z : ℝ) ≤ 3/2 :=
      (PrimeMultiplicity.mult_le_row rh n (stripEquiv rh z)).trans hn
    apply (mult_one_iff rh z).mp
    have hp := mult_pos rh z
    by_contra hm
    have h2 : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
    linarith
  · intro hs t
    obtain ⟨hy,hn⟩ := common_limit rh t
    have hu : PrimeMultiplicity.atom t < 3/2 := by
      by_cases hz : ∃ z : ZeroPoint, t = z.val.im
      · obtain ⟨z,rfl⟩ := hz
        rw [tendsto_nhds_unique hy (poisson_peak rh z), (mult_one_iff rh z).mpr
          (hs _ z.property)]
        norm_num
      · push Not at hz
        rw [tendsto_nhds_unique hy (poisson_regular rh t hz)]
        norm_num
    exact (hn.eventually (Iic_mem_nhds hu)).exists

theorem powers_iff_poisson (rh : RiemannHypothesis) :
    PrimePowerCap ↔ PoissonCap :=
  (powers_iff rh).trans (poisson_cap_iff rh).symm
end RiemannResearch.Analysis.PrimeSamplePoisson
end
