import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided separated-window comparison for actual projected ordinates

Source: the projected-zeros argument, 14 December 2026. The proof here uses
two geometric contractions. For the analytic input underlying the upper
envelope see Goldston, Lee, Schettler and Suriajaya, arXiv:2503.15449,
Propositions 1 and 2, and Arias de Reyna and Rodgers, arXiv:2311.13441,
Theorem 34. Neither the envelope nor the separated-window lower bound
is assumed as an axiom. The latter remains an open arithmetic problem.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate DyadicPrimeGapZeroMode MontgomeryPositiveGap
open ActualZeroCollisionCertificate

/-- Twice the product of the two disjoint window counts after integration
over the starting point and division by the number of labels. -/
def separatedContrast (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (3 * r) - 2 * f (2 * r) + f r

theorem separatedContrast_tent {r d : ℝ} (hr : 0 ≤ r) :
    separatedContrast (fun u => tent u d) r = max (r - |d - 2 * r|) 0 := by
  unfold separatedContrast tent
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

/-- The ties have zero weight in this exact sum. -/
theorem separatedContrast_eq_sum (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    separatedContrast (triangle T) r =
    (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
      max (r - abs (|scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)| -
        2 * r)) 0) / ((ranks T).card : ℝ) := by
  simp_rw [← separatedContrast_tent hr]
  simp only [separatedContrast, triangle, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, add_div, mul_div_assoc]

/-- The one-sided comparison at each fixed positive rational radius. -/
def SeparatedWindowLower : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    separatedContrast sineTriangle r ≤ separatedContrast (triangle T) r + ε

/-- The constant is uniform in the fixed radius, the height threshold may depend on it. -/
def TriangleSqrtUpper : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℚ, 0 < q → ∀ᶠ T : ℝ in atTop,
    triangle T q - sineTriangle q ≤ A * Real.sqrt q

private def err (T : ℝ) (q : ℚ) := triangle T q - sineTriangle q

private theorem two_scale (h : SeparatedWindowLower) (r : ℚ) (hr : 0 < r)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 2 * err T (2*r) ≤ err T (3*r) + err T r + ε := by
  filter_upwards [h r hr ε he] with T hT
  unfold separatedContrast at hT
  unfold err
  push_cast
  linarith only [hT]

private theorem upper_step (h : SeparatedWindowLower) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, err T q ≤ A * Real.sqrt q + ε) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, err T q ≤ (99/100 * A) * Real.sqrt q + ε := by
  intro q hq ε he
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hs₁ : Real.sqrt (((3*(q/2) : ℚ) : ℝ)) ≤ 5/4 * Real.sqrt q := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · push_cast
      nlinarith [Real.sq_sqrt hp.le]
  have hs₂ : Real.sqrt (((q/2 : ℚ) : ℝ)) ≤ 18/25 * Real.sqrt q := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · push_cast
      nlinarith [Real.sq_sqrt hp.le]
  filter_upwards [two_scale h (q/2) (by positivity) _ (half_pos he),
    hu (3*(q/2)) (by positivity) _ (half_pos he),
    hu (q/2) (by positivity) _ (half_pos he)] with T ha hb hc
  rw [show 2 * (q / 2) = q by ring] at ha
  linarith only [ha,hb,hc,he,mul_le_mul_of_nonneg_left hs₁ hA,
    mul_le_mul_of_nonneg_left hs₂ hA,mul_nonneg hA (Real.sqrt_nonneg (q:ℝ))]

private theorem upper_zero (h : SeparatedWindowLower) (hf : TriangleSqrtUpper) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, err T q ≤ ε := by
  obtain ⟨A,hA,hb⟩ := hf
  have it (n : ℕ) : ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, err T q ≤ ((99/100)^n*A) * Real.sqrt q + ε := by
    induction n with
    | zero =>
      intro q hq ε he
      filter_upwards [hb q hq] with T ht
      simpa only [pow_zero,one_mul,err] using (ht.trans (le_add_of_nonneg_right he.le))
    | succ n ih =>
      simp only [pow_succ', mul_assoc (99/100:ℝ) ((99/100)^n) A]
      exact upper_step h (by positivity) ih
  intro q hq ε he
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 99/100 by norm_num) (by norm_num)).mul_const A).mul_const (Real.sqrt q)
  simp only [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [it n q hq _ (half_pos he)] with T hT
  change (99/100:ℝ)^n * A * Real.sqrt q < ε/2 at hn
  linarith only [hT,hn]

/-- One separated tent at each rational scale recovers the entire variance law. -/
theorem rationalVarianceLaw_of_separated (h : SeparatedWindowLower)
    (hf : TriangleSqrtUpper) : RationalVarianceLaw := by
  have hu := upper_zero h hf
  have it (n : ℕ) : ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, -err T q ≤
        (32/81)^n * (Real.pi ^ 2 * (q:ℝ)^4 / 18) + ε := by
    induction n with
    | zero =>
      intro q hq ε he
      have hp : (0:ℝ) ≤ q := by exact_mod_cast hq.le
      filter_upwards with T
      have ht := triangle_mono T hp
      rw [triangle_zero] at ht
      simp only [pow_zero,one_mul,err]
      linarith only [ht,he,sineTriangle_le_quartic hp]
    | succ n ih =>
      intro q hq ε he
      have hd : 0 < ε / 4 := by positivity
      filter_upwards [two_scale h (q/3) (by positivity) _ hd,
        hu (q/3) (by positivity) _ hd,
        ih (2*(q/3)) (by positivity) _ hd] with T ha hb hc
      rw [show 3 * (q / 3) = q by ring] at ha
      rw [pow_succ]
      push_cast at hc
      linarith only [ha,hb,hc]
  intro q hq
  apply (fixedWidth_variance_iff (by exact_mod_cast hq.le : (0:ℝ) ≤ q)).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 32/81 by norm_num) (by norm_num)).mul_const
      (Real.pi ^ 2 * (q:ℝ)^4 / 18)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [it n q hq _ (half_pos he),hu q hq _ (half_pos he)] with T hlo hhi
  rw [Real.dist_eq,abs_lt]
  change (32/81:ℝ)^n * (Real.pi ^ 2 * (q:ℝ)^4/18) < ε/2 at hn
  unfold err at hlo hhi
  constructor <;> linarith only [hlo,hhi,hn,he]

theorem separatedWindowLower_iff_variance (hf : TriangleSqrtUpper) :
    SeparatedWindowLower ↔ RationalVarianceLaw := by
  refine ⟨fun h => rationalVarianceLaw_of_separated h hf, ?_⟩
  intro hv r hr ε he
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ht : Tendsto (fun T => separatedContrast (triangle T) r) atTop
      (𝓝 (separatedContrast sineTriangle r)) :=
    ((triangle_limit_of_variance hv (r := 3 * (r:ℝ)) (by positivity)).sub
      ((triangle_limit_of_variance hv (r := 2 * (r:ℝ)) (by positivity)).const_mul 2)).add
        (triangle_limit_of_variance hv hr')
  filter_upwards [Metric.tendsto_nhds.mp ht ε he] with T hT
  rw [Real.dist_eq,abs_lt] at hT
  linarith only [hT.1]

theorem pcc_and_density_one_of_separated (h : SeparatedWindowLower)
    (hf : TriangleSqrtUpper) :
    PositiveGapPCC ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T):ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T):ℝ)) atTop (𝓝 1) :=
  pcc_and_density_one_of_rational_variance (rationalVarianceLaw_of_separated h hf)

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.pcc_and_density_one_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_and_density_one_of_separated

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.separatedWindowLower_iff_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separatedWindowLower_iff_variance

end RiemannResearch.Analysis.DyadicGapVarianceDuality
