import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGUE2Dilation
import RiemannResearch.Analysis.DyadicGUE2Tests
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # A reverse dilation between the quadratic and quartic exponents

The upper comparison has the small triangle first. Increasing the scale
contracts the quadratic upper bound by 4/c. Decreasing it contracts
the quartic lower error by c/16. The choice c = 8 balances the rates.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open DyadicAnchoredSinePairs
open DyadicGapVarianceDuality (triangle triangleDefect sineTriangle
  sineTriangle_bounds sineTriangle_le_quartic triangle_limit_of_variance fixedWidth_variance_iff)

def reverseDefect (c T r : ℝ) := c * triangleDefect T r - triangleDefect T (2*r)

def ReverseUpper (c : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, reverseDefect c T r ≤ ε

theorem reverse_upper_iterate {c : ℝ} (hc : 4 < c) (h : ReverseUpper c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, triangleDefect T r ≤
        (4/c)^n * (C*((r:ℝ)+(r:ℝ)^2)) + ε := by
  obtain ⟨C,hC,hb⟩ := triangle_envelope
  have hc0 : 0 < c := by linarith
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero =>
    intro r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [hb r hp.le] with T ht
    rw [triangleDefect,pow_zero,one_mul]
    linarith only [ht,he,(sineTriangle_bounds hp.le).1]
  | succ n ih =>
    intro r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [h r hr ε he,ih (2*r) (by positivity) ε he] with T ht hu
    unfold reverseDefect at ht
    push_cast at hu
    apply (mul_le_mul_iff_of_pos_left hc0).mp
    rw [mul_add,pow_succ,← mul_assoc,
      show c * ((4/c)^n * (4/c)) = 4*(4/c)^n by field_simp]
    linarith only [ht,hu,he,mul_lt_mul_of_pos_right hc he,
      mul_nonneg (show 0 ≤ (4/c)^n by positivity) (mul_nonneg hC hp.le)]

theorem reverse_lower_iterate {c : ℝ} (hc : 0 < c) (h : ReverseUpper c) (n : ℕ) :
    ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      -triangleDefect T r ≤ (c/16)^n * (Real.pi^2 * (r:ℝ)^4 / 18) + ε := by
  induction n with
  | zero =>
    intro r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards with T
    rw [triangleDefect,pow_zero,one_mul]
    linarith only [triangle_nonneg T r, sineTriangle_le_quartic hp.le,he]
  | succ n ih =>
    intro r hr ε he
    filter_upwards [h (r/2) (by positivity) _ (half_pos he),
      ih (r/2) (by positivity) (ε/(2*c)) (by positivity)] with T ht hl
    unfold reverseDefect at ht
    push_cast at ht hl
    rw [show 2*((r:ℝ)/2)=(r:ℝ) by ring] at ht
    have hm := mul_le_mul_of_nonneg_left hl hc.le
    rw [mul_add,show c * (ε/(2*c)) = ε/2 by field_simp] at hm
    rw [pow_succ]
    linarith only [ht,hm]

theorem dyadicGUE2_iff_reverseUpper {c : ℝ} (h4 : 4 < c) (h16 : c < 16) :
    DyadicGUE2 ↔ ReverseUpper c := by
  have hc : 0 < c := by linarith
  rw [dyadicGUE2_iff_rationalVarianceLaw]
  constructor
  · intro hv r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    have ht (u : ℝ) (hu : 0 < u) :
        Tendsto (fun T => triangleDefect T u) atTop (𝓝 0) := by
      simpa only [triangleDefect,sub_self] using
        (triangle_limit_of_variance hv hu).sub_const (sineTriangle u)
    have hd := ((ht r hp).const_mul c).sub (ht (2*r) (by positivity))
    rw [mul_zero,sub_zero] at hd
    exact (hd.eventually_lt_const he).mono fun _ h => h.le
  · intro h r hr
    obtain ⟨C,_,ha⟩ := reverse_upper_iterate h4 h
    apply (fixedWidth_variance_iff (by exact_mod_cast hr.le : (0:ℝ) ≤ r)).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 4/c) ((div_lt_one hc).mpr h4)).mul_const
        (C*((r:ℝ)+(r:ℝ)^2))
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ c/16) ((div_lt_one (by norm_num : (0:ℝ) < 16)).mpr h16)).mul_const
        (Real.pi^2 * (r:ℝ)^4 / 18)
    rw [zero_mul] at hu hl
    obtain ⟨n,hn⟩ := (hu.eventually_lt_const (half_pos he)).exists
    obtain ⟨m,hm⟩ := (hl.eventually_lt_const (half_pos he)).exists
    filter_upwards [ha n r hr _ (half_pos he),reverse_lower_iterate hc h m r hr _ (half_pos he)]
      with T ht hs
    rw [Real.dist_eq,abs_lt]
    unfold triangleDefect at ht hs
    constructor <;> linarith only [ht,hs,hn,hm]

end RiemannResearch.Analysis.ExactDyadicUnfolding
