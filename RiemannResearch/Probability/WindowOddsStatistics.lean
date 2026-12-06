import RiemannResearch.LinearAlgebra.WindowCompressionOdds
import RiemannResearch.Probability.ContinuousProjectionCompression
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Void determinants and number variance under a Rayleigh odds comparison

For a finite projection DPP, the compression eigenvalues are the Bernoulli
parameters of its window count. The void determinant and the variance can
therefore be compared factor by factor. The power bounds use Bernoulli's
inequality with a real exponent. The odds argument was proposed in the
research discussion of 5 December 2026. The count interpretation uses
Hough, Krishnapur, Peres and Virág, Probability Surveys 3 (2006), Theorem 7.
-/

noncomputable section
open Matrix RHLinalg Finset Filter
open scoped ComplexOrder BigOperators Topology
namespace RiemannResearch.WindowComparison

/-- Change of a Bernoulli parameter controlled by its original variance. -/
theorem OddsBounds.displacement {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    |q - p| ≤ (K - 1) * (p * (1 - p)) := by
  rcases le_total p q with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    calc
      q - p ≤ (K - 1) * p * (1 - q) := by linarith only [h.upper_cross]
      _ ≤ (K - 1) * p * (1 - p) := mul_le_mul_of_nonneg_left (sub_le_sub_left hle _)
        (mul_nonneg (sub_nonneg.mpr hK) h.left_mem.1)
      _ = _ := by ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    calc
      -(q - p) ≤ (K - 1) * q * (1 - p) := by linarith only [h.lower_cross]
      _ ≤ (K - 1) * p * (1 - p) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hK)) (sub_nonneg.mpr h.left_mem.2)
      _ = _ := by ring

private theorem bernoulli_variance_upper {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    q * (1 - q) ≤ K * (p * (1 - p)) := by
  have hl : |1 - p - q| ≤ 1 := abs_le.mpr ⟨by linarith [h.left_mem.2, h.right_mem.2],
    by linarith [h.left_mem.1, h.right_mem.1]⟩
  have e : q * (1 - q) - p * (1 - p) ≤ |q - p| := calc
    _ = (q - p) * (1 - p - q) := by ring
    _ ≤ |(q - p) * (1 - p - q)| := le_abs_self _
    _ = |q - p| * |1 - p - q| := abs_mul _ _
    _ ≤ |q - p| * 1 := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = _ := mul_one _
  linarith only [e, h.displacement hK]

theorem OddsBounds.variance {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    K⁻¹ * (p * (1 - p)) ≤ q * (1 - q) ∧ q * (1 - q) ≤ K * (p * (1 - p)) := by
  refine ⟨?_, bernoulli_variance_upper h hK⟩
  rw [inv_mul_eq_div, div_le_iff₀ (zero_lt_one.trans_le hK), mul_comm (q * (1 - q))]
  exact bernoulli_variance_upper h.symm hK

private theorem survival_power_lower {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    (1 - p) ^ K ≤ 1 - q := by
  have hk := zero_lt_one.trans_le hK
  rcases lt_or_eq_of_le h.left_mem.2 with hp | hp
  · have hq := lt_of_le_of_ne h.right_mem.2 (fun he => hp.ne (h.endpoints.2.mpr he))
    have ep : 1 + p / (1 - p) = (1 - p)⁻¹ := by field_simp [hp.ne']; ring
    have eq' : 1 + q / (1 - q) = (1 - q)⁻¹ := by field_simp [hq.ne']; ring
    have he : (1 - q)⁻¹ ≤ ((1 - p) ^ K)⁻¹ := calc
      _ = 1 + q / (1 - q) := eq'.symm
      _ ≤ 1 + K * (p / (1 - p)) := add_le_add_right (h.interior_odds hk hp).2 _
      _ ≤ (1 + p / (1 - p)) ^ K := one_add_mul_self_le_rpow_one_add
        (by linarith [div_nonneg h.left_mem.1 (sub_pos.mpr hp).le]) hK
      _ = _ := by rw [ep, Real.inv_rpow (sub_pos.mpr hp).le]
    exact (by
      have hh := (div_le_div_iff₀ (sub_pos.mpr hq) (Real.rpow_pos_of_pos (sub_pos.mpr hp) K)).mp
        (show 1 / (1 - q) ≤ 1 / ((1 - p) ^ K) by simpa only [one_div] using he)
      simpa only [one_mul] using hh)
  · rw [hp, sub_self, Real.zero_rpow hk.ne']
    exact sub_nonneg.mpr h.right_mem.2

theorem OddsBounds.survival_power {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    (1 - p) ^ K ≤ 1 - q ∧ 1 - q ≤ (1 - p) ^ (K⁻¹) := by
  refine ⟨survival_power_lower h hK, ?_⟩
  have hk := zero_lt_one.trans_le hK
  have hn := sub_nonneg.mpr h.right_mem.2
  have u := Real.rpow_le_rpow (Real.rpow_nonneg hn K)
    (survival_power_lower h.symm hK) (inv_pos.mpr hk).le
  simpa only [Real.rpow_rpow_inv hn hk.ne'] using u

/-- Independent thinning on both sides preserves the same odds comparison. -/
theorem OddsBounds.thin {K p q t : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : OddsBounds K (t * p) (t * q) := by
  have oneSide {p q : ℝ} (h : OddsBounds K p q) :
      t * q * (1 - t * p) ≤ K * (t * p) * (1 - t * q) := by
    have hqp : q ≤ K * p := by
      rcases le_total q p with l | l
      · exact l.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) h.left_mem.1])
      · have hu := h.displacement hK
        rw [abs_of_nonneg (sub_nonneg.mpr l)] at hu
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg p)]
    have e := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hqp))
      (mul_nonneg ht.1 (sub_nonneg.mpr h.upper_cross))
    nlinarith only [mul_nonneg ht.1 e]
  have mem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : t * x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 hx.1, (mul_le_mul ht.2 hx.2 hx.1 zero_le_one).trans_eq (one_mul _)⟩
  exact ⟨mem p h.left_mem, mem q h.right_mem, oneSide h, oneSide h.symm⟩

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def voidDet (A : Mat ι) : ℝ := (1 - A).det.re

def windowVariance (A : Mat ι) : ℝ := (A.trace - (A * A).trace).re

/-- The complex determinant itself equals the real void product. -/
theorem det_one_sub_eq_survival_product {A : Mat ι} (h : A.IsHermitian) :
    (1 - A).det = ((∏ i, (1 - h.eigenvalues i) : ℝ) : ℂ) := by
  simpa [Complex.ofReal_prod, sub_eq_add_neg] using h.det_one_add_smul_eq_prod_complex (-1)

theorem voidDet_eq_product {A : Mat ι} (h : A.IsHermitian) :
    voidDet A = ∏ i, (1 - h.eigenvalues i) := by
  rw [voidDet, det_one_sub_eq_survival_product h, Complex.ofReal_re]

theorem windowVariance_eq_sum {A : Mat ι} (h : A.IsHermitian) :
    windowVariance A = ∑ i, h.eigenvalues i * (1 - h.eigenvalues i) := by
  rw [windowVariance, h.trace_sub_square_eq_sum_eigenvalue_variance, Complex.ofReal_re]

/-- Real powers of the hole determinant, with a unit eigenvalue allowed. -/
theorem void_det_odds_bounds {A B : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ j, OddsBounds K (a.eigenvalues₀ j) (b.eigenvalues₀ j)) :
    (voidDet A) ^ K ≤ voidDet B ∧ voidDet B ≤ (voidDet A) ^ (K⁻¹) := by
  have he (i : ι) : OddsBounds K (a.eigenvalues i) (b.eigenvalues i) :=
    h ((eigEquiv (n := ι)).symm i)
  have hn : ∀ i ∈ univ, 0 ≤ 1 - a.eigenvalues i := fun i _ => sub_nonneg.mpr (he i).left_mem.2
  rw [voidDet_eq_product a, voidDet_eq_product b,
    ← Real.finsetProd_rpow univ _ hn, ← Real.finsetProd_rpow univ _ hn]
  exact ⟨prod_le_prod (fun i _ => Real.rpow_nonneg (hn i (mem_univ _)) _)
      (fun i _ => ((he i).survival_power hK).1),
    prod_le_prod (fun i _ => sub_nonneg.mpr (he i).right_mem.2)
      (fun i _ => ((he i).survival_power hK).2)⟩

/-- Exactly vanishing finite void probabilities agree, even in the presence
of a unit eigenvalue. -/
theorem void_det_zero_iff {A B : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    {K : ℝ} (h : ∀ j, OddsBounds K (a.eigenvalues₀ j) (b.eigenvalues₀ j)) :
    voidDet A = 0 ↔ voidDet B = 0 := by
  have e (i : ι) : OddsBounds K (a.eigenvalues i) (b.eigenvalues i) :=
    h ((eigEquiv (n := ι)).symm i)
  rw [voidDet_eq_product a, voidDet_eq_product b, prod_eq_zero_iff, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hi, sub_eq_zero.mpr ((e i).endpoints.2.mp (sub_eq_zero.mp hz).symm).symm⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hi, sub_eq_zero.mpr ((e i).endpoints.2.mpr (sub_eq_zero.mp hz).symm).symm⟩

theorem number_variance_odds_bounds {A B : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ j, OddsBounds K (a.eigenvalues₀ j) (b.eigenvalues₀ j)) :
    K⁻¹ * windowVariance A ≤ windowVariance B ∧ windowVariance B ≤ K * windowVariance A := by
  have he (i : ι) : OddsBounds K (a.eigenvalues i) (b.eigenvalues i) :=
    h ((eigEquiv (n := ι)).symm i)
  rw [windowVariance_eq_sum a, windowVariance_eq_sum b, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun i _ => ((he i).variance hK).1,
    sum_le_sum fun i _ => ((he i).variance hK).2⟩

/-- A dimension-independent estimate of the total spectral displacement. -/
theorem eigenvalue_displacement_sum {A B : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ j, OddsBounds K (a.eigenvalues₀ j) (b.eigenvalues₀ j)) :
    ∑ i, |b.eigenvalues i - a.eigenvalues i| ≤ (K - 1) * windowVariance A := by
  rw [windowVariance_eq_sum a, mul_sum]
  exact sum_le_sum fun i _ => (h ((eigEquiv (n := ι)).symm i)).displacement hK

end Matrix

/-- A uniform exponent transfers vanishing hole probabilities in both directions. -/
theorem void_tendsto_zero_iff {u v : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (h : ∀ n, (u n) ^ K ≤ v n ∧ v n ≤ (u n) ^ (K⁻¹)) :
    Tendsto u atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 0) := by
  constructor
  · intro e
    exact squeeze_zero hv (fun n => (h n).2) (e.rpow_const_nhds_zero (inv_pos.mpr hK))
  · intro e
    apply squeeze_zero hu _ (e.rpow_const_nhds_zero (inv_pos.mpr hK))
    intro n
    have l := Real.rpow_le_rpow (Real.rpow_nonneg (hu n) K) (h n).1 (inv_pos.mpr hK).le
    simpa only [Real.rpow_rpow_inv (hu n) hK.ne'] using l

/-- Flat multiplier or subspace odds constants transfer any given void limit. -/
theorem void_tendsto_of_flat_odds {u v K : ℕ → ℝ} {D : ℝ}
    (h : ∀ n, (u n) ^ (K n) ≤ v n ∧ v n ≤ (u n) ^ ((K n)⁻¹))
    (he : Tendsto u atTop (𝓝 D)) (hk : Tendsto K atTop (𝓝 1)) :
    Tendsto v atTop (𝓝 D) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun n => (h n).1) (fun n => (h n).2)
  · simpa using he.rpow hk (Or.inr one_pos)
  · simpa using he.rpow (hk.inv₀ one_ne_zero) (Or.inr (by norm_num))

end RiemannResearch.WindowComparison
