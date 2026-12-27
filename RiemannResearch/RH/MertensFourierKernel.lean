import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endpoint polynomial and scaled moment cancellation for Mertens energy

Source: user-provided all-order test following the final section of
`THEOREM_CATALOG_MERTENS_SPARSE_20261226.md`. Here the multiplicity is
`m = n + 1`. We work with Taylor coefficients, so the signs of the Laplace
moments are incorporated in the signed argument `D r = (-1)^r G^(r)(iγ)`.
-/
noncomputable section

open Finset
namespace RiemannResearch.RH.MertensFourierKernel

/-- Coefficients in descending powers of `x - 1`. -/
def coeff (n j : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * ((2*n+1).choose j : ℂ) / ((2*n).choose n : ℂ)

def phi (n : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ range (n+1), coeff n j * (x - 1) ^ (2*n + 1 - j)

/-- The coefficient of `h^r` in the exact Taylor expansion of `phi n (x+h)`. -/
def jet (n r : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ range (n+1), coeff n j * ((2*n + 1 - j).choose r : ℂ) *
    (x - 1) ^ (2*n + 1 - j - r)

theorem taylor (n : ℕ) (x h : ℂ) :
    phi n (x + h) = ∑ r ∈ range (2*n+2), jet n r x * h^r := by
  unfold phi jet
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [show x + h - 1 = h + (x - 1) by ring, add_pow, mul_sum]
  refine Eq.trans ?_ (sum_subset (s₁ := range (2*n + 1 - j + 1))
    (range_mono (by omega)) ?_)
  · exact sum_congr rfl fun i _ => by ring
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*n+1-j < i)]
    simp

theorem endpoint (n r : ℕ) (hr : r < n + 1) : jet n r 1 = 0 := by
  refine sum_eq_zero fun j hj => ?_
  simp only [mem_range] at hj
  rw [sub_self, zero_pow (by omega : 2*n+1-j-r ≠ 0), mul_zero]

private theorem denom_ne (n : ℕ) : ((2*n).choose n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))

theorem normalized (n : ℕ) : phi n 0 = 1 := by
  have hs := congrArg (fun a : ℤ => (a : ℂ))
    (Int.alternating_sum_range_choose_eq_choose (n := 2*n) (m := n))
  push_cast at hs
  have he : phi n 0 = (-1 : ℂ)^n *
      (∑ j ∈ range (n+1), (-1 : ℂ)^j * ((2*n+1).choose j : ℂ)) /
        ((2*n).choose n : ℂ) := by
    unfold phi
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    have hneg : (-1 : ℂ)^(2*n+1-j) = -((-1 : ℂ)^j) := by
      have h : 2*n+1-j = (n-j)*2+1+j := by omega
      rw [h, pow_add, pow_add, mul_comm (n-j), pow_mul]
      norm_num
    rw [zero_sub, hneg]
    unfold coeff
    rw [pow_succ]
    ring
  rw [he, hs, ← mul_assoc, ← mul_pow]
  norm_num [denom_ne n]

private theorem coeff_leading (n j : ℕ) (hj : j ≤ n) :
    coeff n j * ((2*n+1-j).choose (n+1) : ℂ) =
      (-1 : ℂ)^(n+1) * ((2*n+1:ℕ) : ℂ) / (n+1) * (n.choose j : ℂ) := by
  have ht := Nat.choose_mul (n := 2*n+1) hj
  rw [← Nat.choose_symm_of_eq_add (a := n+1) (b := n-j)
    (n := 2*n+1-j) (by omega)] at ht
  have hp := Nat.add_one_mul_choose_eq (2*n) n
  rw [Nat.choose_symm_half] at hp
  have he : ((2*n+1).choose j : ℂ) * ((2*n+1-j).choose (n+1) : ℂ) * (n+1) =
      ((2*n+1:ℕ) : ℂ) * ((2*n).choose n : ℂ) * (n.choose j : ℂ) := by
    have he' : (2*n+1).choose j * (2*n+1-j).choose (n+1) * (n+1) =
        (2*n+1) * (2*n).choose n * n.choose j := by
      rw [← ht, hp]
      ring
    exact_mod_cast he'
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold coeff
  have hd := denom_ne n
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hd hn]
  linear_combination (-1 : ℂ)^(n+1) * he

theorem leading (n : ℕ) (x : ℂ) :
    jet n (n+1) x = (-1 : ℂ)^(n+1) * ((2*n+1:ℕ) : ℂ) / (n+1) * x^n := by
  have hx : x^n = (1 + (x - 1)) ^ n := by ring
  unfold jet
  rw [hx, add_pow, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [coeff_leading n j (by omega), show 2*n+1-j-(n+1) = n-j by omega, one_pow]
  ring

/-- A uniform majorant after translating the endpoint by the unscaled distance `t`. -/
theorem endpoint_bound (n : ℕ) (t : ℂ) {Y : ℝ} (hy : 1 ≤ Y) :
    ‖(Y : ℂ)^(n+1) * phi n (1 + t / Y)‖ ≤
      ∑ j ∈ range (n+1), ‖coeff n j‖ * ‖t‖ ^ (2*n+1-j) := by
  have hy0 : 0 < Y := by linarith
  unfold phi
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  simp only [mem_range] at hj
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_pow, norm_pow, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, div_pow, ← mul_div_assoc,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [mul_comm (Y ^ (n+1))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega))
    (by positivity)

def momentSum (n : ℕ) (x : ℂ) (Y : ℝ) (D : ℕ → ℂ) : ℂ :=
  ∑ r ∈ range (2*n+2), jet n r x * D r / (Y : ℂ)^r

/-- Lower moments cancel. The sum retains every higher moment including its sign. -/
theorem cancel (n : ℕ) (x : ℂ) {Y : ℝ} (hy : 0 < Y) (D : ℕ → ℂ)
    (hD : ∀ r < n + 1, D r = 0) :
    (Y : ℂ)^(n+1) * momentSum n x Y D -
      ((-1 : ℂ)^(n+1) * ((2*n+1:ℕ) : ℂ) / (n+1) * x^n * D (n+1)) =
    ∑ r ∈ Ico (n+2) (2*n+2), (Y : ℂ)^(n+1) * (jet n r x * D r / (Y : ℂ)^r) := by
  have hn : (Y : ℂ)^(n+1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne')
  unfold momentSum
  rw [← sum_range_add_sum_Ico _ (show n+2 ≤ 2*n+2 by omega), sum_range_succ]
  have hz : ∑ r ∈ range (n+1), jet n r x * D r / (Y : ℂ)^r = 0 := by
    refine sum_eq_zero fun r hr => ?_
    rw [hD r (mem_range.mp hr), mul_zero, zero_div]
  rw [hz, zero_add, mul_add, mul_div_cancel₀ _ hn, leading, add_sub_cancel_left, mul_sum]

/-- The complete moment sum, including all terms above the leading jet,
has a uniform inverse-height error on the unit interval. -/
theorem moment_bound (n : ℕ) {x : ℂ} (hx : ‖x - 1‖ ≤ 1) {Y : ℝ} (hy : 1 ≤ Y)
    (D : ℕ → ℂ) (hD : ∀ r < n + 1, D r = 0) :
    ‖(Y : ℂ)^(n+1) * momentSum n x Y D -
      ((-1 : ℂ)^(n+1) * ((2*n+1:ℕ) : ℂ) / (n+1) * x^n * D (n+1))‖ ≤
      (∑ r ∈ Ico (n+2) (2*n+2),
        (∑ j ∈ range (n+1), ‖coeff n j * ((2*n+1-j).choose r : ℂ)‖) * ‖D r‖) / Y := by
  have hy0 : 0 < Y := by linarith
  rw [cancel n x hy0 D hD, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  have hj : ‖jet n r x‖ ≤
      ∑ j ∈ range (n+1), ‖coeff n j * ((2*n+1-j).choose r : ℂ)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul _ ((x-1)^_), norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy0, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hy0]
  rw [mul_comm (Y^(n+1)), mul_assoc, ← pow_succ]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    (pow_le_pow_right₀ hy (mem_Ico.mp hr).1) (by positivity) (by positivity)

open MeasureTheory

theorem integrable_weight (r : ℕ) :
    IntegrableOn (fun t : ℝ => t^r * Real.exp (-(1/2 * t))) (Set.Ioi 0) := by
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1 : ℝ) < r by linarith [Nat.cast_nonneg (α := ℝ) r])
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1/2))

theorem weight_integral (r : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t^r * Real.exp (-(1/2 * t))) =
      2^(r+1) * (r.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < r + 1 by positivity) (by norm_num : (0 : ℝ) < 1/2)
  rw [Real.Gamma_nat_eq_factorial, show 1 / (1/2 : ℝ) = 2 by norm_num,
    ← Nat.cast_succ, Real.rpow_natCast] at h
  simpa only [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast] using h

/-- Uniform exponential error when truncating the test at `U`.
The complex kernel may include the character of any real frequency. -/
theorem tail_bound (n : ℕ) (g : ℝ → ℂ)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    {U Y : ℝ} (hu : 0 ≤ U) (hy : 1 ≤ Y) :
    ‖(Y : ℂ)^(n+1) * ∫ t : ℝ in Set.Ioi 0, g (U+t) * phi n (1 + (t : ℂ) / Y)‖ ≤
      Real.exp (-(1/2 * U)) *
        ∑ j ∈ range (n+1), ‖coeff n j‖ *
          (2^(2*n+1-j+1) * ((2*n+1-j).factorial : ℝ)) := by
  let b (j : ℕ) (t : ℝ) :=
    ‖coeff n j‖ * (t^(2*n+1-j) * Real.exp (-(1/2 * t)))
  have hi (j : ℕ) (_ : j ∈ range (n+1)) :
      Integrable (b j) (volume.restrict (Set.Ioi 0)) :=
    (integrable_weight (2*n+1-j)).const_mul _
  rw [← integral_const_mul]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ hi).const_mul
    (Real.exp (-(1/2 * U)))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [mul_left_comm, norm_mul]
    refine (mul_le_mul (hg _ (add_nonneg hu ht0)) (endpoint_bound n (t : ℂ) hy)
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_add, neg_add, Real.exp_add, mul_assoc, mul_sum _ _ (Real.exp (-(1/2*t)))]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    ring
  · rw [integral_const_mul, integral_finsetSum _ hi]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold b
    rw [integral_const_mul, weight_integral]

/-- Unscaled moments of the kernel, including any oscillation in `g`. -/
def moment (g : ℝ → ℂ) (r : ℕ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, g t * (t : ℂ)^r

theorem full_integral (n : ℕ) (g : ℝ → ℂ)
    (hi : ∀ r ≤ 2*n+1, IntegrableOn (fun t : ℝ => g t * (t : ℂ)^r) (Set.Ioi 0))
    (x : ℂ) (Y : ℝ) :
    IntegrableOn (fun t : ℝ => g t * phi n (x + (t : ℂ)/Y)) (Set.Ioi 0) ∧
      (∫ t : ℝ in Set.Ioi 0, g t * phi n (x + (t : ℂ)/Y)) =
        momentSum n x Y (moment g) := by
  let b (r : ℕ) (t : ℝ) := jet n r x * (g t * (t : ℂ)^r) / (Y : ℂ)^r
  have hb (r : ℕ) (hr : r ∈ range (2*n+2)) :
      Integrable (b r) (volume.restrict (Set.Ioi 0)) := by
    simp only [mem_range] at hr
    exact ((hi r (by omega)).const_mul _).div_const _
  have he : (fun t : ℝ => g t * phi n (x + (t : ℂ)/Y)) =
      fun t => ∑ r ∈ range (2*n+2), b r t := by
    funext t
    rw [taylor, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold b
    rw [div_pow]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ hb, ?_⟩
  rw [integral_finsetSum _ hb]
  refine sum_congr rfl fun r _ => ?_
  unfold b
  rw [integral_div, integral_const_mul]
  rfl

/-- Cutting the polynomial test at `U` leaves exactly the translated endpoint tail. -/
theorem truncated (n : ℕ) (g : ℝ → ℂ)
    (hi : ∀ r ≤ 2*n+1, IntegrableOn (fun t : ℝ => g t * (t : ℂ)^r) (Set.Ioi 0))
    {x : ℂ} {U Y : ℝ} (hu : 0 ≤ U) (hex : x + (U : ℂ) / Y = 1) :
    (∫ t : ℝ in Set.Ioc 0 U, g t * phi n (x + (t : ℂ)/Y)) =
      momentSum n x Y (moment g) -
        ∫ t : ℝ in Set.Ioi 0, g (U+t) * phi n (1 + (t : ℂ) / Y) := by
  let f := fun t : ℝ => g t * phi n (x + (t : ℂ)/Y)
  have hh := (measurePreserving_add_left volume U).setIntegral_preimage_emb
    (Homeomorph.addLeft U).measurableEmbedding f (Set.Ioi U)
  have hs : (U + ·) ⁻¹' Set.Ioi U = Set.Ioi 0 := by
    ext a
    simp
  rw [hs] at hh
  have ht : (∫ t : ℝ in Set.Ioi 0, g (U+t) * phi n (1 + (t : ℂ) / Y)) =
      ∫ t in Set.Ioi U, f t := by
    rw [← hh]
    apply integral_congr_ae
    filter_upwards with t
    unfold f
    rw [Complex.ofReal_add, add_div, ← add_assoc, hex]
  obtain ⟨hfi, hf⟩ := full_integral n g hi x Y
  have h₁ : Set.Ioc 0 U ⊆ Set.Ioi 0 := fun _ h => h.1
  have h₂ : Set.Ioi U ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hu
  have hd : Disjoint (Set.Ioc 0 U) (Set.Ioi U) :=
    Set.disjoint_left.mpr (fun _ h h' => (not_lt_of_ge h.2) h')
  have hs' : Set.Ioc 0 U ∪ Set.Ioi U = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    grind
  have hz := setIntegral_union hd measurableSet_Ioi (hfi.mono_set h₁) (hfi.mono_set h₂)
  rw [hs', hf] at hz
  rw [ht, eq_sub_iff_add_eq]
  exact hz.symm

/-- Exponential decay supplies every moment used by the Taylor identity. -/
theorem integrable_moment (g : ℝ → ℂ) (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v))) (r : ℕ) :
    IntegrableOn (fun t : ℝ => g t * (t : ℂ)^r) (Set.Ioi 0) := by
  refine (integrable_weight r).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · exact hgm.mul (Complex.measurable_ofReal.pow_const r)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_left (hg t ht0) (by positivity)

/-- Uniform estimate for the actual truncated integral. The kernel includes
the unitary frequency twist. `L` denotes the first surviving Laplace derivative. -/
theorem truncated_bound (n : ℕ) (g : ℝ → ℂ)
    (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    (hD : ∀ r < n + 1, moment g r = 0)
    {L : ℂ} (hL : moment g (n+1) = (-1 : ℂ)^(n+1) * L)
    {x : ℂ} {U Y : ℝ} (hx : ‖x - 1‖ ≤ 1) (hu : 0 ≤ U) (hy : 1 ≤ Y)
    (hex : x + (U : ℂ) / Y = 1) :
    ‖(Y : ℂ)^(n+1) * (∫ t : ℝ in Set.Ioc 0 U, g t * phi n (x + (t : ℂ)/Y)) -
      ((2*n+1:ℕ) : ℂ) / (n+1) * L * x^n‖ ≤
      (∑ r ∈ Ico (n+2) (2*n+2),
        (∑ j ∈ range (n+1), ‖coeff n j * ((2*n+1-j).choose r : ℂ)‖) *
          ‖moment g r‖) / Y +
      Real.exp (-(1/2 * U)) *
        ∑ j ∈ range (n+1), ‖coeff n j‖ *
          (2^(2*n+1-j+1) * ((2*n+1-j).factorial : ℝ)) := by
  have hm := moment_bound n hx hy (moment g) hD
  have hc : (-1 : ℂ)^(n+1) * ((2*n+1:ℕ) : ℂ) / (n+1) * x^n * moment g (n+1) =
      ((2*n+1:ℕ) : ℂ) / (n+1) * L * x^n := by
    rw [hL]
    have hs : (-1 : ℂ)^(n+1) * (-1 : ℂ)^(n+1) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination ((2*n+1:ℕ) : ℂ) / (n+1) * L * x^n * hs
  rw [hc] at hm
  rw [truncated n g (fun r _ => integrable_moment g hgm hg r) hu hex, mul_sub, sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add hm (tail_bound n g hg hu hy))

open Filter Topology

/-- The error for the scaled truncated test on the fixed spatial interval. -/
def kernelError (n : ℕ) (g : ℝ → ℂ) (L : ℂ) (Y x : ℝ) : ℂ :=
  (Y : ℂ)^(n+1) *
    (∫ t : ℝ in Set.Ioc 0 (Y * (1-x)), g t * phi n ((x : ℂ) + (t : ℂ)/Y)) -
    ((2*n+1:ℕ) : ℂ) / (n+1) * L * (x : ℂ)^n

theorem measurable_error (n : ℕ) (g : ℝ → ℂ) (hgm : Measurable g) (L : ℂ) (Y : ℝ) :
    Measurable (kernelError n g L Y) := by
  let S := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ Y * (1 - p.1)}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul
        (measurable_const.sub measurable_fst)))
  let F : ℝ × ℝ → ℂ := fun p => g p.2 * phi n ((p.1 : ℂ) + (p.2 : ℂ) / Y)
  have hf : Measurable F := by
    unfold F phi
    fun_prop
  have h := (hf.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
  have he (x : ℝ) : (∫ t : ℝ, S.indicator F (x,t)) =
      ∫ t : ℝ in Set.Ioc 0 (Y*(1-x)), g t * phi n ((x : ℂ) + (t : ℂ)/Y) := by
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have hm := h.measurable
  simp_rw [he] at hm
  unfold kernelError
  exact (measurable_const.mul hm).sub (by fun_prop)

private theorem envelope (n : ℕ) (g : ℝ → ℂ) (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    (hD : ∀ r < n + 1, moment g r = 0)
    {L : ℂ} (hL : moment g (n+1) = (-1 : ℂ)^(n+1) * L) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ Y : ℝ, 1 ≤ Y → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖kernelError n g L Y x‖ ≤ A / Y + Real.exp (-(1/2 * (Y*(1-x)))) * B := by
  refine ⟨∑ r ∈ Ico (n+2) (2*n+2),
      (∑ j ∈ range (n+1), ‖coeff n j * ((2*n+1-j).choose r : ℂ)‖) * ‖moment g r‖,
    ∑ j ∈ range (n+1), ‖coeff n j‖ * (2^(2*n+1-j+1) * ((2*n+1-j).factorial : ℝ)),
    by positivity, by positivity, ?_⟩
  intro Y hy x hx
  have hy' : 0 < Y := by linarith
  have hx' : ‖(x : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith [hx.1, hx.2]
  refine truncated_bound n g hgm hg hD hL hx' (mul_nonneg hy'.le (sub_nonneg.mpr hx.2)) hy ?_
  rw [← Complex.ofReal_div, mul_comm Y, mul_div_cancel_right₀ _ hy'.ne',
    ← Complex.ofReal_add, show x + (1-x) = 1 by ring, Complex.ofReal_one]

private theorem majorize {A B x Y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : 1 ≤ Y) (hx : x ≤ 1) :
    A / Y + Real.exp (-(1/2 * (Y*(1-x)))) * B ≤ A + B := by
  have hy' : 0 ≤ Y := by linarith
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx
  exact add_le_add (div_le_self ha hy)
    (mul_le_of_le_one_left hb (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- The error belongs to the Hilbert space for every height used in the argument. -/
theorem error_memLp (n : ℕ) (g : ℝ → ℂ) (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    (hD : ∀ r < n + 1, moment g r = 0)
    {L : ℂ} (hL : moment g (n+1) = (-1 : ℂ)^(n+1) * L)
    {Y : ℝ} (hy : 1 ≤ Y) :
    MemLp (kernelError n g L Y) 2 (volume.restrict (Set.Icc 0 1)) := by
  obtain ⟨A, B, ha, hb, he⟩ := envelope n g hgm hg hD hL
  refine MemLp.of_bound (measurable_error n g hgm L Y).aestronglyMeasurable (A+B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (he Y hy x hx).trans (majorize ha hb hy hx.2)

/-- The boundary layer disappears in mean square. The point x = 1 is discarded
only as a null set, without claiming uniform convergence on the closed interval. -/
theorem error_L2 (n : ℕ) (g : ℝ → ℂ) (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    (hD : ∀ r < n + 1, moment g r = 0)
    {L : ℂ} (hL : moment g (n+1) = (-1 : ℂ)^(n+1) * L) :
    Tendsto (fun Y : ℝ => ∫ x in Set.Icc (0 : ℝ) 1, ‖kernelError n g L Y x‖^2)
      atTop (𝓝 0) := by
  obtain ⟨A, B, ha, hb, he⟩ := envelope n g hgm hg hD hL
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have h : Tendsto (fun Y : ℝ => ∫ x, ‖kernelError n g L Y x‖^2 ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun Y x => ‖kernelError n g L Y x‖^2) (f := fun _ => (0 : ℝ))
      (fun _ => (A+B)^2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun Y =>
        ((measurable_error n g hgm L Y).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with Y hy
      unfold μ
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((he Y hy x hx).trans (majorize ha hb hy hx.2)) 2
    · unfold μ
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have ht : Tendsto (fun Y : ℝ => 1/2 * (Y * (1-x))) atTop atTop :=
        (tendsto_id.atTop_mul_const (sub_pos.mpr hx.2)).const_mul_atTop (by norm_num)
      have hv : Tendsto (fun Y : ℝ => A/Y + Real.exp (-(1/2*(Y*(1-x)))) * B) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun Y : ℝ => A/Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        simpa only [Function.comp_def, zero_mul, add_zero] using
          hdiv.add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const B)
      have hk : Tendsto (fun Y : ℝ => ‖kernelError n g L Y x‖) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
          ((eventually_ge_atTop 1).mono fun Y hy => he Y hy x ⟨hx.1.le, hx.2.le⟩) hv
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hk.pow 2
  simpa only [integral_zero, μ] using h

/-- Hilbert-space version, also valid after unitary modulation and conjugation.
Only an eventual almost-everywhere identity of norms is needed. -/
theorem error_tendsto (n : ℕ) (g : ℝ → ℂ) (hgm : Measurable g)
    (hg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ Real.exp (-(1/2 * v)))
    (hD : ∀ r < n + 1, moment g r = 0)
    {L : ℂ} (hL : moment g (n+1) = (-1 : ℂ)^(n+1) * L)
    (F : ℝ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (he : ∀ᶠ Y in atTop, ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ‖F Y x‖ = ‖kernelError n g L Y x‖) :
    Tendsto F atTop (𝓝 0) := by
  have ht : Tendsto (fun Y => ‖F Y‖ ^ 2) atTop (𝓝 0) := by
    refine (error_L2 n g hgm hg hD hL).congr' ?_
    filter_upwards [he] with Y hY
    have ht : inner ℂ (F Y) (F Y) = ((‖F Y‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    apply Complex.ofReal_injective
    rw [← ht, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hY] with x hx
    rw [inner_self_eq_norm_sq_to_K, hx]
    exact Complex.ofReal_pow _ _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs : Tendsto (fun Y => Real.sqrt (‖F Y‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ht.sqrt
  exact hs.congr' (Eventually.of_forall fun Y => Real.sqrt_sq (norm_nonneg _))

end RiemannResearch.RH.MertensFourierKernel
