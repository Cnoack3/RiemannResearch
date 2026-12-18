import RiemannResearch.Analysis.DirichletPolynomialMeanValue
import RiemannResearch.Analysis.ComplexGaussianMeanValue
import RiemannResearch.Analysis.GaussianCellGeometry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A sampling inequality for short frequency intervals
Source of the sampling problem: FMZ · Haar · Primes, equal-heights.
Instead of a Sobolev bound, invert a unit moving average mode by mode.
The local multiplicity of samples is kept explicit.
-/
noncomputable section
open MeasureTheory Complex
namespace RiemannResearch.Analysis.FMZSampling
open GaussianCellGeometry

def tone (v t : ℝ) : ℂ := exp (I * t * v)
def avg (v : ℝ) : ℂ := ∫ u in (0 : ℝ)..1, tone v u

theorem avg_floor {v : ℝ} (hv : |v| ≤ 1) : 1 / 2 ≤ ‖avg v‖ := by
  have h : Continuous (tone v) := by unfold tone; fun_prop
  have he : (avg v).re = ∫ u in (0 : ℝ)..1, (tone v u).re := by
    rw [avg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hi : IntegrableOn (tone v) (Set.Ioc 0 1) volume :=
      h.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact (integral_re hi).symm
  refine le_trans ?_ (Complex.re_le_norm (avg v))
  rw [he]
  calc
    _ = ∫ _u in (0 : ℝ)..1, (1 : ℝ)/2 := by simp
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((Complex.continuous_re.comp h).intervalIntegrable _ _) ?_
      intro u hu
      have hh : |u*v| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right hu.1 hv).trans hu.2
      have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hs
      simp [tone, Complex.exp_re]
      linarith [Real.one_sub_sq_div_two_le_cos (x := u*v)]

def poly (s : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * tone (v n) t

theorem continuous_poly (s : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℝ) :
    Continuous (poly s a v) := by unfold poly tone; fun_prop

theorem undo_avg (s : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℝ)
    (hv : ∀ n ∈ s, |v n| ≤ 1) (t : ℝ) :
    poly s a v t = ∫ u in t..t+1, poly s (fun n => a n / avg (v n)) v u := by
  have hh := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1)
    (poly s (fun n => a n / avg (v n)) v) t
  rw [add_zero] at hh
  rw [← hh]
  unfold poly
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (show Continuous (fun x => a n / avg (v n) * tone (v n) (t + x)) by
      unfold tone; fun_prop).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro n hn
  have hx (x : ℝ) : tone (v n) (t+x) = tone (v n) t * tone (v n) x := by
    rw [tone, tone, tone, ← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  simp_rw [hx, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hne : avg (v n) ≠ 0 := norm_pos_iff.mp (by linarith [avg_floor (hv n hn)])
  change a n * tone (v n) t = a n / avg (v n) * tone (v n) t * avg (v n)
  field_simp

theorem unit_sq (f : ℝ → ℂ) (hf : Continuous f) (t : ℝ) :
    ‖∫ x in t..t+1, f x‖ ^ 2 ≤ ∫ x in t..t+1, ‖f x‖ ^ 2 := by
  let M := ∫ x in t..t+1, ‖f x‖
  have ht : t ≤ t+1 := by linarith
  have u : ‖∫ x in t..t+1, f x‖ ≤ M :=
    intervalIntegral.norm_integral_le_integral_norm ht
  apply (pow_le_pow_left₀ (norm_nonneg _) u 2).trans
  have h0 := hf.norm.intervalIntegrable (μ := volume) t (t+1)
  have h1 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume t (t+1) := (hf.norm.pow 2).intervalIntegrable (μ := volume) t (t+1)
  have h2 := intervalIntegral.integral_mono_on ht (h0.const_mul (2*M))
    (h1.add (intervalIntegrable_const (c := M^2))) (fun x _ => by
      change 2*M*‖f x‖ ≤ ‖f x‖^2 + M^2
      nlinarith [sq_nonneg (‖f x‖ - M)])
  change (∫ x in t..t+1, 2*M*‖f x‖) ≤ (∫ x in t..t+1, ‖f x‖^2 + M^2) at h2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h2
  change 2 * M * M ≤ _ at h2
  linarith

theorem gaussian_rows (s : Finset ℕ) (v : ℕ → ℝ) {L : ℝ}
    (h : ∀ m ∈ s, ∀ n ∈ s, |(m : ℝ) - n| ≤ (L / 2) * |v m - v n|) :
    ∀ m ∈ s, ∑ n ∈ s, Real.exp (-L ^ 2 * (v m - v n) ^ 2 / 2) ≤ 6 := by
  intro m hm
  calc
    _ ≤ ∑ n ∈ s, cellKernel (m : ℤ) (n : ℤ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hs := pow_le_pow_left₀ (abs_nonneg _) (h m hm n hn) 2
      rw [sq_abs, mul_pow, sq_abs, div_pow] at hs
      calc
        _ ≤ Real.exp (-((m : ℝ) - n) ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg ((m : ℝ) - n)]
        _ ≤ _ := by simpa using gaussian_le_cellKernel (m : ℝ) (n : ℝ)
    _ = ∑ z ∈ s.image (fun n : ℕ => (n : ℤ)), cellKernel (m : ℤ) z := by
      rw [Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat_injective hab)]
    _ ≤ 6 := cellKernel_row_le _ _

/-- Local sharp occupancy, with no separation assumption on the samples themselves. -/
def windows {ι : Type*} [Fintype ι] (y : ι → ℝ) (x : ℝ) :=
  Finset.univ.filter (fun i => y i ≤ x ∧ x < y i + 1)

theorem overlap {ι : Type*} [Fintype ι] {T B : ℝ} (y : ι → ℝ)
    (ht : 0 ≤ T) (hy : ∀ i, 0 < y i ∧ y i ≤ T)
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows y x).card : ℝ) ≤ B)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    (∑ i, ∫ x in y i..y i+1, f x) ≤ B * ∫ x in (0 : ℝ)..T + 1, f x := by
  let J := Set.Ioc (0:ℝ) (T + 1)
  let W (i : ι) := Set.Ico (y i) (y i+1)
  let g (i : ι) := (W i).indicator f
  have hi : IntegrableOn f J volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) (volume.restrict J) :=
    hi.integrable.indicator measurableSet_Ico
  have he (i : ι) : (∫ x in y i..y i+1, f x) = ∫ x in J, g i x := by
    have sub : W i ⊆ J := fun x hx =>
      ⟨lt_of_lt_of_le (hy i).1 hx.1, hx.2.le.trans (by linarith [(hy i).2])⟩
    rw [intervalIntegral.integral_of_le (by linarith : y i ≤ y i+1),
      ← integral_Ico_eq_integral_Ioc]
    unfold g
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right sub]
  simp_rw [he]
  rw [← integral_finsetSum _ hg, intervalIntegral.integral_of_le (by linarith : 0 ≤ T + 1),
    ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ hg) (hi.integrable.const_mul B) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
  have hr : (∑ i, g i x) = ((windows y x).card : ℝ) * f x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    simp only [windows, Finset.sum_filter, g, W, Set.indicator, Set.mem_Ico]
  exact hr.trans_le (mul_le_mul_of_nonneg_right (hc x hx) (hf0 x))

def cost (L : ℝ) := 6 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) * L

theorem sampling {ι : Type*} [Fintype ι] {T B L : ℝ} (y : ι → ℝ)
    (ht : 0 ≤ T) (hy : ∀ i, 0 < y i ∧ y i ≤ T) (hb : 0 ≤ B)
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows y x).card : ℝ) ≤ B)
    (s : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℝ)
    (hv : ∀ n ∈ s, |v n| ≤ 1) (hl : T + 1 ≤ L)
    (h : ∀ m ∈ s, ∀ n ∈ s, |(m : ℝ) - n| ≤ (L / 2) * |v m - v n|) :
    (∑ i, ‖poly s a v (y i)‖ ^ 2) ≤ B * (cost L * (4 * ∑ n ∈ s, ‖a n‖ ^ 2)) := by
  let b := fun n => a n / avg (v n)
  have hL : 0 < L := by linarith
  have he : (∑ n ∈ s, ‖b n‖ ^ 2) ≤ 4 * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hh := avg_floor (hv n hn)
    have h0 : 0 < ‖avg (v n)‖ := by linarith
    have hn' : ‖b n‖ ≤ 2 * ‖a n‖ := by
      rw [show b n = a n / avg (v n) by rfl, norm_div, div_le_iff₀ h0]
      nlinarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg (a n))]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn' 2).trans_eq (by ring)
  have hc' := continuous_poly s b v
  have hi := Complex.integral_exp_sum_le_of_gaussian_rows s b v (by linarith : 0 ≤ T + 1)
    hL hl (gaussian_rows s v h)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)).trans
    ((overlap y ht hy hc (fun x => ‖poly s b v x‖ ^ 2) (hc'.norm.pow 2)
      (fun x => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_left he (by positivity))) hb))
  rw [undo_avg s a v hv]
  exact unit_sq _ hc' _
end RiemannResearch.Analysis.FMZSampling
