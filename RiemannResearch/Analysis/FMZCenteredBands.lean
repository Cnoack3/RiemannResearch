import RiemannResearch.Analysis.FMZBalancedBands

/-!
# Centered balanced Fourier correlations

Source: user-provided refinement of commit
541a944830d595694a35ce4fe0152ca1f4927a9f. The exact centering and variance
identities are from FMZBalancedBands. Frequency-dependent balanced couplings
are compared with their common mean, and finite lag coefficients are extracted
without discarding support boundaries.
-/



set_option autoImplicit false

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.FMZBands

variable {ι : Type*} [Fintype ι]
variable {p : ι → ℝ} {w : ι → ι → ℝ}

theorem Balanced.centered_at_mean (h : Balanced p w) (z : ι → ℂ) :
    cross w (fun i => z i - center p z) = cross w z - ‖center p z‖ ^ 2 := by
  rw [h.centered]
  have hk : (center p z * conj (center p z)).re = ‖center p z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hk]
  ring

/-- The optimal constant is one, for every balanced coupling. -/
theorem Balanced.abs_centered_cross (h : Balanced p w) (z : ι → ℂ) :
    |cross w z - ‖center p z‖ ^ 2| ≤
      ∑ i, p i * ‖z i - center p z‖ ^ 2 := by
  rw [← h.centered_at_mean z]
  exact h.abs_cross _

/-- Compare with any convenient reference, while retaining the mean-error saving. -/
theorem Balanced.centered_error (h : Balanced p w) (z : ι → ℂ) (a : ℂ) :
    |cross w z - ‖center p z‖ ^ 2| ≤
      (∑ i, p i * ‖z i - a‖ ^ 2) - ‖center p z - a‖ ^ 2 := by
  have hv := h.variance z a
  have hc := h.abs_centered_cross z
  linarith only [hv, hc]

open AddCircle
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

private theorem intCircleCentered {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (1 : ℝ) → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The pairing may depend on the frequency. Integrability is required only
for the actual tested observable. The reference coefficients `a` may be the
prime indicator, while the common mean coefficients `m` are the prefix. -/
theorem centered_arc_bound (s : Finset ℕ) (p : ι → ℝ)
    (w : AddCircle (1 : ℝ) → ι → ι → ℝ)
    (hw : ∀ x, Balanced p (w x)) (b : ι → ℕ → ℝ) (a m : ℕ → ℝ)
    (hm : ∀ x, center p (fun i => wave s (b i) x) = wave s m x)
    (F : AddCircle (1 : ℝ) → ℝ) (hint : Integrable F μ)
    (hf : ∀ x, |F x| ≤
      |cross (w x) (fun i => wave s (b i) x) - ‖wave s m x‖ ^ 2|) :
    |∫ x, F x ∂μ| ≤
      (∑ i, p i * ∑ n ∈ s, (b i n - a n) ^ 2) -
        ∑ n ∈ s, (m n - a n) ^ 2 := by
  let Q (c : ℕ → ℝ) (x : AddCircle (1 : ℝ)) := ‖wave s c x‖ ^ 2
  have hq (c : ℕ → ℝ) : Integrable (Q c) μ :=
    intCircleCentered ((continuous_wave s c).norm.pow 2)
  let U (i : ι) := fun x => p i * Q (fun n => b i n - a n) x
  have hu (i : ι) (_ : i ∈ univ) : Integrable (U i) μ := (hq _).const_mul _
  have hu' := integrable_finsetSum _ hu
  have hv := hq (fun n => m n - a n)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (hu'.sub hv) ?_).trans_eq ?_)
  · intro x
    simp only [Real.norm_eq_abs, Pi.sub_apply]
    have h := (hw x).centered_error (fun i => wave s (b i) x) (wave s a x)
    rw [hm x] at h
    simp_rw [wave_sub] at h
    exact (hf x).trans h
  · simp only [Pi.sub_apply]
    rw [integral_sub hu' hv, integral_finsetSum _ hu]
    simp only [U, Q, integral_const_mul, parseval]

/-- Complex tests include the full lag-two Fourier coefficient; no evenness of
the frequency-dependent coupling is assumed. -/
theorem centered_complex_bound (s : Finset ℕ) (p : ι → ℝ)
    (w : AddCircle (1 : ℝ) → ι → ι → ℝ)
    (hw : ∀ x, Balanced p (w x)) (b : ι → ℕ → ℝ) (a m : ℕ → ℝ)
    (hm : ∀ x, center p (fun i => wave s (b i) x) = wave s m x)
    (F : AddCircle (1 : ℝ) → ℂ) (hint : Integrable F μ)
    (hf : ∀ x, ‖F x‖ ≤
      |cross (w x) (fun i => wave s (b i) x) - ‖wave s m x‖ ^ 2|) :
    ‖∫ x, F x ∂μ‖ ≤
      (∑ i, p i * ∑ n ∈ s, (b i n - a n) ^ 2) -
        ∑ n ∈ s, (m n - a n) ^ 2 := by
  let Q (c : ℕ → ℝ) (x : AddCircle (1 : ℝ)) := ‖wave s c x‖ ^ 2
  have hq (c : ℕ → ℝ) : Integrable (Q c) μ :=
    intCircleCentered ((continuous_wave s c).norm.pow 2)
  let U (i : ι) := fun x => p i * Q (fun n => b i n - a n) x
  have hu (i : ι) (_ : i ∈ univ) : Integrable (U i) μ := (hq _).const_mul _
  have hu' := integrable_finsetSum _ hu
  have hv := hq (fun n => m n - a n)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (hu'.sub hv) ?_).trans_eq ?_)
  · intro x
    simp only [Pi.sub_apply]
    have h := (hw x).centered_error (fun i => wave s (b i) x) (wave s a x)
    rw [hm x] at h
    simp_rw [wave_sub] at h
    exact (hf x).trans h
  · simp only [Pi.sub_apply]
    rw [integral_sub hu' hv, integral_finsetSum _ hu]
    simp only [U, Q, integral_const_mul, parseval]

/-- A uniform coefficient error bounds the weighted energy using mass one. -/
theorem Balanced.coefficient_energy_le (h : Balanced p w) (s : Finset ℕ)
    (b : ι → ℕ → ℝ) (a : ℕ → ℝ) {η : ℝ}
    (herr : ∀ i n, n ∈ s → |b i n - a n| ≤ η) :
    (∑ i, p i * ∑ n ∈ s, (b i n - a n) ^ 2) ≤ s.card * η ^ 2 := by
  have hi (i : ι) : (∑ n ∈ s, (b i n - a n) ^ 2) ≤ s.card * η ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ s, η ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr i n hn) _
      _ = _ := by simp
  calc
    _ ≤ ∑ i, p i * (s.card * η ^ 2) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (h.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, h.mass, one_mul]

/-- The common-mean comparison incurs only the squared band error. -/
theorem centered_arc_error_le_card (s : Finset ℕ) (p : ι → ℝ)
    (w : AddCircle (1 : ℝ) → ι → ι → ℝ)
    (hw : ∀ x, Balanced p (w x)) (b : ι → ℕ → ℝ) (a m : ℕ → ℝ)
    (hm : ∀ x, center p (fun i => wave s (b i) x) = wave s m x)
    (F : AddCircle (1 : ℝ) → ℝ) (hint : Integrable F μ)
    (hf : ∀ x, |F x| ≤
      |cross (w x) (fun i => wave s (b i) x) - ‖wave s m x‖ ^ 2|)
    {η : ℝ} (herr : ∀ i n, n ∈ s → |b i n - a n| ≤ η) :
    |∫ x, F x ∂μ| ≤ s.card * η ^ 2 := by
  have hc := centered_arc_bound s p w hw b a m hm F hint hf
  have he := (hw 0).coefficient_energy_le s b a herr
  have hn : 0 ≤ ∑ n ∈ s, (m n - a n) ^ 2 :=
    sum_nonneg fun n _ => sq_nonneg _
  linarith only [hc, he, hn]

theorem centered_complex_error_le_card (s : Finset ℕ) (p : ι → ℝ)
    (w : AddCircle (1 : ℝ) → ι → ι → ℝ)
    (hw : ∀ x, Balanced p (w x)) (b : ι → ℕ → ℝ) (a m : ℕ → ℝ)
    (hm : ∀ x, center p (fun i => wave s (b i) x) = wave s m x)
    (F : AddCircle (1 : ℝ) → ℂ) (hint : Integrable F μ)
    (hf : ∀ x, ‖F x‖ ≤
      |cross (w x) (fun i => wave s (b i) x) - ‖wave s m x‖ ^ 2|)
    {η : ℝ} (herr : ∀ i n, n ∈ s → |b i n - a n| ≤ η) :
    ‖∫ x, F x ∂μ‖ ≤ s.card * η ^ 2 := by
  have hc := centered_complex_bound s p w hw b a m hm F hint hf
  have he := (hw 0).coefficient_energy_le s b a herr
  have hn : 0 ≤ ∑ n ∈ s, (m n - a n) ^ 2 :=
    sum_nonneg fun n _ => sq_nonneg _
  linarith only [hc, he, hn]

end RiemannResearch.Analysis.FMZBands




noncomputable section
open Finset MeasureTheory AddCircle
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.FMZBands

local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

private theorem norm_sq_cast_eq_conj_mul (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

theorem wave_norm_sq_expansion (s : Finset ℕ) (b : ℕ → ℝ)
    (x : AddCircle (1 : ℝ)) :
    ((‖wave s b x‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s,
        ((b n * b m : ℝ) : ℂ) * fourier ((m : ℤ) - (n : ℤ)) x := by
  rw [norm_sq_cast_eq_conj_mul]
  simp only [wave, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  rw [sub_eq_add_neg, fourier_add, fourier_neg, Complex.ofReal_mul]
  ring

/-- Exact extraction of a nonnegative lag from an arbitrary finite support.
No limiting operation, primality assumption, or regularity estimate is used. -/
theorem fourierCoeff_wave_norm_sq (s : Finset ℕ) (b : ℕ → ℝ) (h : ℕ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => ((‖wave s b x‖ ^ 2 : ℝ) : ℂ))
        (h : ℤ) =
      ((∑ n ∈ s.filter (fun n => n + h ∈ s), b n * b (n + h) : ℝ) : ℂ) := by
  classical
  let f (n m : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
    ((b n * b m : ℝ) : ℂ) * fourier ((m : ℤ) - (n : ℤ)) x
  have hf (n m : ℕ) (_ : m ∈ s) : Integrable (f n m) μ :=
    (show Continuous (f n m) by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg (n : ℕ) (_ : n ∈ s) : Integrable (∑ m ∈ s, f n m) μ := by
    have heq : (∑ m ∈ s, f n m) = (fun x => ∑ m ∈ s, f n m x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [heq]
    exact integrable_finsetSum s (hf n)
  have he :
      (fun x : AddCircle (1 : ℝ) => ((‖wave s b x‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ s, ∑ m ∈ s, f n m := by
    funext x
    simpa only [Finset.sum_apply, f] using wave_norm_sq_expansion s b x
  rw [he, fourierCoeff.sum s (fun n => ∑ m ∈ s, f n m) hg, Finset.sum_apply,
    Complex.ofReal_sum, Finset.sum_filter]
  apply sum_congr rfl
  intro n hn
  rw [fourierCoeff.sum s (f n) (hf n), Finset.sum_apply]
  by_cases hmem : n + h ∈ s
  · rw [if_pos hmem, Finset.sum_eq_single_of_mem (n + h) hmem]
    · unfold f
      rw [fourierCoeff.const_mul, fourierCoeff_fourier]
      simp [show ((n + h : ℕ) : ℤ) - (n : ℤ) = (h : ℤ) by omega]
    · intro m hm hne
      unfold f
      rw [fourierCoeff.const_mul, fourierCoeff_fourier,
        Pi.single_eq_of_ne (by omega : (h : ℤ) ≠ (m : ℤ) - (n : ℤ))]
      simp
  · rw [if_neg hmem]
    apply sum_eq_zero
    intro m hm
    have hne : (h : ℤ) ≠ (m : ℤ) - (n : ℤ) := by
      intro heq
      have hmn : m = n + h := by omega
      exact hmem (hmn ▸ hm)
    unfold f
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne hne]
    simp

/-- For an interval cutoff, the surviving starting points are exactly
`2 ≤ n ≤ X-h`. If `X<h+2`, both sides are empty. -/
theorem lag_support_Icc (X h : ℕ) :
    (Finset.Icc 2 X).filter (fun n => n + h ∈ Finset.Icc 2 X) =
      Finset.Icc 2 (X - h) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

theorem fourierCoeff_wave_Icc_norm_sq (X h : ℕ)
    (b : ℕ → ℝ) :
    fourierCoeff
        (fun x : AddCircle (1 : ℝ) => ((‖wave (Finset.Icc 2 X) b x‖ ^ 2 : ℝ) : ℂ))
        (h : ℤ) =
      ((∑ n ∈ Finset.Icc 2 (X - h), b n * b (n + h) : ℝ) : ℂ) := by
  rw [fourierCoeff_wave_norm_sq, lag_support_Icc X h]

end RiemannResearch.Analysis.FMZBands

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.FMZBands

local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

theorem fourierCoeff_real_sub (U V : AddCircle (1 : ℝ) → ℝ) (k : ℤ)
    (hU : Integrable (fun x => fourier (-k) x * (U x : ℂ)) μ)
    (hV : Integrable (fun x => fourier (-k) x * (V x : ℂ)) μ) :
    fourierCoeff (fun x => (U x : ℂ)) k - fourierCoeff (fun x => (V x : ℂ)) k =
      ∫ x, fourier (-k) x * ((U x - V x : ℝ) : ℂ) ∂μ := by
  simp only [fourierCoeff, smul_eq_mul, Complex.ofReal_sub, mul_sub]
  exact (integral_sub hU hV).symm

theorem fourier_mul_real_norm (k : ℤ) (x : AddCircle (1 : ℝ)) (a : ℝ) :
    ‖fourier k x * (a : ℂ)‖ = |a| := by
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe]

end RiemannResearch.Analysis.FMZBands
