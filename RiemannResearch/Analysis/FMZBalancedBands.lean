import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Balanced correlations of height bands

Source for the target and the centering trick: FMZ · Haar · Primes, journal
entry fmz-20261218-15. General marginals and the exact disagreement loss
below allow unequal band lengths. No independence of the readings is needed.
-/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.FMZBands

variable {ι : Type*} [Fintype ι]

/-- A finite coupling with the same marginal on both sides. -/
structure Balanced (p : ι → ℝ) (w : ι → ι → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ w i j
  rows : ∀ i, ∑ j, w i j = p i
  cols : ∀ j, ∑ i, w i j = p j
  mass : ∑ i, p i = 1

def cross (w : ι → ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, w i j * (z i * conj (z j)).re

variable {p : ι → ℝ} {w : ι → ι → ℝ}

theorem Balanced.nonneg (h : Balanced p w) (i : ι) : 0 ≤ p i := by
  rw [← h.rows i]
  exact sum_nonneg fun j _ => h.pos i j

theorem Balanced.left (h : Balanced p w) (f : ι → ℝ) :
    ∑ i, ∑ j, w i j * f i = ∑ i, p i * f i := by
  simp_rw [← Finset.sum_mul, h.rows]

theorem Balanced.right (h : Balanced p w) (f : ι → ℝ) :
    ∑ i, ∑ j, w i j * f j = ∑ j, p j * f j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h.cols]

/-- No lost sign. Comparing two matchings is exactly comparing their losses. -/
theorem Balanced.disagreement (h : Balanced p w) (z : ι → ℂ) :
    cross w z = (∑ i, p i * ‖z i‖ ^ 2) -
      (∑ i, ∑ j, w i j * ‖z i - z j‖ ^ 2) / 2 := by
  have step (i j : ι) :
      w i j * ‖z i - z j‖ ^ 2 = w i j * ‖z i‖ ^ 2 + w i j * ‖z j‖ ^ 2 -
        2 * (w i j * (z i * conj (z j)).re) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h.left (fun i => ‖z i‖ ^ 2), h.right (fun i => ‖z i‖ ^ 2)]
  unfold cross
  ring

theorem Balanced.abs_cross (h : Balanced p w) (z : ι → ℂ) :
    |cross w z| ≤ ∑ i, p i * ‖z i‖ ^ 2 := by
  let f := fun i => ‖z i‖ ^ 2
  calc
    _ ≤ ∑ i, ∑ j, |w i j * (z i * conj (z j)).re| := by
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (w i j * f i + w i j * f j) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (h.pos i j)]
      have ha := Complex.abs_re_le_norm (z i * conj (z j))
      rw [norm_mul, Complex.norm_conj] at ha
      dsimp [f]
      nlinarith only [mul_le_mul_of_nonneg_left ha (h.pos i j),
        mul_nonneg (h.pos i j) (sq_nonneg (‖z i‖ - ‖z j‖))]
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [h.left f, h.right f]
      dsimp [f]
      ring

def center (p : ι → ℝ) (z : ι → ℂ) : ℂ := ∑ i, (p i : ℂ) * z i

theorem Balanced.centered (h : Balanced p w) (z : ι → ℂ) (a : ℂ) :
    cross w (fun i => z i - a) =
      cross w z - 2 * (center p z * conj a).re + ‖a‖ ^ 2 := by
  have hv (i : ι) : p i * ‖z i - a‖ ^ 2 =
      p i * ‖z i‖ ^ 2 - 2 * (((p i : ℂ) * z i) * conj a).re + p i * ‖a‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [h.disagreement, h.disagreement z]
  simp only [sub_sub_sub_cancel_right, hv, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [show (∑ i, p i * ‖a‖ ^ 2) = ‖a‖ ^ 2 by rw [← Finset.sum_mul, h.mass, one_mul]]
  simp only [center, Finset.sum_mul, Complex.re_sum]
  ring

theorem Balanced.variance (h : Balanced p w) (z : ι → ℂ) (a : ℂ) :
    (∑ i, p i * ‖z i - center p z‖ ^ 2) + ‖center p z - a‖ ^ 2 =
      ∑ i, p i * ‖z i - a‖ ^ 2 := by
  have step (b : ℂ) := h.centered z b
  simp only [h.disagreement, sub_sub_sub_cancel_right] at step
  have key : (center p z * conj (center p z)).re = ‖center p z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have sub : ‖center p z - a‖ ^ 2 =
      ‖center p z‖ ^ 2 - 2 * (center p z * conj a).re + ‖a‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith only [step a, step (center p z), key, sub]

theorem Balanced.rank_one (h : Balanced p w) (z : ι → ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    |cross w z - ‖a‖ ^ 2| ≤ (∑ i, p i * ‖z i - a‖ ^ 2) +
      r * ‖center p z - a‖ ^ 2 + (1 / r) * ‖a‖ ^ 2 := by
  have hc := h.abs_cross (fun i => z i - a)
  rw [h.centered] at hc
  have hl := Complex.abs_re_le_norm ((center p z - a) * conj a)
  rw [norm_mul, Complex.norm_conj, sub_mul, Complex.sub_re,
    show (a * conj a).re = ‖a‖ ^ 2 by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring] at hl
  have hy : 2 * (‖center p z - a‖ * ‖a‖) ≤ r * ‖center p z - a‖ ^ 2 + 1 / r * ‖a‖ ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (r * ‖center p z - a‖ - ‖a‖)]
  obtain ⟨hm,hp⟩ := abs_le.mp hc
  obtain ⟨hm',hp'⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open AddCircle
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

def wave (s : Finset ℕ) (b : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ s, (b n : ℂ) * fourier (n : ℤ) x

theorem continuous_wave (s : Finset ℕ) (b : ℕ → ℝ) : Continuous (wave s b) := by
  unfold wave
  fun_prop

theorem wave_sub (s : Finset ℕ) (b c : ℕ → ℝ) (x : AddCircle (1 : ℝ)) :
    wave s b x - wave s c x = wave s (fun n => b n - c n) x := by
  simp [wave, sub_mul, Finset.sum_sub_distrib]

theorem wave_coeff (s : Finset ℕ) (b : ℕ → ℝ) {n : ℕ} (hn : n ∈ s) :
    fourierCoeff (wave s b) (n : ℤ) = (b n : ℂ) := by
  let f (m : ℕ) (x : AddCircle (1 : ℝ)) := (b m : ℂ) * fourier (m : ℤ) x
  have hf (m : ℕ) (_ : m ∈ s) : Integrable (f m) μ :=
    (show Continuous (f m) by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show wave s b = ∑ m ∈ s, f m by funext x; simp [wave, f],
    fourierCoeff.sum s f hf, Finset.sum_apply, Finset.sum_eq_single_of_mem n hn]
  · unfold f
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    simp
  · intro m _ hne
    unfold f
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne (by omega : (n : ℤ) ≠ m)]
    simp

theorem parseval (s : Finset ℕ) (b : ℕ → ℝ) :
    (∫ x, ‖wave s b x‖ ^ 2 ∂μ) = ∑ n ∈ s, b n ^ 2 := by
  let F := wave s b
  have cont := continuous_wave s b
  have hh : Integrable (fun x => conj (F x) * F x) μ :=
    (show Continuous (fun x => conj (F x) * F x) by unfold F; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw (x) : ‖F x‖ ^ 2 = (conj (F x) * F x).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have ex (x) : conj (F x) * F x =
      ∑ n ∈ s, (b n : ℂ) * (fourier (-(n : ℤ)) x * F x) := by
    change conj (∑ n ∈ s, (b n : ℂ) * fourier (n : ℤ) x) * F x = _
    simp only [map_sum, map_mul, Complex.conj_ofReal, fourier_neg, Finset.sum_mul, mul_assoc]
  change (∫ x, ‖F x‖ ^ 2 ∂μ) = _
  simp_rw [hw]
  rw [show (∫ x, (conj (F x) * F x).re ∂μ) = (∫ x, conj (F x) * F x ∂μ).re from integral_re hh]
  simp_rw [ex]
  rw [integral_finsetSum, Complex.re_sum]
  · apply sum_congr rfl
    intro n hn
    rw [integral_const_mul]
    have he := wave_coeff s b hn
    simp only [fourierCoeff, smul_eq_mul] at he
    unfold F
    rw [he]
    simp [pow_two]
  · intro n _
    exact (show Continuous (fun x => (b n : ℂ) * (fourier (-(n : ℤ)) x * F x)) by
      unfold F; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem intCircle {E : Type*} [NormedAddCommGroup E] {f : AddCircle (1 : ℝ) → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrated total variation. The coupling may be selected independently at every
frequency. Its measurability enters only through integrability of the observable. -/
theorem arc_bound (s : Finset ℕ) (p : ι → ℝ) (w : AddCircle (1 : ℝ) → ι → ι → ℝ)
    (hw : ∀ x, Balanced p (w x)) (b : ι → ℕ → ℝ) (a m : ℕ → ℝ)
    (hm : ∀ x, center p (fun i => wave s (b i) x) = wave s m x)
    (F : AddCircle (1 : ℝ) → ℝ) (hint : Integrable F μ)
    (hf : ∀ x, |F x| ≤ |cross (w x) (fun i => wave s (b i) x) - ‖wave s a x‖ ^ 2|)
    {r : ℝ} (hr : 0 < r) :
    |∫ x, F x ∂μ| ≤ (∑ i, p i * ∑ n ∈ s, (b i n - a n) ^ 2) +
      r * (∑ n ∈ s, (m n - a n) ^ 2) + (1 / r) * ∑ n ∈ s, a n ^ 2 := by
  let Q (c : ℕ → ℝ) (x : AddCircle (1 : ℝ)) := ‖wave s c x‖ ^ 2
  have hq (c : ℕ → ℝ) : Integrable (Q c) μ :=
    intCircle ((continuous_wave s c).norm.pow 2)
  let U (i : ι) := fun x => p i * Q (fun n => b i n - a n) x
  have hu (i : ι) (_ : i ∈ univ) : Integrable (U i) μ := (hq _).const_mul _
  have hu' := integrable_finsetSum _ hu
  have hv := (hq (fun n => m n - a n)).const_mul r
  have hz := (hq a).const_mul (1/r)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint.norm
    ((hu'.add hv).add hz) ?_).trans_eq ?_)
  · intro x
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have h := (hw x).rank_one (fun i => wave s (b i) x) (wave s a x) hr
    rw [hm x] at h
    simp_rw [wave_sub] at h
    exact (hf x).trans h
  · have huv : Integrable (fun x => (∑ i, U i x) + r * Q (fun n => m n - a n) x) μ := hu'.add hv
    simp only [Pi.add_apply]
    rw [integral_add huv hz, integral_add hu' hv, integral_finsetSum _ hu]
    simp only [U, Q, integral_const_mul, parseval]

/-- Includes the half-turn permutation on an even number of bands. -/
theorem permutation (σ : Equiv.Perm ι) [Nonempty ι] [DecidableEq ι] :
    Balanced (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (fun i j => if σ i = j then (Fintype.card ι : ℝ)⁻¹ else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  constructor
  · intro i j; split <;> positivity
  · intro i; simp
  · intro j
    rw [sum_eq_single_of_mem (σ.symm j) (mem_univ _)]
    · simp
    · intro b _ hb
      exact if_neg (fun e => hb (σ.injective (by simpa using e)))
  · simp [hc]

end RiemannResearch.Analysis.FMZBands
