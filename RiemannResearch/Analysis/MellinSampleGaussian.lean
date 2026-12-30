import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The Gaussian signed average in Mellin sampling at zeta ordinates

The argument follows Christian Noack's research note *Mellin sampling at zeta
ordinates*, page 5, Theorem B. The compact interval is treated with rational
bounds and all power sums count the supplied ordinates with multiplicity.
The analytic inputs from the explicit formula of Carneiro, Chandee and
Milinovich (arXiv:1309.1526, Lemma 5) are separated from its consequences.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace RiemannResearch.Analysis.MellinSampleGaussian

def shift : ℝ := Real.exp (4 * Real.pi)

def phase (y : ℝ) : ℝ := Real.log (shift + y)

def sample (t y : ℝ) : ℝ := Real.cos (t * phase y)

set_option maxHeartbeats 2000000 in
-- Normalize two degree-11 Taylor polynomials with exact rational coefficients.
private theorem expQuarter :
    2.19328005 < Real.exp (Real.pi / 4) ∧ Real.exp (Real.pi / 4) < 2.193280051 := by
  have hl := (abs_le.mp (Real.exp_bound (x := 0.785398163397) (n := 12)
    (by norm_num) (by decide))).1
  have hu := Real.exp_bound' (x := 0.785398163398) (n := 12)
    (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl hu
  constructor
  · have h : Real.exp 0.785398163397 < Real.exp (Real.pi / 4) :=
      Real.exp_lt_exp.mpr (by linarith only [Real.pi_gt_d20])
    linarith only [hl,h]
  · have h : Real.exp (Real.pi / 4) < Real.exp 0.785398163398 :=
      Real.exp_lt_exp.mpr (by linarith only [Real.pi_lt_d20])
    linarith only [hu,h]

/-- Rational outward enclosure. We raise a degree-11 Taylor enclosure to
the sixteenth power to keep the error bound within its unit radius. -/
theorem shift_bounds : 286751.31 < shift ∧ shift < 286751.32 := by
  have he : shift = Real.exp (Real.pi / 4) ^ 16 := by
    unfold shift
    have h (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [show 4 * Real.pi = 2 * (2 * (2 * (2 * (Real.pi / 4)))) by ring,
      h, h, h, h]
    ring
  rw [he]
  exact ⟨lt_of_lt_of_le (by norm_num : (286751.31 : ℝ) < 2.19328005 ^ 16)
    (pow_le_pow_left₀ (by norm_num) expQuarter.1.le 16),
    lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le expQuarter.2.le 16)
      (by norm_num)⟩

theorem central_factorization : (286752 : ℕ) = 2^5 * 3 * 29 * 103 := by decide

theorem central_not_prime_pow : ¬ IsPrimePow (286752 : ℕ) := by
  intro h
  exact (by decide : ¬ IsPrimePow (6 : ℕ)) (h.dvd (by decide) (by decide))

theorem unique_integer {n : ℕ} :
    (n : ℝ) ∈ Set.Icc shift (shift + 1) ↔ n = 286752 := by
  obtain ⟨hl,hu⟩ := shift_bounds
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ : (286751 : ℝ) < (n : ℝ) := by linarith
    have h₄ : (n : ℝ) < (286753 : ℝ) := by linarith
    have H₃ : 286751 < n := by exact_mod_cast h₃
    have H₄ : n < 286753 := by exact_mod_cast h₄
    omega
  · rintro rfl
    constructor <;> norm_num <;> linarith

theorem prime_power_exclusion {n : ℕ} (hn : IsPrimePow n) :
    (n : ℝ) ∉ Set.Icc shift (shift + 1) := by
  intro h
  exact central_not_prime_pow (unique_integer.mp h ▸ hn)

def gap : ℝ := min (Real.log shift - Real.log 286751)
  (Real.log 286753 - Real.log (shift + 1))

theorem gap_pos : 0 < gap := by
  obtain ⟨hl,hu⟩ := shift_bounds
  exact lt_min (sub_pos.mpr (Real.log_lt_log (by norm_num) (by linarith)))
    (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith)))

/-- Positive distance of the complete log band from both Fourier peaks. -/
theorem phase_gap {n : ℕ} (hn : IsPrimePow n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gap ≤ |Real.log n - phase y| ∧ gap ≤ |Real.log n + phase y| := by
  obtain ⟨hy₀,hy₁⟩ := hy
  have hb := shift_bounds.1
  have hp : 1 ≤ shift + y := by linarith
  have hp' : 0 < shift + y := by linarith
  have hs : 0 ≤ phase y := Real.log_nonneg hp
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn.one_lt.le
  have ht := Real.log_nonneg hn'
  have hm : |Real.log n - phase y| ≤ |Real.log n + phase y| := by
    rw [abs_of_nonneg (add_nonneg ht hs)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  suffices hg : gap ≤ |Real.log n - phase y| from ⟨hg,hg.trans hm⟩
  have hne : n ≠ 286752 := by
    rintro rfl
    exact central_not_prime_pow hn
  rcases (show n ≤ 286751 ∨ 286753 ≤ n by omega) with h | h
  · have h₁ := Real.log_le_log (show 0 < (n : ℝ) by linarith)
      (show (n : ℝ) ≤ 286751 by exact_mod_cast h)
    have h₂ : Real.log shift ≤ phase y :=
      Real.log_le_log (by linarith) (le_add_of_nonneg_right hy₀)
    refine (min_le_left _ _).trans ((show Real.log shift - Real.log 286751 ≤
      -(Real.log n - phase y) by linarith).trans (neg_le_abs _))
  · have h₁ := Real.log_le_log (show (0 : ℝ) < 286753 by norm_num)
      (show (286753 : ℝ) ≤ n by exact_mod_cast h)
    have h₂ : phase y ≤ Real.log (shift + 1) :=
      Real.log_le_log hp' (by linarith)
    refine (min_le_right _ _).trans ((sub_le_sub h₁ h₂).trans (le_abs_self _))

open ArithmeticFunction

theorem mangoldt_gap {n : ℕ} (hn : vonMangoldt n ≠ 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gap ≤ |Real.log n - phase y| ∧ gap ≤ |Real.log n + phase y| :=
  phase_gap (vonMangoldt_ne_zero_iff.mp hn) hy

/-- Positive-frequency absolute majorant in angular frequency. The other
peak has no larger modulus since both logarithms are nonnegative. -/
def primeTerm (R y : ℝ) (n : ℕ) : ℝ :=
  vonMangoldt n / Real.sqrt n *
    Real.exp (-(R / 2) * (Real.log n - phase y)^2)

def envelopeConstant : ℝ := Real.exp (9 + 3 * Real.log (shift + 1))

def primeBound (R : ℝ) : ℝ :=
  Real.exp (-(gap^2 / 4) * R) * envelopeConstant

theorem term_pos (R y : ℝ) (n : ℕ) : 0 ≤ primeTerm R y n :=
  mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem primeBound_pos (R : ℝ) : 0 < primeBound R :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Splitting the Gaussian exponent and completing a square gives an
explicit summable majorant uniform over the whole reading interval. -/
theorem prime_majorant {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : primeTerm R y n ≤ primeBound R * (1 / (n : ℝ)^2) := by
  by_cases hn : vonMangoldt n = 0
  · rw [primeTerm,hn,zero_div,zero_mul]
    exact mul_nonneg (primeBound_pos R).le (by positivity)
  have hn' := (vonMangoldt_ne_zero_iff.mp hn).one_lt
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hp : 0 < (n : ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt n := by
    have := Real.sq_sqrt hp.le
    nlinarith [Real.sqrt_nonneg n]
  have hv : vonMangoldt n / Real.sqrt n ≤ (n : ℝ) :=
    (div_le_self vonMangoldt_nonneg hs).trans
      (vonMangoldt_le_log.trans (by linarith [Real.log_le_sub_one_of_pos hp]))
  have hlog : phase y ≤ Real.log (shift + 1) :=
    Real.log_le_log (by linarith [shift_bounds.1, hy.1]) (by linarith [hy.2])
  have hsq := pow_le_pow_left₀ gap_pos.le (mangoldt_gap hn hy).1 2
  rw [sq_abs] at hsq
  have he : -(R / 2) * (Real.log n - phase y)^2 ≤
      -(gap^2 / 4) * R + (9 + 3 * Real.log (shift + 1)) - 3 * Real.log n := by
    linarith only [mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (Real.log n - phase y)),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ R by linarith),
      sq_nonneg (Real.log n - phase y - 6), hlog]
  refine (mul_le_mul hv (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hp.le).trans ?_
  have hp3 : Real.exp (3 * Real.log n) = (n : ℝ)^3 := by
    rw [show (3 : ℝ) * Real.log n = Real.log n + Real.log n + Real.log n by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hp]
    ring
  rw [Real.exp_sub, Real.exp_add, hp3]
  unfold primeBound envelopeConstant
  exact le_of_eq (by field_simp <;> ring)

def inverseSquareMass : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2

theorem series_bound {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Summable (primeTerm R y) ∧
      (∑' n, primeTerm R y n) ≤ primeBound R * inverseSquareMass := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (primeBound R)
  have hs := Summable.of_nonneg_of_le (term_pos R y) (prime_majorant hR hy) h
  refine ⟨hs, ?_⟩
  unfold inverseSquareMass
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (prime_majorant hR hy) h

/-- The index can enumerate positive ordinates repeatedly, one label per zero. -/
def weight (R t : ℝ) : ℝ := Real.exp (-((t - R)^2) / (2 * R))

variable {ι : Type*}

def mass (γ : ι → ℝ) (R : ℝ) : ℝ := ∑' i, weight R (γ i)

def average (γ : ι → ℝ) (R : ℝ) (g : ℝ → ℝ) : ℝ :=
  (mass γ R)⁻¹ * ∑' i, weight R (γ i) * g (γ i)

def kernel (γ : ι → ℝ) (R y : ℝ) : ℝ :=
  average γ R (fun t => sample t y)

abbrev Reading := Set.Icc (0 : ℝ) 1

def readingMean (μ : Measure Reading) (t : ℝ) : ℝ :=
  ∫ y : Reading, sample t y ∂μ

theorem reading_integral [Countable ι] {γ : ι → ℝ} {R : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (μ : Measure Reading) [IsProbabilityMeasure μ] :
    HasSum (fun i => weight R (γ i) * readingMean μ (γ i))
      (∫ y : Reading, ∑' i, weight R (γ i) * sample (γ i) y ∂μ) := by
  let F : ι → Reading → ℝ := fun i y => weight R (γ i) * sample (γ i) y
  have hb (i : ι) (y : Reading) : ‖F i y‖ ≤ weight R (γ i) := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < weight R (γ i) from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hc (i : ι) : Continuous (F i) := by
    have hh : Continuous (fun y : Reading => shift + (y : ℝ)) :=
      continuous_const.add continuous_subtype_val
    have hl := hh.log (fun y => (show 0 < shift + (y : ℝ) from
      add_pos_of_pos_of_nonneg (Real.exp_pos _) y.property.1).ne')
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hl))
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun y => ∑' i, F i y) (fun i _ => weight R (γ i))
    (fun i => (hc i).aestronglyMeasurable)
    (fun i => ae_of_all _ (hb i)) (ae_of_all _ (fun _ => hs))
    (integrable_const _) (ae_of_all _ (fun y => (hs.of_norm_bounded (fun i => hb i y)).hasSum))
  unfold F at h
  simp only [integral_const_mul] at h
  exact h

theorem average_as_integral [Countable ι] {γ : ι → ℝ} {R : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (μ : Measure Reading) [IsProbabilityMeasure μ] :
    average γ R (readingMean μ) = ∫ y : Reading, kernel γ R y ∂μ := by
  unfold kernel average
  rw [integral_const_mul, (reading_integral hs μ).tsum_eq]

theorem signed_bound [Countable ι] {γ : ι → ℝ} {R C : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (hk : ∀ y : Reading, |kernel γ R y| ≤ C)
    (μ ν : Measure Reading) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |average γ R (fun t => readingMean μ t - readingMean ν t)| ≤ 2 * C := by
  have h (m : Measure Reading) [IsProbabilityMeasure m] : |average γ R (readingMean m)| ≤ C := by
    rw [average_as_integral hs]
    have hb := norm_integral_le_of_norm_le_const (μ := m)
      (f := fun y : Reading => kernel γ R y) (C := C)
      (ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact hk y))
    simpa [Real.norm_eq_abs] using hb
  have he : average γ R (fun t => readingMean μ t - readingMean ν t) =
      average γ R (readingMean μ) - average γ R (readingMean ν) := by
    unfold average
    simp only [mul_sub]
    rw [Summable.tsum_sub (reading_integral hs μ).summable (reading_integral hs ν).summable,
      mul_sub]
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h μ) (h ν))

/-- The Gaussian explicit-formula comparison left to supply analytically.
Here the left side uses the unnormalized positive-ordinate series. The
exponential term includes the archimedean integral, the poles, the zero
frequency and the reflected negative-height packet. For the prime term we
retain the entire majorant with its `√R` Fourier factor. -/
def GaussianComparison (γ : ι → ℝ) : Prop :=
  ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop, (Summable fun i => weight R (γ i)) ∧ Real.sqrt R ≤ mass γ R ∧
      ∀ y : Reading, |∑' i, weight R (γ i) * sample (γ i) y| ≤
        K * Real.exp (-c * R) + K * Real.sqrt R * ∑' n, primeTerm R y n

/-- Reduction of the Gaussian explicit-formula bound to a uniform estimate
on every reading, without any hypothesis on the distribution of readings. -/
theorem kernel_decay {γ : ι → ℝ} (h : GaussianComparison γ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, (Summable fun i => weight R (γ i)) ∧
        ∀ y : Reading, |kernel γ R y| ≤ K * Real.exp (-c * R) := by
  obtain ⟨K,c,hK,hc,hcomp⟩ := h
  let d := min c (gap^2 / 4)
  have hd : 0 < d := lt_min hc (by have := gap_pos; positivity)
  have he : 0 ≤ envelopeConstant := (Real.exp_pos _).le
  have hi : 0 ≤ inverseSquareMass := tsum_nonneg (fun _ => by positivity)
  refine ⟨K + K * envelopeConstant * inverseSquareMass,d,by positivity,hd,?_⟩
  filter_upwards [hcomp,eventually_ge_atTop (1 : ℝ)] with R hR hR'
  obtain ⟨hs,hm,hp⟩ := hR
  refine ⟨hs,fun y => ?_⟩
  have hr : 0 ≤ R := by linarith
  have h1 : 1 ≤ Real.sqrt R := by nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg R]
  have hz : 0 < mass γ R := by linarith
  have hm' : 1 ≤ mass γ R := h1.trans hm
  have hb (a : ℝ) (ha : d ≤ a) :
      Real.exp (-a * R) ≤ Real.exp (-d * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hr)
  have ht := (series_bound hR' y.property).2.trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb _ (min_le_right _ _)) he) hi
  have hh : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  unfold kernel average
  rw [abs_mul, abs_of_pos (inv_pos.mpr hz), inv_mul_le_iff₀ hz]
  refine (hp y).trans ?_
  calc
    _ ≤ K * mass γ R * Real.exp (-d * R) +
        K * mass γ R * (Real.exp (-d * R) * envelopeConstant * inverseSquareMass) := by
      apply add_le_add
      · exact mul_le_mul (le_mul_of_one_le_right hK hm') (hb _ (min_le_left _ _))
          (Real.exp_pos _).le (mul_nonneg hK hz.le)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hm hK) ht hh (mul_nonneg hK hz.le)
    _ = _ := by ring

/-- Theorem B, uniform even over the two probability laws. In particular
the estimate is independent of the height parameter in an actual law. -/
theorem signed_average_decay [Countable ι] {γ : ι → ℝ} (h : GaussianComparison γ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, ∀ (μ ν : Measure Reading),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        |average γ R (fun t => readingMean μ t - readingMean ν t)| ≤
          K * Real.exp (-c * R) := by
  obtain ⟨K,c,hK,hc,hf⟩ := kernel_decay h
  refine ⟨2 * K,c,by positivity,hc,?_⟩
  filter_upwards [hf] with R hR μ ν hμ hν
  rw [mul_assoc]
  exact signed_bound hR.1 hR.2 μ ν


end RiemannResearch.Analysis.MellinSampleGaussian
