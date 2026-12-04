import RiemannResearch.Analysis.DyadicMixedFrequency
import RiemannResearch.Analysis.InterpolatedPrimeWordEnergy
import RiemannResearch.Analysis.ActualZeroTriangularIntegral
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryAllPairWordRounding
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroLoglogRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Positive zeta-ordinate pairs from dyadic mixed-rational FMZ remainders

This specializes the all-frequency dyadic rounding of the prime-power Parseval
handoff to actual occurrences. The full ordered equal-ordinate atom survives
inside the integral. Two neighboring logarithmic nodes attain the same
log(T)/T rate with quadratic denominators that single-node rounding attains
with cubic denominators.
The sine-kernel limit of the integral is a separate analytic obligation.
-/

noncomputable section

open Filter MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.DyadicMixedFrequency

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryAllPairWordRounding MontgomeryPositiveGap

/-- The centered rational FMZ remainder at a dyadic mixed word. -/
def actualDyadicRemainder (k : ℕ) (T x : ℝ) : ℂ :=
  centeredRationalOrdinate T (roundedRatio k x).1 (roundedRatio k x).2 / (T : ℂ) -
    rationalFMZMain (roundedRatio k x).1 (roundedRatio k x).2

/-- Signed difference between the unfolded strict-positive statistic and the
complete collision-subtracted mixed-word integral. -/
def actualDyadicPairError (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) : ℝ :=
  positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
      unfoldedCutoff T -
    (∫ v, w v * (T ^ 2 * Complex.normSq (actualDyadicRemainder k T (Real.log T * v)) -
      (actualCollision T : ℝ))) / (2 * unfoldedCutoff T)

theorem actualDyadicPairIdentity (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) :
    positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
        unfoldedCutoff T =
      (∫ v, w v * (T ^ 2 * Complex.normSq (actualDyadicRemainder k T (Real.log T * v)) -
        (actualCollision T : ℝ))) / (2 * unfoldedCutoff T) + actualDyadicPairError k T w f := by
  unfold actualDyadicPairError
  ring

private theorem actual_normSq_remainder (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Complex.normSq (occurrenceAmplitude (copyOrdinate T) (frequency k x)) =
      T ^ 2 * Complex.normSq (actualDyadicRemainder k T x) := by
  have h := dyadic_ordinate_eq_remainder k T x
  change ordinateSum T (frequency k x) / (T : ℂ) = actualDyadicRemainder k T x at h
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have he := (div_eq_iff ht).mp h
  rw [actual_occurrenceAmplitude, he, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- Finite normalized formula for all strictly positive gaps. Fourier inversion
is specified for the chosen real cosine weight. Multiplicities enter through
the actual copies and their ordered same-ordinate collision atom. -/
theorem actualPositiveTestDyadic_error (k : ℕ) {T : ℝ} (hT : 1 < T)
    {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
       ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    |actualDyadicPairError k T w f| ≤
      (∫ v, |w v|) * ((Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) *
        (T * (1 / (denominator k : ℝ)))) / (2 * unfoldedCutoff T) := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hy (i j : Copies T) : |copyOrdinate T i - copyOrdinate T j| ≤ T := by
    have hi := (mem_cutoff.mp i.1.property).2
    have hj := (mem_cutoff.mp j.1.property).2
    dsimp only [copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hφ : Measurable (fun v : ℝ => Real.log T * v) :=
    measurable_const.mul measurable_id
  have h := integrated_dyadic_frequency_error k (copyOrdinate T) ht.le hy hw hφ
  have he := integrated_normSq_sub_collision (copyOrdinate T) hw hφ
  rw [← funext hinv] at he
  rw [he] at h
  simp_rw [actual_normSq_remainder k ht] at h
  rw [card_copies] at h
  unfold actualDyadicPairError
  have hr (P Z : ℝ) : |P / unfoldedCutoff T - Z / (2 * unfoldedCutoff T)| =
      |2 * P - Z| / (2 * unfoldedCutoff T) := by
    rw [show P / unfoldedCutoff T - Z / (2 * unfoldedCutoff T) =
      (2 * P - Z) / (2 * unfoldedCutoff T) by field_simp]
    rw [abs_div, abs_of_pos (show 0 < 2 * unfoldedCutoff T by positivity)]
  rw [hr]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- A single absolute constant works for every integrable weight, every
T ≥ 9, and every dyadic denominator at least T³. -/
theorem actualPositiveTestDyadic_log_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 9 ≤ T → ∀ (k : ℕ), T ^ 3 ≤ (denominator k : ℝ) →
      ∀ {w f : ℝ → ℝ}, Integrable w →
      (∀ d, f (Real.log T / (2 * Real.pi) * d) =
        ∫ v, w v * Real.cos (d * (Real.log T * v))) →
      |actualDyadicPairError k T w f| ≤
        (∫ v, |w v|) * C * (Real.log T / T) := by
  obtain ⟨A, hA, hN⟩ := exists_count_le_height_log
  refine ⟨Real.pi * A ^ 2, by positivity, ?_⟩
  intro T hT k hQ w f hw hinv
  have ht : 1 < T := by linarith
  have ht0 : 0 < T := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hi : 0 ≤ ∫ v, |w v| := integral_nonneg (fun _ => abs_nonneg _)
  have hN' : ((Ncount 0 T - 1 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast (Nat.sub_le (Ncount 0 T) 1)
  have hp := mul_le_mul (hN T hT) (hN'.trans (hN T hT)) (by positivity)
    (by positivity : 0 ≤ A * T * Real.log T)
  have hq := one_div_le_one_div_of_le (pow_pos ht0 3) hQ
  have hb := mul_le_mul hp (mul_le_mul_of_nonneg_left hq ht0.le) (by positivity)
    (by positivity : 0 ≤ (A * T * Real.log T) * (A * T * Real.log T))
  refine (actualPositiveTestDyadic_error k ht hw hinv).trans ?_
  calc
    _ ≤ (∫ v, |w v|) * (((A * T * Real.log T) * (A * T * Real.log T)) *
          (T * (1 / T ^ 3))) / (2 * unfoldedCutoff T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hi) (by positivity)
    _ = _ := by
      unfold unfoldedCutoff
      field_simp [ht0.ne', hl.ne', Real.pi_ne_zero]

open scoped BigOperators

/-- At each physical frequency, use the two centered rational FMZ remainders
corresponding to the consecutive odd numerators. -/
def actualDyadicBracketRemainder (k : ℕ) (upper : Bool) (T x : ℝ) : ℂ :=
  centeredRationalOrdinate T (bracketRatio k upper x).1 (bracketRatio k upper x).2 / (T : ℂ) -
    rationalFMZMain (bracketRatio k upper x).1 (bracketRatio k upper x).2

def actualDyadicBracketEnergy (k : ℕ) (T x : ℝ) : ℝ :=
  blend (bracketFraction k x)
    (T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k false T x))
    (T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k true T x))

/-- The full ordered collision atom has coefficient one across the logarithmic cell. -/
theorem actualDyadicBracketEnergy_sub_collision (k : ℕ) (T x : ℝ) :
    actualDyadicBracketEnergy k T x - (actualCollision T : ℝ) =
      blend (bracketFraction k x)
        (T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k false T x) -
          (actualCollision T : ℝ))
        (T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k true T x) -
          (actualCollision T : ℝ)) := by
  unfold actualDyadicBracketEnergy blend
  ring

def actualDyadicBracketPairError (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) : ℝ :=
  positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
      unfoldedCutoff T -
    (∫ v, w v * (actualDyadicBracketEnergy k T (Real.log T * v) -
      (actualCollision T : ℝ))) / (2 * unfoldedCutoff T)

theorem actualDyadicBracketPairIdentity (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) :
    positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
        unfoldedCutoff T =
      (∫ v, w v * (actualDyadicBracketEnergy k T (Real.log T * v) -
        (actualCollision T : ℝ))) / (2 * unfoldedCutoff T) +
        actualDyadicBracketPairError k T w f := by
  unfold actualDyadicBracketPairError
  ring

private theorem bracket_normSq_remainder (k : ℕ) (hQ : 4 ≤ denominator k)
    (upper : Bool) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Complex.normSq (occurrenceAmplitude (copyOrdinate T) (bracketFrequency k upper x)) =
      T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k upper T x) := by
  have h := bracket_ordinate_eq_remainder k hQ upper T x
  change ordinateSum T (bracketFrequency k upper x) / (T : ℂ) =
    actualDyadicBracketRemainder k upper T x at h
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [actual_occurrenceAmplitude, (div_eq_iff ht).mp h, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- Removing the equal-ordinate atom from the two FMZ squares leaves exactly
twice the logarithmic interpolation of the strict-positive pair sums. -/
theorem actualDyadicBracketEnergy_eq_positivePairBlend (k : ℕ) (hQ : 4 ≤ denominator k)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    actualDyadicBracketEnergy k T x - (actualCollision T : ℝ) =
      2 * blend (bracketFraction k x)
        (positiveTestSum (copyOrdinate T) (fun d => Real.cos (d * bracketFrequency k false x)))
        (positiveTestSum (copyOrdinate T) (fun d => Real.cos (d * bracketFrequency k true x))) := by
  rw [actualDyadicBracketEnergy_sub_collision,
    ← bracket_normSq_remainder k hQ false hT x, ← bracket_normSq_remainder k hQ true hT x]
  simp only [actualCollision, normSq_sub_collision, blend]
  ring

/-- The pointwise interpolation error counts ordered pairs of unequal ordinates.
In particular every tied pair of distinct occurrence labels has exactly zero error.
Source: user-provided logarithmic interpolation argument. -/
theorem bracketPower_error {ι : Type*} [Fintype ι] (k : ℕ) (hQ : 4 ≤ denominator k)
    (y : ι → ℝ) {T : ℝ} (hy : ∀ i j, |y i - y j| ≤ T) (x : ℝ) :
    |Complex.normSq (occurrenceAmplitude y x) - blend (bracketFraction k x)
      (Complex.normSq (occurrenceAmplitude y (bracketFrequency k false x)))
      (Complex.normSq (occurrenceAmplitude y (bracketFrequency k true x)))| ≤
      ((Fintype.card ι : ℝ) ^ 2 - (occurrenceCollision y : ℝ)) *
        (T ^ 2 / (2 * ((denominator k : ℝ) - 1) ^ 2)) := by
  classical
  let a := bracketFrequency k false x
  let b := bracketFrequency k true x
  let t := bracketFraction k x
  let q := (denominator k : ℝ) - 1
  let K := T ^ 2 / (2 * q ^ 2)
  have hq : 0 < q := by
    have hqr : (4 : ℝ) ≤ (denominator k : ℝ) := by exact_mod_cast hQ
    dsimp [q]
    linarith
  obtain ⟨_, _, hab, hwidth⟩ := bracketFrequency_spec k hQ x
  obtain ⟨ht, ht', hx⟩ := bracketFraction_spec k hQ x
  let e (i j : ι) := Real.cos ((y i - y j) * x) -
    blend t (Real.cos ((y i - y j) * a)) (Real.cos ((y i - y j) * b))
  have hwidthSq : (b-a)^2 ≤ (2 / q)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hwidth 2
  have he (i j : ι) : |e i j| ≤ (1 - (if y i = y j then 1 else 0)) * K := by
    by_cases hij : y i = y j
    · simp [e, hij, blend]
    · simp only [if_neg hij, sub_zero, one_mul]
      have hd : (y i - y j)^2 ≤ T^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy i j) 2
      have hcos := cos_barycentric_error (y i - y j) a b t ht ht'
      change x = a + t * (b - a) at hx
      rw [← hx] at hcos
      calc
        |e i j| ≤ (y i - y j)^2 * (b-a)^2 / 8 := hcos
        _ ≤ T^2 * (2/q)^2 / 8 := div_le_div_of_nonneg_right
          (mul_le_mul hd hwidthSq (sq_nonneg _) (sq_nonneg _)) (by norm_num)
        _ = K := by dsimp only [K]; field_simp [hq.ne']; ring
  have hsplit : Complex.normSq (occurrenceAmplitude y x) -
      blend t (Complex.normSq (occurrenceAmplitude y a))
        (Complex.normSq (occurrenceAmplitude y b)) =
      ∑ i, ∑ j, e i j := by
    simp only [e, blend, occurrenceAmplitude_normSq, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  calc
    _ ≤ ∑ i, ∑ j, |e i j| := (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j, (1 - (if y i = y j then 1 else 0)) * K :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = _ := by
      have hc : (occurrenceCollision y : ℝ) =
          ∑ i, ∑ j, if y i = y j then (1 : ℝ) else 0 := by simp [occurrenceCollision]
      rw [hc]
      simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, K, q]
      ring

/-- Finite error of the signed collision-subtracted integral, with all analytic
multiplicities retained. No estimate for cancellation among the FMZ squares is used. -/
theorem actualPositiveTestDyadicBracket_collision_error (k : ℕ) (hQ : 4 ≤ denominator k)
    {T : ℝ} (hT : 1 < T) {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    |actualDyadicBracketPairError k T w f| ≤
      (∫ v, |w v|) * ((Ncount 0 T : ℝ) ^ 2 - (actualCollision T : ℝ)) * T ^ 2 /
        (4 * unfoldedCutoff T * ((denominator k : ℝ) - 1) ^ 2) := by
  let y := copyOrdinate T
  let B (u : ℝ) := Complex.normSq (occurrenceAmplitude y u)
  let I (u : ℝ) := blend (bracketFraction k u) (B (bracketFrequency k false u))
    (B (bracketFrequency k true u))
  let φ (v : ℝ) := Real.log T * v
  let C := (actualCollision T : ℝ)
  let q := (denominator k : ℝ) - 1
  let K := ((Ncount 0 T : ℝ) ^ 2 - C) * (T ^ 2 / (2 * q ^ 2))
  have ht := zero_lt_one.trans hT
  have hD : 0 < unfoldedCutoff T := by
    have hl := Real.log_pos hT
    unfold unfoldedCutoff
    positivity
  have hφ : Measurable φ := measurable_const.mul measurable_id
  have hBmeas : Measurable B := by
    simp_rw [show B = fun u => ∑ i : Copies T, ∑ j : Copies T, Real.cos ((y i - y j) * u) from
      funext (fun u => occurrenceAmplitude_normSq y u)]
    fun_prop
  have hImeas : Measurable I :=
    ((measurable_const.sub (measurable_bracketFraction k)).mul
      (hBmeas.comp (measurable_bracketFrequency k false))).add
      ((measurable_bracketFraction k).mul (hBmeas.comp (measurable_bracketFrequency k true)))
  have hy (i j : Copies T) : |y i - y j| ≤ T := by
    have hi := (mem_cutoff.mp i.1.property).2
    have hj := (mem_cutoff.mp j.1.property).2
    dsimp only [y, copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hK (u : ℝ) : |B u - I u| ≤ K := by
    simpa only [B, I, K, C, q, y, card_copies, actualCollision] using bracketPower_error k hQ y hy u
  have hBm (u : ℝ) : |B u - C| ≤ (Ncount 0 T : ℝ)^2 + |C| := by
    apply (abs_sub _ _).trans
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_ordinateSum_le_count T u) 2
    rw [show B u = ‖ordinateSum T u‖ ^ 2 by
      simp only [B, y, actual_occurrenceAmplitude, Complex.normSq_eq_norm_sq]]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add hn le_rfl
  have hIm (u : ℝ) : |I u - C| ≤ K + ((Ncount 0 T : ℝ)^2 + |C|) := by
    rw [show I u - C = (I u - B u) + (B u - C) by ring]
    exact (abs_add_le ..).trans (add_le_add (by simpa only [abs_sub_comm] using hK u) (hBm u))
  have h1 : Integrable (fun v => w v * (B (φ v) - C)) := hw.mul_bdd
    ((hBmeas.comp hφ).sub_const C).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simpa only [Real.norm_eq_abs] using hBm (φ v))
  have h2 : Integrable (fun v => w v * (I (φ v) - C)) := hw.mul_bdd
    ((hImeas.comp hφ).sub_const C).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simpa only [Real.norm_eq_abs] using hIm (φ v))
  have hd : |(∫ v, w v * (B (φ v) - C)) - ∫ v, w v * (I (φ v) - C)| ≤ (∫ v, |w v|) * K := by
    rw [← integral_sub h1 h2, ← integral_mul_const]
    calc
      _ ≤ ∫ v, |w v * (B (φ v) - C) - w v * (I (φ v) - C)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun v : ℝ => w v * (B (φ v) - C) - w v * (I (φ v) - C))
      _ ≤ _ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hw.abs.mul_const K) (Filter.Eventually.of_forall fun v => by
          change |w v * (B (φ v) - C) - w v * (I (φ v) - C)| ≤ |w v| * K
          rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
          exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _))
  have hExact := integrated_normSq_sub_collision y hw hφ
  rw [← funext hinv] at hExact
  change (∫ v, w v * (B (φ v) - C)) = _ at hExact
  rw [hExact] at hd
  have hi (u : ℝ) : actualDyadicBracketEnergy k T u = I u := by
    simp only [I, B, y, actualDyadicBracketEnergy,
      bracket_normSq_remainder k hQ false ht, bracket_normSq_remainder k hQ true ht]
  unfold actualDyadicBracketPairError
  simp_rw [hi]
  rw [show ∀ P Z : ℝ, P / unfoldedCutoff T - Z / (2 * unfoldedCutoff T) =
      (2 * P - Z) / (2 * unfoldedCutoff T) from fun P Z => by field_simp]
  rw [abs_div, abs_of_pos (show 0 < 2 * unfoldedCutoff T by positivity)]
  exact (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 2 * unfoldedCutoff T)).trans_eq (by
    dsimp only [K, C, q]
    have hqr : (4 : ℝ) ≤ (denominator k : ℝ) := by exact_mod_cast hQ
    have hq : (denominator k : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hD.ne', hq]; ring)

/-- Uniform finite estimate in terms of the number of ordered distinct occurrence labels. -/
theorem actualPositiveTestDyadicBracket_error (k : ℕ) (hQ : 4 ≤ denominator k)
    {T : ℝ} (hT : 1 < T) {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    |actualDyadicBracketPairError k T w f| ≤
      (∫ v, |w v|) * (Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) * T ^ 2 /
        (4 * unfoldedCutoff T * ((denominator k : ℝ) - 1) ^ 2) := by
  have hc : Ncount 0 T ≤ actualCollision T := by rw [actualCollision_eq_count_add_excess]; omega
  have hcount : (Ncount 0 T : ℝ)^2 - (actualCollision T : ℝ) ≤
      (Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) := by
    rcases (Ncount 0 T).eq_zero_or_pos with he | hp
    · simp [he]
    · rw [Nat.cast_sub hp, Nat.cast_one]
      have hcr : (Ncount 0 T : ℝ) ≤ (actualCollision T : ℝ) := by exact_mod_cast hc
      nlinarith
  have hD : 0 < unfoldedCutoff T := by
    have ht := zero_lt_one.trans hT
    have hl := Real.log_pos hT
    unfold unfoldedCutoff
    positivity
  have hw₀ : 0 ≤ ∫ v, |w v| := integral_nonneg fun _ => abs_nonneg _
  apply (actualPositiveTestDyadicBracket_collision_error k hQ hT hw hinv).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcount hw₀

/-- Both zero-bracketing mixed remainders retain the coherent zero-count peak.
For quadratic denominators the squared amplitude differs from the squared count
by a relative error of at most `T / (Q - 1)`. -/
theorem actualDyadicBracketRemainder_zero_error (k : ℕ) (hQ : 4 ≤ denominator k)
    (upper : Bool) {T : ℝ} (hT : 0 < T) :
    |T ^ 2 * Complex.normSq (actualDyadicBracketRemainder k upper T 0) -
      (Ncount 0 T : ℝ) ^ 2| ≤
      (Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) *
        (T / ((denominator k : ℝ) - 1)) := by
  have hy (i j : Copies T) : |copyOrdinate T i - copyOrdinate T j| ≤ T := by
    have hi := (mem_cutoff.mp i.1.property).2
    have hj := (mem_cutoff.mp j.1.property).2
    dsimp only [copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hzero : Complex.normSq (occurrenceAmplitude (copyOrdinate T) 0) =
      (Ncount 0 T : ℝ) ^ 2 := by
    rw [occurrenceAmplitude_normSq]
    simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_copies, pow_two]
  have he := normSq_frequency_error (copyOrdinate T) hy (bracketFrequency k upper 0) 0
  rw [bracket_normSq_remainder k hQ upper hT 0, hzero, card_copies, sub_zero] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hu := mul_le_mul_of_nonneg_left (bracketFrequency_zero_abs_le k hQ upper) hT.le
  simpa only [div_eq_mul_inv, one_mul] using hu

/-- The count bound yields a uniform second-order rate in the denominator
height. The constant is independent of the Fourier weight and cutoff. -/
theorem actualPositiveTestDyadicBracket_height_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 9 ≤ T → ∀ (k : ℕ), 4 ≤ denominator k →
      ∀ {w f : ℝ → ℝ}, Integrable w →
      (∀ d, f (Real.log T / (2 * Real.pi) * d) =
        ∫ v, w v * Real.cos (d * (Real.log T * v))) →
      |actualDyadicBracketPairError k T w f| ≤
        (∫ v, |w v|) * C * (T ^ 3 * Real.log T / (denominator k : ℝ) ^ 2) := by
  obtain ⟨A, hA, hN⟩ := exists_count_le_height_log
  refine ⟨2 * Real.pi * A ^ 2, by positivity, ?_⟩
  intro T hT k hQ w f hw hinv
  let Q := (denominator k : ℝ)
  have h4 : (4 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hQ
  have hq : 0 < Q := by linarith
  have ht : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hi : 0 ≤ ∫ v, |w v| := integral_nonneg (fun _ => abs_nonneg _)
  have hn : ((Ncount 0 T - 1 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast Nat.sub_le (Ncount 0 T) 1
  have hp := mul_le_mul (hN T hT) (hn.trans (hN T hT)) (by positivity)
    (by positivity : 0 ≤ A * T * Real.log T)
  have hq2 : Q ^ 2 ≤ 4 * (Q - 1) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ Q - 2 by linarith) (show 0 ≤ 3 * Q - 2 by linarith)]
  have hden : unfoldedCutoff T * Q ^ 2 ≤ 4 * unfoldedCutoff T * (Q - 1) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hq2 hD.le]
  refine (actualPositiveTestDyadicBracket_error k hQ ht hw hinv).trans ?_
  calc
    _ ≤ (∫ v, |w v|) * ((A * T * Real.log T) * (A * T * Real.log T)) * T ^ 2 /
          (4 * unfoldedCutoff T * (Q - 1) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_assoc (∫ v, |w v|) (Ncount 0 T : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hi) (sq_nonneg _)
    _ ≤ (∫ v, |w v|) * ((A * T * Real.log T) * (A * T * Real.log T)) * T ^ 2 /
          (unfoldedCutoff T * Q ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
      change _ = (∫ v, |w v|) * (2 * Real.pi * A ^ 2) * (T ^ 3 * Real.log T / Q ^ 2)
      unfold unfoldedCutoff
      field_simp [ht0.ne', hl.ne', hq.ne', Real.pi_ne_zero]

/-- Every dyadic denominator at least T² achieves the original log(T)/T rate. -/
theorem actualPositiveTestDyadicBracket_log_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 9 ≤ T → ∀ (k : ℕ), T ^ 2 ≤ (denominator k : ℝ) →
      ∀ {w f : ℝ → ℝ}, Integrable w →
      (∀ d, f (Real.log T / (2 * Real.pi) * d) =
        ∫ v, w v * Real.cos (d * (Real.log T * v))) →
      |actualDyadicBracketPairError k T w f| ≤
        (∫ v, |w v|) * C * (Real.log T / T) := by
  obtain ⟨C, hC, hr⟩ := actualPositiveTestDyadicBracket_height_rate
  refine ⟨C, hC, ?_⟩
  intro T hT k hQ w f hw hinv
  have ht : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hi : 0 ≤ ∫ v, |w v| := integral_nonneg (fun _ => abs_nonneg _)
  have h4 : (4 : ℝ) ≤ (denominator k : ℝ) := by nlinarith [sq_nonneg (T - 9)]
  have h4n : 4 ≤ denominator k := by exact_mod_cast h4
  have hd := pow_le_pow_left₀ (sq_nonneg T) hQ 2
  refine (hr T hT k h4n hw hinv).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hi hC.le)
  calc
    _ ≤ T ^ 3 * Real.log T / (T ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by field_simp [ht0.ne']

/-- The unconditional rational ordinate estimate specialized to either endpoint
of a moving logarithmic cell. Its dependence on Q and x enters via the product
of the rational word's two integer entries. -/
theorem eventually_actualDyadicBracketRemainder_loglog :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ), 4 ≤ denominator k →
      ∀ (upper : Bool) (x : ℝ), ‖actualDyadicBracketRemainder k upper T x‖ ≤
        (K * horizontalLogRate T) *
          (1 + Real.log ((denominator k : ℝ) * ((denominator k : ℝ) * Real.exp |x| + 2))) ^ 2 := by
  obtain ⟨K, hK, hr⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨K, hK, ?_⟩
  filter_upwards [hr, eventually_gt_atTop (1 : ℝ)] with T hT hT₁
  intro k hQ upper x
  let n := (bracketRatio k upper x).1
  let m := (bracketRatio k upper x).2
  obtain ⟨hn, hm, _⟩ := bracketRatio_spec k hQ upper x
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; exact_mod_cast hn.le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by dsimp only [m]; exact_mod_cast hm.le
  have hn0 := zero_lt_one.trans_le hn1
  have hm0 := zero_lt_one.trans_le hm1
  have hp : (n : ℝ) * (m : ℝ) ≤
      (denominator k : ℝ) * ((denominator k : ℝ) * Real.exp |x| + 2) :=
    bracketRatio_product_le k upper x
  have hpos := mul_pos hn0 hm0
  have hlog := Real.strictMonoOn_log.monotoneOn hpos (hpos.trans_le hp) hp
  rw [Real.log_mul hn0.ne' hm0.ne'] at hlog
  have hw : rationalModeWeight n m ≤
      1 + Real.log ((denominator k : ℝ) * ((denominator k : ℝ) * Real.exp |x| + 2)) := by
    unfold rationalModeWeight
    rw [abs_of_nonneg (add_nonneg (Real.log_nonneg hn1) (Real.log_nonneg hm1))]
    linarith only [hlog]
  have hw0 : 0 ≤ rationalModeWeight n m := by unfold rationalModeWeight; positivity
  have hs : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) (Real.log_pos hT₁).le
  exact (hT n m hn.le hm.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2) (mul_nonneg hK.le hs))

end RiemannResearch.Analysis.DyadicMixedFrequency
