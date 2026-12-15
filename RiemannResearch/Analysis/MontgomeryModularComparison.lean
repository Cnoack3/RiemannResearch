import RiemannResearch.Analysis.MontgomeryModularMoments
import RiemannResearch.Analysis.MontgomerySampledModularTrace
import RiemannResearch.Analysis.MontgomerySampledCountError
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomeryCofinalPrimeProbeTrace
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.SignedDyadicComparison
import RiemannResearch.Analysis.FirstHarmonicCounts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# A single periodic statistic of two forward counts

The comparison below only uses the residue of 2 + 4 K(q) - K(2q) modulo
a fixed integer. The cosine term gives a strict margin at equality of the
linearized means. This is a criterion for the positive-gap conjecture of
Goldston, Lee, Schettler and Suriajaya, arXiv:2503.15449, Section 4.
The fixed-period arithmetic comparison at unbounded periods remains open.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate FirstHarmonicCounts MontgomeryPrimeTrace SignedDyadicComparison

/-- The shift makes the reference mean at least one at every positive width. -/
def contrastTarget (q : ℝ) := 2 + 4 * sineGapMass q - sineGapMass (2*q)

def countContrast (T q : ℝ) (i : Copies T) : ℝ :=
  2 + 4 * (clippedOccurrenceCount T q i : ℝ) - clippedOccurrenceCount T (2*q) i

def contrastMean (T q : ℝ) :=
  (∑ i : Copies T, countContrast T q i) / unfoldedCutoff T

theorem contrastTarget_lower {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ contrastTarget q ∧ 2*q ≤ contrastTarget q := by
  have ha := sineGapMass_increment_bounds hq
  have hb := sineGapMass_increment_bounds (show 0 ≤ 2*q by positivity)
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at ha hb
  unfold contrastTarget
  constructor <;> linarith only [ha.1,hb.2,sineGapMass_lower hq]

theorem contrastMean_identity {T q : ℝ} (ht : 1 < T) (hq : 0 < q) :
    contrastMean T q = 2 * ((Ncount 0 T : ℝ) / unfoldedCutoff T) +
      4 * positiveGapMass T q - positiveGapMass T (2*q) := by
  rw [← clippedOccurrenceCount_sum ht hq,
    ← clippedOccurrenceCount_sum ht (show 0 < 2*q by positivity)]
  simp only [contrastMean, countContrast, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
  ring

/-- A one-sided test with an unbounded count. This uses the unconditional
two endpoint estimates already established for the signed prime trace. -/
theorem positiveGapPCC_iff_contrastMean :
    PositiveGapPCC ↔ Upper (fun T q => contrastMean T q - contrastTarget q) := by
  rw [positiveGapPCC_iff_sharpStep]
  apply upper_congr
  intro q hq
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have h := (((fixed_gap_error_sub_primeProbeTrace (show 0 < 2*q by positivity)).sub
    ((fixed_gap_error_sub_primeProbeTrace hq).const_mul 4)).sub
    ((hc.sub_const 1).const_mul 2))
  simp only [mul_zero, sub_zero, sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  rw [contrastMean_identity ht hq]
  unfold step sharpSignedTrace contrastTarget
  ring

/-- Project the first circular character onto the line of slope one and
subtract its constant value at angle zero. -/
def rotatedReadout (t y : ℝ) := (Real.sin (t*y) + Real.cos (t*y) - 1) / t

def rotatedMean (T q t : ℝ) :=
  (∑ i : Copies T, rotatedReadout t (countContrast T q i)) / unfoldedCutoff T

def periodAngle (m : ℕ) := 2 * Real.pi / (m : ℝ)

theorem rotatedReadout_period {m : ℕ} (hm : 0 < m) (y : ℝ) :
    rotatedReadout (periodAngle m) (y+m) = rotatedReadout (periodAngle m) y := by
  have hp : periodAngle m * (m : ℝ) = 2 * Real.pi :=
    div_mul_cancel₀ (2 * Real.pi) (by positivity : (m:ℝ) ≠ 0)
  rw [rotatedReadout, mul_add, hp, Real.sin_add_two_pi, Real.cos_add_two_pi, rotatedReadout]

private theorem contrast_size {T q : ℝ} (ht : 1 < T) (hq : 0 < q) (i : Copies T) :
    let b := (clippedOccurrenceCount T (2*q) i : ℝ)
    |countContrast T q i|^3 ≤ 216 * (1 + b^3) := by
  intro b
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have ha : (clippedOccurrenceCount T q i : ℝ) ≤ b := by
    change (clippedOccurrenceCount T q i : ℝ) ≤ (clippedOccurrenceCount T (2*q) i : ℝ)
    apply Nat.cast_le.mpr
    unfold clippedOccurrenceCount
    apply Ncount_mono le_rfl
    exact min_le_min le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by linarith : q ≤ 2*q) hl.le))
  have hc : 0 ≤ (clippedOccurrenceCount T q i : ℝ) := Nat.cast_nonneg _
  have hu : |countContrast T q i| ≤ 2 + 4*b := by
    change |2 + 4 * (clippedOccurrenceCount T q i : ℝ) - b| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total b 1 with h|h
  · have hs := pow_le_pow_left₀ (abs_nonneg _) (hu.trans (by linarith : 2 + 4*b ≤ 6)) 3
    linarith only [hs, pow_nonneg hb 3]
  · have hs := pow_le_pow_left₀ (abs_nonneg _) (hu.trans (by linarith : 2 + 4*b ≤ 6*b)) 3
    linarith only [hs]

private theorem sine_signed {t : ℝ} (ht : 0 < t) (y : ℝ) :
    |y - Real.sin (t*y) / t| ≤ (t^2 / 6)*|y|^3 := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (row_sub_sin_nonneg ht h)]
    exact row_sub_sin_le_cube ht h
  have hn := neg_nonneg.mpr h
  have h₁ := row_sub_sin_nonneg ht hn
  have h₂ := row_sub_sin_le_cube ht hn
  rw [mul_neg,Real.sin_neg,neg_div] at h₁ h₂
  rw [abs_of_nonpos h,abs_of_nonpos (by linarith only [h₁] : y - Real.sin (t*y)/t ≤ 0)]
  linarith only [h₂]

/-- A uniform strict loss for a distribution whose linear mean is at
least one. The tangent estimate is global, including negative readings. -/
private theorem rotated_bounds {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (y : ℝ) :
    y - t*(1+|y|^3) ≤ rotatedReadout t y ∧
    rotatedReadout t y ≤ (1-t/2)*y + t/8 + t^2*(1+|y|^3) := by
  have hsin := abs_le.mp (sine_signed ht y)
  have h0 : 0 ≤ |y|^3 := by positivity
  have h1 : 0 ≤ t^2 * |y|^3 := by positivity
  have hle : t^2 * |y|^3 ≤ t * |y|^3 :=
    mul_le_mul_of_nonneg_right (by nlinarith) h0
  have hy : y^2 ≤ 1 + |y|^3 := by
    rw [← sq_abs y]
    rcases le_total |y| 1 with h|h
    · nlinarith [abs_nonneg y]
    · nlinarith [mul_nonneg (sq_nonneg |y|) (sub_nonneg.mpr h)]
  have hr : rotatedReadout t y = Real.sin (t*y) / t - (1 - Real.cos (t*y)) / t := by
    unfold rotatedReadout
    ring
  rw [hr]
  constructor
  · have hc : (1 - Real.cos (t*y))/t ≤ t*y^2/2 := by
      apply (div_le_iff₀ ht).mpr
      have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t*y/2)) 2
      rw [sq_abs, sq_abs] at hs
      have he := Real.cos_two_mul_eq_one_sub (t*y/2)
      rw [show 2*(t*y/2) = t*y by ring] at he
      linarith only [hs,he]
    linarith only [hc, hle, hsin.2, mul_le_mul_of_nonneg_left hy ht.le, ht, h1,
      mul_nonneg ht.le h0]
  · have hc : t/2*(Real.sin (t*y)/t) - t/8 ≤ (1 - Real.cos (t*y))/t := by
      apply (le_div_iff₀ ht).mpr
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ ht.ne']
      nlinarith only [Real.sin_sq_add_cos_sq (t*y),
        sq_nonneg (Real.sin (t*y)-t/2), sq_nonneg (Real.cos (t*y)-1)]
    have hp := mul_le_mul_of_nonneg_left hsin.1 (show 0 ≤ 1-t/2 by linarith)
    linarith only [hc, hp, h1, sq_nonneg t, mul_nonneg ht.le h1]

theorem contrast_cubic (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      (∑ i : Copies T, (1 + |countContrast T q i|^3)) / unfoldedCutoff T ≤ C := by
  obtain ⟨B,hB,hb⟩ := clippedOccurrenceCount_moment (2*Q) 3 (by norm_num)
  refine ⟨217*2 + 216*B, by positivity, ?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [hb, eventually_gt_atTop (1:ℝ),
    hc.eventually_le_const (by norm_num : (1:ℝ)<2)] with T hu ht hn
  intro q hq hQ
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have hs : (∑ i : Copies T, (1 + |countContrast T q i|^3)) ≤
      ∑ i : Copies T, (217 + 216*(clippedOccurrenceCount T (2*q) i : ℝ)^3) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [contrast_size ht hq i]
  apply (div_le_div_of_nonneg_right hs hd.le).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_copies,
    nsmul_eq_mul, ← Finset.mul_sum,add_div, mul_comm _ (217:ℝ), mul_div_assoc, mul_div_assoc 216]
  linarith only [hn,hu (2*q) (by positivity) (by linarith)]

/-- Both signs of the approximation error, before any arithmetic comparison. -/
theorem rotatedMean_bounds (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        contrastMean T q - t*C ≤ rotatedMean T q t ∧
        rotatedMean T q t ≤ (1-t/2)*contrastMean T q + t/4 + t^2*C := by
  obtain ⟨C,hC,h⟩ := contrast_cubic Q
  refine ⟨C,hC,?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [h, eventually_gt_atTop (1:ℝ),
    hc.eventually_le_const (by norm_num : (1:ℝ)<2)] with T hu ht hn
  intro q hq hQ t hp h1
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have ha := hu q hq hQ
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun (i : Copies T) _ =>
    (rotated_bounds hp h1 (countContrast T q i)).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun (i : Copies T) _ =>
    (rotated_bounds hp h1 (countContrast T q i)).2
  unfold contrastMean rotatedMean
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right hlo hd.le)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,sub_div,mul_div_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left ha hp.le) _
  · apply (div_le_div_of_nonneg_right hhi hd.le).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      card_copies,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,add_div,add_div,
      mul_comm _ (t/8),mul_div_assoc,mul_div_assoc (t/8),mul_div_assoc (t^2)]
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg t),mul_le_mul_of_nonneg_left hn hp.le]

theorem periodAngle_pos {m : ℕ} (hm : 0 < m) : 0 < periodAngle m := by
  unfold periodAngle
  positivity

theorem periodAngle_tendsto : Tendsto periodAngle atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Uniform on bounded positive widths. Even a positive overshoot by t/16
is absorbed by the real part of the character. -/
theorem rotatedMean_strict (Q : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      contrastMean T q ≤ contrastTarget q + periodAngle m / 16 →
      rotatedMean T q (periodAngle m) < contrastTarget q - periodAngle m / 16 := by
  obtain ⟨C,hC,h⟩ := rotatedMean_bounds Q
  have hz : Tendsto (fun m => periodAngle m * C) atTop (𝓝 0) := by
    simpa using periodAngle_tendsto.mul_const C
  filter_upwards [eventually_gt_atTop (0:ℕ), periodAngle_tendsto.eventually_le_const zero_lt_one,
    hz.eventually_le_const (by norm_num : (0:ℝ) < 1/16)] with m hm h1 h2
  have hp := periodAngle_pos hm
  filter_upwards [h] with T hu
  intro q hq hQ hc
  have hh := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 - periodAngle m / 2)
  linarith only [(hu q hq hQ _ hp h1).2, hh, hp, sq_nonneg (periodAngle m),
    mul_le_mul_of_nonneg_left (contrastTarget_lower hq.le).1 hp.le,
    mul_le_mul_of_nonneg_left h2 hp.le]

/-- The range of the projected character settles the comparison outright
for all small periods and for all widths at least one thirtieth of the
period, simultaneously in both parameters. -/
theorem rotatedMean_outer :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, 0 < m → ∀ q : ℝ, 0 < q →
      (m ≤ 15 ∨ (m:ℝ) ≤ 30*q) → rotatedMean T q (periodAngle m) < contrastTarget q := by
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [hc.eventually_le_const (by norm_num : (1:ℝ) < 251/250),
    eventually_gt_atTop (1:ℝ)] with T hn ht
  intro m hm q hq hh
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hrow (x : ℝ) : Real.sin x + Real.cos x - 1 ≤ 5/12 := by
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x),
      sq_nonneg (Real.sin x + Real.cos x - 17/12)]
  have hsum : rotatedMean T q (periodAngle m) ≤
      (5/12 / periodAngle m) * ((Ncount 0 T : ℝ) / unfoldedCutoff T) := by
    rw [rotatedMean, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    apply (Finset.sum_le_sum (s := (Finset.univ : Finset (Copies T))) fun i _ =>
      div_le_div_of_nonneg_right (hrow (periodAngle m * countContrast T q i))
        (periodAngle_pos hm).le).trans_eq
    rw [Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul,mul_comm]
  have ha := contrastTarget_lower hq.le
  have hb : (m:ℝ)/15 ≤ contrastTarget q := by
    rcases hh with h|h
    · have : (m:ℝ) ≤ 15 := by exact_mod_cast h
      linarith only [this,ha.1]
    · linarith only [h,ha.2]
  apply lt_of_lt_of_le _ hb
  apply lt_of_le_of_lt (hsum.trans (mul_le_mul_of_nonneg_left hn
    (div_nonneg (by norm_num) (periodAngle_pos hm).le)))
  unfold periodAngle
  have hp := Real.pi_gt_d2
  field_simp
  linarith only [hp, mul_lt_mul_of_pos_right hp hm']

/-- The period is fixed before the height limit and can be chosen from an
arbitrarily sparse cofinal sequence, separately for each width. -/
def FixedPeriodUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∃ᶠ m : ℕ in atTop,
    ∀ᶠ T : ℝ in atTop, rotatedMean T q (periodAngle m) < contrastTarget q

theorem fixedPeriodUpper_iff_pcc : FixedPeriodUpper ↔ PositiveGapPCC := by
  rw [positiveGapPCC_iff_contrastMean]
  constructor
  · intro h q hq ε he
    have hp : 0 < (q:ℝ) := by exact_mod_cast hq
    obtain ⟨C,hC,hb⟩ := rotatedMean_bounds q
    have hz : Tendsto (fun m => periodAngle m * C) atTop (𝓝 0) := by
      simpa using periodAngle_tendsto.mul_const C
    obtain ⟨m,hm,hp',h1,h2⟩ := ((h q hq).and_eventually
      ((eventually_gt_atTop (0:ℕ)).and ((periodAngle_tendsto.eventually_le_const zero_lt_one).and
      (hz.eventually_le_const he)))).exists
    filter_upwards [hb,hm] with T hu ht
    linarith only [ht,h2,(hu q hp le_rfl _ (periodAngle_pos hp') h1).1]
  · intro h q hq
    have hp : 0 < (q:ℝ) := by exact_mod_cast hq
    apply Eventually.frequently
    filter_upwards [rotatedMean_strict q,eventually_gt_atTop (0:ℕ)] with m hm hm'
    have ht := periodAngle_pos hm'
    filter_upwards [hm,h q hq (periodAngle m/16) (by positivity)] with T hs hu
    exact (hs q hp le_rfl (by linarith only [hu])).trans (sub_lt_self _ (by positivity))

/-- The signed residual as stated for the original height-dependent first harmonic. -/
def ModularResidual : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => occurrenceFirstHarmonic T q - (q:ℝ))
    atTop (𝓝 (-(∫ u in (0:ℝ)..(q:ℝ), Real.sinc (Real.pi*u)^2)))

theorem modularResidual_iff_pcc : ModularResidual ↔ PositiveGapPCC := by
  rw [positiveGapPCC_iff_occurrenceFirstHarmonic]
  constructor
  · intro h q hq
    have hh := (h q hq).add_const (q:ℝ)
    rw [primeSineHoleMass_eq,neg_sub] at hh
    simpa only [sub_add_cancel] using hh
  · intro h q hq
    rw [primeSineHoleMass_eq,neg_sub]
    exact (h q hq).sub_const _

theorem modularResidual_iff_fixedPeriod : ModularResidual ↔ FixedPeriodUpper :=
  modularResidual_iff_pcc.trans fixedPeriodUpper_iff_pcc.symm

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.rotatedMean_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotatedMean_outer

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.rotatedMean_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotatedMean_strict

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_fixedPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_fixedPeriod

end RiemannResearch.Analysis.MontgomeryPositiveGap
