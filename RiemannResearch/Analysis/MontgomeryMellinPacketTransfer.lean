import RiemannResearch.Analysis.MontgomeryReconstructedGapTests
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.RH.ParetoResidueMovingSineLimit

/-! # Reconstructed pair tests against finite Pareto Mellin packets

The model uses the two-by-two determinant of the complete nonzero residue
partition. The arithmetic reconstruction includes every pair of distinct
occurrence labels, even at the same ordinate. The signed difference below
is measured before taking either limit. The final one-sided condition is an
open arithmetic input. For the horizontal-multiplicity implication see GLSS,
arXiv:2503.15449, Section 7.
-/
noncomputable section
open MeasureTheory Filter Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.RH.Pareto.ResidueMellin
open ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Signed reconstruction minus the finite moving Mellin pair integral. -/
def reconstructedMellinPairDifference (T L b : ℝ) (M : ℕ) (c : ℝ) (w : ℝ → ℝ) : ℝ :=
  ((∫ h : ℝ, reconstructedGapSpectrum T (2 * Real.pi * h * L) b * w h) -
    cosineGapProbe w 0) - ∫ x : ℝ, cosineGapProbe w x * squarePeriodPair M c x

theorem factorial_sub_mellin_reconstruction_bound (T L b : ℝ) (M : ℕ) (c : ℝ)
    (hb : 0 ≤ b) (hN : 0 < Ncount 0 T) {w : ℝ → ℝ} (hw : Integrable w) :
    |(factorialCosineGapTest T L w - ∫ x : ℝ, cosineGapProbe w x * squarePeriodPair M c x) -
      reconstructedMellinPairDifference T L b M c w| ≤
        3 * Real.exp (-b) * ∫ h : ℝ, |w h| := by
  simpa only [reconstructedMellinPairDifference, sub_sub_sub_cancel_right] using
    reconstructed_factorial_cosine_gap_test T L b hb hN hw

/-- A positive packet of value one at zero majorizes all ordered exact ties. -/
theorem tie_ratio_le_factorial_packet (T L : ℝ) (hN : 0 < Ncount 0 T)
    (w : ℝ → ℝ) (hpos : ∀ x, 0 ≤ cosineGapProbe w x) (hzero : cosineGapProbe w 0 = 1) :
    (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) ≤
      factorialCosineGapTest T L w := by
  have h := collision_le_kernelEnergy (copyOrdinate T) (fun x => cosineGapProbe w (L*x))
    (fun x => hpos _) (by simpa using hzero)
  rw [occurrenceCollision_eq_card_add_excess, card_copies, Nat.cast_add] at h
  have hn : (0 : ℝ) < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  rw [factorialCosineGapTest_eq T L w hN, hzero, le_sub_iff_add_le,
    ← div_self hn.ne', ← add_div, div_le_div_iff_of_pos_right hn, add_comm]
  exact h

/-- Tiny sine-model mass and a one-sided comparison for the fully reconstructed
spectrum suffice. For each tolerance one fixed packet may be used at all large heights. -/
theorem hmh_of_reconstructedMellinPackets (m : ℝ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    (hpacket : ∀ ε : ℝ, 0 < ε → ∃ (w : ℝ → ℝ) (R : ℝ), Integrable w ∧
      Integrable (cosineGapProbe w) ∧ 0 ≤ R ∧ (∀ x, R < |x| → cosineGapProbe w x = 0) ∧
      (∀ x, 0 ≤ cosineGapProbe w x) ∧ cosineGapProbe w 0 = 1 ∧
      (∫ x : ℝ, cosineGapProbe w x * (1 - Real.sinc (Real.pi*x)^2)) ≤ ε ∧
      ∀ᶠ T : ℝ in atTop, reconstructedMellinPairDifference T
        (Real.log T/(2*Real.pi)) (Real.log T) (m T) (c (m T)) w ≤ ε) :
    (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ)) := by
  apply horizontalMultiplicity_iff_excess_ratio.mpr
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun T =>
      ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨w, R, hw, hg, hR, hz, hp, h0, hs, hd⟩ := hpacket (b/4) (by positivity)
    have hmodel := (squarePeriod_pair_test_tendsto c hc hg hR hz).comp hm
    have he : Tendsto (fun T : ℝ => T⁻¹ * (3 * ∫ h : ℝ, |w h|)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_inv_atTop_zero.mul_const (3 * ∫ h : ℝ, |w h|))
    filter_upwards [hd, hmodel.eventually (gt_mem_nhds (show
      (∫ x : ℝ, cosineGapProbe w x * (1 - Real.sinc (Real.pi*x)^2)) < b/2 by linarith)),
      he.eventually (gt_mem_nhds (show (0:ℝ) < b/4 by positivity)),
      eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hdT hmt het hn hT
    let L := Real.log T / (2 * Real.pi)
    have hf := (abs_le.mp (factorial_sub_mellin_reconstruction_bound T L (Real.log T)
      (m T) (c (m T)) (Real.log_pos hT).le hn hw)).2
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hT)] at hf
    change (∫ x : ℝ, cosineGapProbe w x * squarePeriodPair (m T) (c (m T)) x) < b/2 at hmt
    change reconstructedMellinPairDifference T L _ _ _ w ≤ b/4 at hdT
    have ht := tie_ratio_le_factorial_packet T L hn w hp h0
    linarith only [ht, hf, hdT, hmt, het]

open MarkedFourierTail TentFourierIntegral TentFourierInversion

/-- Frequency packet with cosine transform equal to the height-one tent. -/
def tentPacketWeight (q h : ℝ) : ℝ := tentTransform q h / q

theorem tentPacketWeight_integrable (q : ℝ) : Integrable (tentPacketWeight q) := by
  have hw : Integrable (tentTransform q) := by
    simpa using (tentTransform_integrable_complex q).re
  exact hw.div_const q

theorem cosineGapProbe_tentPacketWeight {q : ℝ} (hq : 0 < q) (x : ℝ) :
    cosineGapProbe (tentPacketWeight q) x = tent q x / q := by
  let F := fun h : ℝ => Complex.exp (((2 * Real.pi * h * x : ℝ) : ℂ) * Complex.I) *
    (tentTransform q h : ℂ)
  have hi : Integrable F := by
    apply (tentTransform_integrable_complex q).norm.mono' (by
      exact ((by fun_prop : Continuous (fun h : ℝ =>
        Complex.exp (((2 * Real.pi * h * x : ℝ) : ℂ) * Complex.I))).measurable.mul
          (Complex.measurable_ofReal.comp (tentTransform_measurable q))).aestronglyMeasurable)
    filter_upwards with h
    simp [F, Complex.norm_exp]
  have hI : (∫ h, F h) = (tent q x : ℂ) := integral_tentTransform_phase q hq.le x
  have hr := integral_re hi
  rw [hI] at hr
  change (∫ h, (F h).re) = tent q x at hr
  simp only [F, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re] at hr
  simp only [cosineGapProbe, tentPacketWeight, ← mul_div_assoc,
    integral_div, hr]

/-- The mass budget for the sine comparator already follows from intensity at
most one. A cubic repulsion estimate is unnecessary for the collision limit. -/
theorem sine_mass_tentPacketWeight_le {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, cosineGapProbe (tentPacketWeight q) x * (1 - Real.sinc (Real.pi*x)^2)) ≤ q := by
  have hi := integral_tentIntegrand_eq_split q hq.le 0
  rw [splitTentIntegral_zero] at hi
  simp only [tentIntegrand, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal] at hi
  have harea : (∫ x : ℝ, tent q x) = q^2 := Complex.ofReal_injective hi
  simp_rw [cosineGapProbe_tentPacketWeight hq]
  calc
    _ ≤ ∫ x : ℝ, tent q x / q := by
      apply integral_mono_of_nonneg _ ((tent_integrable q).div_const q)
      · filter_upwards with x
        change (tent q x / q) * (1 - Real.sinc (Real.pi*x)^2) ≤ tent q x / q
        have hle : 1 - Real.sinc (Real.pi*x)^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
        exact mul_le_of_le_one_right (div_nonneg (le_max_right _ _) hq.le) hle
      · filter_upwards with x
        change 0 ≤ (tent q x / q) * (1 - Real.sinc (Real.pi*x)^2)
        have hs := abs_le.mp (Real.abs_sinc_le_one (Real.pi*x))
        have hm : 0 ≤ 1 - Real.sinc (Real.pi*x)^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1] :
            0 ≤ 1 + Real.sinc (Real.pi*x))]
        exact mul_nonneg (div_nonneg (le_max_right _ _) hq.le) hm
    _ = q := by rw [integral_div, harea]; field_simp

/-- The closed interval includes the atom at zero. Its empirical mass is
bounded by twice the normalized tent test at twice its radius. -/
theorem inclusive_short_gap_le_tentPacket (T L : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, (if |x| ≤ q/2 then (1:ℝ) else 0) ∂factorialGapMeasure T L) ≤
      2 * factorialCosineGapTest T L (tentPacketWeight q) := by
  let μ := factorialGapMeasure T L
  let g := cosineGapProbe (tentPacketWeight q)
  have htest : (∫ x, g x ∂μ) = factorialCosineGapTest T L (tentPacketWeight q) :=
    (integral_factorialGapMeasure T L g).2
  rw [← htest, ← integral_const_mul]
  apply integral_mono (integral_factorialGapMeasure T L _).1 (integral_factorialGapMeasure T L _).1
  intro x
  change (if |x| ≤ q/2 then (1:ℝ) else 0) ≤ 2 * cosineGapProbe (tentPacketWeight q) x
  rw [cosineGapProbe_tentPacketWeight hq, ← mul_div_assoc, le_div_iff₀ hq]
  split_ifs with hx
  · change 1 * q ≤ 2 * max (q - |x|) 0
    linarith [le_max_left (q - |x|) 0]
  · change 0 * q ≤ 2 * max (q - |x|) 0
    linarith [le_max_right (q - |x|) 0]

/-- An explicit finite, tie-inclusive upper bound; the Fourier reconstruction
error is uniform in the width because the frequency packet has mass one. -/
theorem inclusive_short_gap_le_reconstructedMellin (T L b : ℝ) (M : ℕ) (c : ℝ)
    (hb : 0 ≤ b) (hN : 0 < Ncount 0 T) {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, (if |x| ≤ q/2 then (1:ℝ) else 0) ∂factorialGapMeasure T L) ≤
      2 * ((∫ x : ℝ, cosineGapProbe (tentPacketWeight q) x * squarePeriodPair M c x) +
        reconstructedMellinPairDifference T L b M c (tentPacketWeight q) + 3 * Real.exp (-b)) := by
  have hm : (∫ h : ℝ, |tentPacketWeight q h|) = 1 := by
    have hz := cosineGapProbe_tentPacketWeight hq 0
    simp only [cosineGapProbe, mul_zero, Real.cos_zero, one_mul, tent, abs_zero, sub_zero,
      max_eq_left hq.le, div_self hq.ne'] at hz
    have hp (h : ℝ) : 0 ≤ tentPacketWeight q h := div_nonneg (tentTransform_nonneg q h) hq.le
    exact (integral_congr_ae (Eventually.of_forall fun h => abs_of_nonneg (hp h))).trans hz
  have he := (abs_le.mp (factorial_sub_mellin_reconstruction_bound T L b M c hb hN
    (tentPacketWeight_integrable q))).2
  rw [hm, mul_one] at he
  exact (inclusive_short_gap_le_tentPacket T L hq).trans
    (mul_le_mul_of_nonneg_left (by linarith only [he]) (by norm_num))

/-- A one-sided arithmetic comparison on arbitrarily narrow fixed packets. -/
def ReconstructedMellinTentUpper (m : ℝ → ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧ q ≤ ε ∧
    ∀ᶠ T : ℝ in atTop, reconstructedMellinPairDifference T (Real.log T/(2*Real.pi))
      (Real.log T) (m T) (c (m T)) (tentPacketWeight q) ≤ ε

/-- Only the one-sided, actual reconstructed discrepancy remains. No
sharp rate relative to the sine pair mass is assumed. -/
theorem hmh_of_reconstructedMellinTents (m : ℝ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    (h : ReconstructedMellinTentUpper m c) :
    (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ)) := by
  apply hmh_of_reconstructedMellinPackets m hm c hc
  intro ε hε
  obtain ⟨q, hq, hqe, hcmp⟩ := h ε hε
  refine ⟨tentPacketWeight q, q, tentPacketWeight_integrable q, ?_, hq.le, ?_, ?_, ?_,
    (sine_mass_tentPacketWeight_le hq).trans hqe, hcmp⟩
  · simpa only [funext (cosineGapProbe_tentPacketWeight hq)] using (tent_integrable q).div_const q
  · intro x hx
    simp [cosineGapProbe_tentPacketWeight hq, tent_eq_zero_of_le_abs hx.le]
  · intro x
    rw [cosineGapProbe_tentPacketWeight hq]
    exact div_nonneg (le_max_right _ _) hq.le
  · simp [cosineGapProbe_tentPacketWeight hq, tent, hq.le, hq.ne']

/-- The same one-sided comparison controls every shrinking closed interval,
including the zero-gap atom. Widths may decay at any rate. -/
theorem shrinking_short_gaps_of_reconstructedMellinTents
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    (h : ReconstructedMellinTentUpper m c) {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ, (if |x| ≤ δ T then (1:ℝ) else 0)
      ∂factorialGapMeasure T (Real.log T/(2*Real.pi))) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun T =>
      ha.trans_le (integral_nonneg (fun x => by split <;> norm_num))
  · intro b hb
    obtain ⟨q, hq, hqe, hd⟩ := h (b/8) (by positivity)
    have hg : Integrable (cosineGapProbe (tentPacketWeight q)) := by
      simpa only [funext (cosineGapProbe_tentPacketWeight hq)] using (tent_integrable q).div_const q
    have hz (x : ℝ) (hx : q < |x|) : cosineGapProbe (tentPacketWeight q) x = 0 := by
      simp [cosineGapProbe_tentPacketWeight hq, tent_eq_zero_of_le_abs hx.le]
    have hmodel := (squarePeriod_pair_test_tendsto c hc hg hq.le hz).comp hm
    have hsmall : (∫ x : ℝ, cosineGapProbe (tentPacketWeight q) x *
        (1 - Real.sinc (Real.pi*x)^2)) < b/4 :=
      (sine_mass_tentPacketWeight_le hq).trans_lt (by linarith)
    have he : Tendsto (fun T : ℝ => 3 * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul (3:ℝ))
    filter_upwards [hd, hδ.eventually (gt_mem_nhds (half_pos hq)),
      hmodel.eventually (gt_mem_nhds hsmall), he.eventually (gt_mem_nhds
        (show (0:ℝ) < b/8 by positivity)), eventually_count_pos,
      eventually_gt_atTop (1:ℝ)] with T hdT hwidth hmt het hn hT
    let L := Real.log T/(2*Real.pi)
    have hu := inclusive_short_gap_le_reconstructedMellin T L (Real.log T) (m T)
      (c (m T)) (Real.log_pos hT).le hn hq
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hT)] at hu
    have hmono : (∫ x : ℝ, (if |x| ≤ δ T then (1:ℝ) else 0) ∂factorialGapMeasure T L) ≤
        ∫ x : ℝ, (if |x| ≤ q/2 then (1:ℝ) else 0) ∂factorialGapMeasure T L := by
      apply integral_mono (integral_factorialGapMeasure T L _).1
        (integral_factorialGapMeasure T L _).1
      intro x
      by_cases hx : |x| ≤ δ T
      · simp [hx, hx.trans hwidth.le]
      · simp only [if_neg hx]; split <;> norm_num
    change (∫ x : ℝ, cosineGapProbe (tentPacketWeight q) x *
      squarePeriodPair (m T) (c (m T)) x) < b/4 at hmt
    change reconstructedMellinPairDifference T L _ _ _ _ ≤ b/8 at hdT
    exact hmono.trans_lt (hu.trans_lt (by linarith only [hmt, hdT, het]))

#print axioms hmh_of_reconstructedMellinTents
#print axioms shrinking_short_gaps_of_reconstructedMellinTents

end RiemannResearch.Analysis.ActualZeroOrdinate
