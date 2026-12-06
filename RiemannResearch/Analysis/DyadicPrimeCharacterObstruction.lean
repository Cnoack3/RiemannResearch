/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPrimeCharacterLandau

/-! # Arithmetic obstructions to pointwise matching of dyadic prime characters

The exact dyadic prime count gives the raw amplitude. The centered Landau
formula gives a different amplitude with a horizontal cosh mark. This file
retains their signed difference. At a nonresonant rational word the raw
pointwise matching hypothesis forces an off-line zero in every sufficiently
large block when the marked remainder is negligible at the square-root count
scale. The two numerical estimates used for the full range are stated in
DyadicPairUnitBand and DyadicPrimeCharacterLandau.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open DyadicZeroWasserstein ActualZeroOrdinate

theorem rawPower_eq_scaled_square {T : ℝ} (ht : 1 < T) (v : ℝ) :
    rawPower T (v / Real.log T) = ((scaledNorm T (contourAmplitude T v) ^ 2 : ℝ) : ℂ) := by
  rw [rawPower_eq_norm_sq, div_mul_cancel₀ _ (Real.log_pos ht).ne']
  unfold scaledNorm
  rw [div_pow, Real.sq_sqrt (show 0 ≤ mass T by unfold mass; positivity), Complex.ofReal_div]
  rfl

private theorem raw_limit_iff_norm {v : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T => rawPower T (v T / Real.log T)) atTop (𝓝 (c : ℂ)) ↔
      Tendsto (fun T => scaledNorm T (contourAmplitude T (v T))) atTop (𝓝 (Real.sqrt c)) := by
  let N := fun T => scaledNorm T (contourAmplitude T (v T))
  have he : (fun T => rawPower T (v T / Real.log T)) =ᶠ[atTop]
      (fun T => ((N T ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact rawPower_eq_scaled_square hT _
  constructor
  · intro h
    have hr : Tendsto (fun T => N T ^ 2) atTop (𝓝 c) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        (Complex.continuous_re.tendsto (c : ℂ)).comp (h.congr' he)
    apply ((Real.continuous_sqrt.tendsto c).comp hr).congr'
    exact Eventually.of_forall fun T => Real.sqrt_sq (scaledNorm_nonneg T _)
  · intro h
    have hh : Tendsto (fun T => N T ^ 2) atTop (𝓝 c) := by
      simpa only [Real.sq_sqrt hc] using h.pow 2
    exact ((Complex.continuous_ofReal.tendsto c).comp hh).congr' he.symm

/-- At a nonresonant word the entire limiting raw amplitude would have to come
from the horizontal correction. The phases inside the correction retain their signs. -/
theorem point_match_iff_correction {v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hC : Tendsto (fun T => complexPower T (v T / Real.log T)) atTop (𝓝 (c : ℂ)))
    (hM : Tendsto (fun T => scaledNorm T (markedAmplitude T (v T))) atTop (𝓝 0)) :
    Tendsto (fun T => rawPower T (v T / Real.log T) - complexPower T (v T / Real.log T))
      atTop (𝓝 0) ↔
    Tendsto (fun T => scaledNorm T (horizontalCorrection T (v T))) atTop (𝓝 (Real.sqrt c)) := by
  let N := fun T => scaledNorm T (contourAmplitude T (v T))
  let E := fun T => scaledNorm T (horizontalCorrection T (v T))
  have hd : Tendsto (fun T => N T - E T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hM
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    dsimp only [N, E, scaledNorm]
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simpa only [norm_neg, sub_neg_eq_add, ← markedAmplitude_eq_contour_add_correction hT] using
      abs_norm_sub_norm_le (contourAmplitude T (v T)) (-horizontalCorrection T (v T))
  constructor
  · intro h
    have hraw : Tendsto (fun T => rawPower T (v T / Real.log T)) atTop (𝓝 (c : ℂ)) := by
      simpa only [sub_add_cancel, zero_add] using h.add hC
    have hN := (raw_limit_iff_norm hc.le).mp hraw
    have hh := hN.sub hd
    simpa only [N, sub_sub_cancel, sub_zero] using hh
  · intro h
    have hN : Tendsto N atTop (𝓝 (Real.sqrt c)) := by
      simpa only [E, sub_add_cancel, zero_add] using hd.add h
    have hraw := (raw_limit_iff_norm hc.le).mpr hN
    simpa only [sub_self] using hraw.sub hC

theorem point_match_forces_eventually_off_line {v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hC : Tendsto (fun T => complexPower T (v T / Real.log T)) atTop (𝓝 (c : ℂ)))
    (hM : Tendsto (fun T => scaledNorm T (markedAmplitude T (v T))) atTop (𝓝 0))
    (h : Tendsto (fun T => rawPower T (v T / Real.log T) - complexPower T (v T / Real.log T))
      atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, ∃ ρ ∈ zerosIn T (2 * T), ρ.re ≠ 1 / 2 := by
  have he := ((point_match_iff_correction hc hC hM).mp h).eventually
    (Ioi_mem_nhds (Real.sqrt_pos.mpr hc))
  filter_upwards [he] with T ht
  by_contra! hline
  rw [horizontalCorrection_of_blockOnLine hline, scaledNorm, norm_zero, zero_div] at ht
  exact lt_irrefl _ ht

private theorem int_abs_parts (k : ℤ) :
    (k.toNat : ℝ) + ((-k).toNat : ℝ) = |(k : ℝ)| := by
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    exact_mod_cast (show (k.toNat : ℤ) + ((-k).toNat : ℤ) = k by omega)
  · rw [abs_of_neg (by exact_mod_cast h)]
    exact_mod_cast (show (k.toNat : ℤ) + ((-k).toNat : ℤ) = -k by omega)

theorem word_log_budget {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (m n : ℤ) :
    Real.log ((wordNumerator p q m n : ℝ) * (wordDenominator p q m n : ℝ)) =
      |(m : ℝ)| * Real.log p + |(n : ℝ)| * Real.log q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold wordDenominator wordNumerator
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [← int_abs_parts m, ← int_abs_parts n]
  ring

private theorem mixed_word_main_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hlt : wordDenominator p q m n < wordNumerator p q m n) :
    rationalLandauMain (wordNumerator p q m n) (wordDenominator p q m n) = 0 := by
  by_cases hmp : 0 < m
  · have hmz : (-m).toNat = 0 := by omega
    have hmr : 0 < m.toNat := by omega
    by_cases hnp : 0 < n
    · have hnz : (-n).toNat = 0 := by omega
      have hnr : 0 < n.toNat := by omega
      simpa only [wordDenominator, wordNumerator, hmz, hnz, pow_zero, one_mul] using
        mixed_integer_main_zero hp hq hpq hmr hnr
    · have hnz : n.toNat = 0 := by omega
      have hnr : 0 < (-n).toNat := by omega
      simp only [wordDenominator, wordNumerator, hmz, hnz, pow_zero, one_mul, mul_one] at hlt ⊢
      exact mixed_quotient_main_zero hp hq hpq hnr hlt
  · have hmz : m.toNat = 0 := by omega
    have hmr : 0 < (-m).toNat := by omega
    by_cases hnp : 0 < n
    · have hnz : (-n).toNat = 0 := by omega
      simp only [wordDenominator, wordNumerator, hmz, hnz, pow_zero, one_mul, mul_one] at hlt ⊢
      exact mixed_quotient_main_zero hq hp (Ne.symm hpq) hmr hlt
    · have hnz : n.toNat = 0 := by omega
      have hD : 0 < wordDenominator p q m n :=
        mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
      simp only [wordNumerator, hmz, hnz, pow_zero, one_mul] at hlt
      change p ^ (-m).toNat * q ^ (-n).toNat < 1 at hlt
      change 0 < p ^ (-m).toNat * q ^ (-n).toNat at hD
      omega

/-- For a fixed nonzero mixed character with positive oriented frequency, the
Landau error is negligible throughout the specified arithmetic range. -/
theorem mixed_character_marked_vanishes {p q : ℝ → ℕ} {a b e : ℝ} (hL : RationalLandauBound e)
    (hpq : ∀ᶠ T : ℝ in atTop, (p T).Prime ∧ (q T).Prime ∧ p T ≠ q T)
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (hc : 0 < (m : ℝ) * a + (n : ℝ) * b)
    (hc1 : (m : ℝ) * a + (n : ℝ) * b < 1)
    (hs : e * (|(m : ℝ)| * a + |(n : ℝ)| * b) < 1 / 2) :
    Tendsto (fun T => scaledNorm T (markedAmplitude T (characterLog (p T) (q T) m n)))
      atTop (𝓝 0) := by
  let A := fun T => wordNumerator (p T) (q T) m n
  let B := fun T => wordDenominator (p T) (q T) m n
  let c := (m : ℝ) * a + (n : ℝ) * b
  have hu := joint_ratio_frequency_tendsto hp hq m n
  have hsize : ∀ᶠ T : ℝ in atTop, 1 ≤ B T ∧ 2 * B T ≤ A T ∧ (A T : ℝ) / B T ≤ T := by
    filter_upwards [hpq, hu.eventually (Ici_mem_nhds (show c / 2 < c by dsimp [c]; linarith)),
      hu.eventually_le_const hc1, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2 / c)] with T hpr hlo hhi ht hlog
    have ha : 0 < A T := mul_pos (pow_pos hpr.1.pos _) (pow_pos hpr.2.1.pos _)
    have hb : 0 < B T := mul_pos (pow_pos hpr.1.pos _) (pow_pos hpr.2.1.pos _)
    have ha' : (0 : ℝ) < A T := by exact_mod_cast ha
    have hb' : (0 : ℝ) < B T := by exact_mod_cast hb
    have hx := div_pos ha' hb'
    have hv : characterLog (p T) (q T) m n = Real.log ((A T : ℝ) / B T) :=
      characterLog_eq_log_ratio hpr.1.pos hpr.2.1.pos _ _
    change c / 2 ≤ characterLog (p T) (q T) m n / Real.log T at hlo
    change characterLog (p T) (q T) m n / Real.log T ≤ 1 at hhi
    rw [hv, le_div_iff₀ (Real.log_pos ht)] at hlo
    rw [hv, div_le_iff₀ (Real.log_pos ht), one_mul] at hhi
    have hlo' : Real.log 2 ≤ Real.log ((A T : ℝ) / B T) := by
      have hcc : 0 < c := hc
      linarith [(div_le_iff₀ hcc).mp hlog]
    have hx' := (Real.log_le_log_iff (by norm_num : 0 < (2 : ℝ)) hx).mp hlo'
    refine ⟨hb, ?_, (Real.log_le_log_iff hx (zero_lt_one.trans ht)).mp hhi⟩
    exact_mod_cast (le_div_iff₀ hb').mp hx'
  have hg : Tendsto (fun T : ℝ => Real.log ((A T : ℝ) * B T) / Real.log T) atTop
      (𝓝 (|(m : ℝ)| * a + |(n : ℝ)| * b)) := by
    apply ((hp.const_mul |(m : ℝ)|).add (hq.const_mul |(n : ℝ)|)).congr'
    filter_upwards [hpq] with T hpr
    rw [show Real.log ((A T : ℝ) * B T) = _ from word_log_budget hpr.1.pos hpr.2.1.pos m n,
      add_div, mul_div_assoc, mul_div_assoc]
  apply (blockResidual_scaled_tendsto hL hs A B hsize hg).congr'
  filter_upwards [hpq, hsize] with T hpr hz
  have hlt : B T < A T := by omega
  have hm0 : rationalLandauMain (A T) (B T) = 0 :=
    mixed_word_main_zero hpr.1 hpr.2.1 hpr.2.2 hm hn hlt
  simp only [blockResidual, hm0, mul_zero, Complex.ofReal_zero, add_zero,
    characterLog_eq_log_ratio hpr.1.pos hpr.2.1.pos]
  rfl

def characterDifference (T : ℝ) (p q : ℕ) (m n : ℤ) : ℂ :=
  rawPower T (characterFrequency T p q m n) - complexPower T (characterFrequency T p q m n)

theorem characterDifference_neg {T : ℝ} (hT : 1 ≤ T) (p q : ℕ) (m n : ℤ) :
    characterDifference T p q (-m) (-n) = characterDifference T p q m n := by
  have he : characterFrequency T p q (-m) (-n) = -characterFrequency T p q m n := by
    unfold characterFrequency characterLog
    push_cast
    ring
  rw [characterDifference, he, rawPower_even hT, complexPower_even, characterDifference]

private theorem mixed_character_obstruction_pos {p q : ℝ → ℕ} {a b e : ℝ}
    (hL : RationalLandauBound e) (hC : DyadicComplexUnitEstimate)
    (hpq : ∀ᶠ T : ℝ in atTop, (p T).Prime ∧ (q T).Prime ∧ p T ≠ q T)
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b))
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : 0 < (m : ℝ) * a + (n : ℝ) * b) (hc1 : (m : ℝ) * a + (n : ℝ) * b < 1)
    (hs : e * (|(m : ℝ)| * a + |(n : ℝ)| * b) < 1 / 2) :
    (Tendsto (fun T => characterDifference T (p T) (q T) m n) atTop (𝓝 0) →
      ∀ᶠ T : ℝ in atTop, ∃ ρ ∈ zerosIn T (2 * T), ρ.re ≠ 1 / 2) ∧
    (RiemannHypothesis → Tendsto (fun T => characterDifference T (p T) (q T) m n) atTop
      (𝓝 (-((m : ℝ) * a + (n : ℝ) * b : ℝ) : ℂ))) := by
  let v := fun T => characterLog (p T) (q T) m n
  let c := (m : ℝ) * a + (n : ℝ) * b
  have hM := mixed_character_marked_vanishes hL hpq hp hq m n hm hn hc hc1 hs
  have hZ : Tendsto (fun T => complexPower T (v T / Real.log T)) atTop (𝓝 (c : ℂ)) :=
    complexPower_tendsto_at_positive hC hc hc1 (joint_ratio_frequency_tendsto hp hq m n)
  refine ⟨point_match_forces_eventually_off_line hc hZ hM, ?_⟩
  intro hRH
  have hA : Tendsto (fun T => scaledNorm T (contourAmplitude T (v T))) atTop (𝓝 0) := by
    apply hM.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
    rw [markedAmplitude_eq_contour_add_correction ht,
      horizontalCorrection_of_blockOnLine (blockOnLine_of_RH hRH T), add_zero]
  have hB : Tendsto (fun T => rawPower T (v T / Real.log T)) atTop (𝓝 (0 : ℂ)) := by
    apply (raw_limit_iff_norm (c := 0) le_rfl).mpr
    simpa using hA
  simpa only [c, v, characterDifference, characterFrequency, zero_sub, Complex.ofReal_neg]
    using hB.sub hZ

/-- Covers all signs and orders. The published exponent is 1/2. The fully checked
rectangle gives exponent 5/2. The disproof does not assert that RH holds. -/
theorem mixed_character_obstruction {p q : ℝ → ℕ} {a b e : ℝ}
    (hL : RationalLandauBound e) (hC : DyadicComplexUnitEstimate)
    (hpq : ∀ᶠ T : ℝ in atTop, (p T).Prime ∧ (q T).Prime ∧ p T ≠ q T)
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b))
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : 0 < |(m : ℝ) * a + (n : ℝ) * b|) (hc1 : |(m : ℝ) * a + (n : ℝ) * b| < 1)
    (hs : e * (|(m : ℝ)| * a + |(n : ℝ)| * b) < 1 / 2) :
    (Tendsto (fun T => characterDifference T (p T) (q T) m n) atTop (𝓝 0) →
      ∀ᶠ T : ℝ in atTop, ∃ ρ ∈ zerosIn T (2 * T), ρ.re ≠ 1 / 2) ∧
    (RiemannHypothesis → Tendsto (fun T => characterDifference T (p T) (q T) m n) atTop
      (𝓝 (-((|(m : ℝ) * a + (n : ℝ) * b| : ℝ) : ℂ)))) := by
  by_cases hpos : 0 ≤ (m : ℝ) * a + (n : ℝ) * b
  · rw [abs_of_nonneg hpos] at hc hc1 ⊢
    simpa only [Complex.ofReal_neg] using mixed_character_obstruction_pos
      hL hC hpq hp hq m n hm hn hc hc1 hs
  · have hneg := lt_of_not_ge hpos
    have hc' : 0 < ((-m : ℤ) : ℝ) * a + ((-n : ℤ) : ℝ) * b := by push_cast; linarith
    have hc1' : ((-m : ℤ) : ℝ) * a + ((-n : ℤ) : ℝ) * b < 1 := by
      rw [abs_of_neg hneg] at hc1
      push_cast
      linarith
    have hs' : e * (|((-m : ℤ) : ℝ)| * a + |((-n : ℤ) : ℝ)| * b) < 1 / 2 := by simpa using hs
    obtain ⟨h1, h2⟩ := mixed_character_obstruction_pos hL hC hpq hp hq (-m) (-n)
      (neg_ne_zero.mpr hm) (neg_ne_zero.mpr hn) hc' hc1' hs'
    have he : (fun T => characterDifference T (p T) (q T) (-m) (-n)) =ᶠ[atTop]
        (fun T => characterDifference T (p T) (q T) m n) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
      exact characterDifference_neg ht _ _ _ _
    refine ⟨fun h => h1 (h.congr' he.symm), fun hRH => ?_⟩
    convert (h2 hRH).congr' he using 2
    rw [abs_of_neg hneg]
    push_cast
    ring

/-- Requiring pointwise matching for every retained band character fails without any hypothesis.
The zero-order character is retained for every prime schedule and at every height. -/
theorem not_all_band_characters_match (p q : ℝ → ℕ) :
    ¬ ∀ m n : ℤ, (∀ᶠ T : ℝ in atTop, characterFrequency T (p T) (q T) m n ∈ Icc (-1 : ℝ) 1) →
      Tendsto (fun T => characterDifference T (p T) (q T) m n) atTop (𝓝 0) := by
  intro h
  have hb : ∀ᶠ T : ℝ in atTop, characterFrequency T (p T) (q T) 0 0 ∈ Icc (-1 : ℝ) 1 :=
    Eventually.of_forall fun T => by simp [characterFrequency, characterLog]
  have hh := h 0 0 hb
  have hs : Tendsto (fun T : ℝ => rawPower T 0 - complexPower T 0) atTop (𝓝 (0 : ℂ)) := by
    simpa [characterDifference, characterFrequency, characterLog] using hh
  have hr : Tendsto (fun T : ℝ => (rawPower T 0 - complexPower T 0).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp hs
  obtain ⟨T, hT, hT'⟩ := ((hr.eventually_le_const (by norm_num : (0 : ℝ) < 1)).and
    (zero_mode_difference_tendsto_atTop.eventually_ge_atTop 2)).exists
  linarith

#print axioms not_all_band_characters_match
#print axioms point_match_iff_correction
#print axioms mixed_character_marked_vanishes
#print axioms mixed_character_obstruction
end RiemannResearch.Analysis.DyadicSignedPairRemainder
