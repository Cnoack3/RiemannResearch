import RiemannResearch.Analysis.MicroscopicExceedancePrefix
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.ZeroDPPRankVacancy
import Mathlib.Tactic

/-!
# Exponential exceedances for the actual translated count

The rate is absolute. The height and prefactor can be chosen uniformly
on every bounded interval of unfolded widths. All integer thresholds
are simultaneous. This supplies the analytic hypothesis of
`expTranslatedSquareTail_of_exceedances` by the mollified disk argument.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.MicroscopicCountTail
open ActualZeroOrdinate ActualZeroWindowVariance ZeroDPPRankVacancy

theorem exceed_mono (T h : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    volume.real (exceed T h y) ≤ volume.real (exceed T h x) := by
  have hf : volume (exceed T h x) ≠ ⊤ :=
    ne_of_lt ((measure_mono (exceed_support T h hx)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  exact measureReal_mono (fun _ ht => lt_of_le_of_lt hxy ht) hf

/-- One absolute rate for all fixed widths, including shrinking windows. -/
theorem uniform_exponential_counts :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ b : ℝ, b ≤ B → ∀ J : ℕ,
        volume.real (exceed T (b / (Real.log T / (2 * Real.pi))) J) / T ≤
          A * Real.exp (-c * (J:ℝ)) := by
  obtain ⟨D,P,hd,hp,h⟩ := physical_exceedance
  have hd0 := zero_lt_one.trans_le hd
  refine ⟨1/D,by positivity,?_⟩
  intro B hB
  let m := 4 * Real.pi * B + 3
  refine ⟨P * Real.exp 1 + Real.exp m, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.pi * B)] with T he ht hl
  intro b hb J
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  let w := b / (Real.log T / (2 * Real.pi))
  have hw : w ≤ 1 := by
    rw [show w = b / (Real.log T / (2 * Real.pi)) from rfl, div_le_one (by positivity),
        le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have hi : 2 * w * Real.log T = 4 * Real.pi * b := by
    unfold w
    field_simp
    ring
  rw [show -(1/D)*(J:ℝ) = -((J:ℝ)/D) by ring, add_mul]
  by_cases hbig : m ≤ (J:ℝ)/D
  · apply le_add_of_le_of_nonneg _ (by positivity)
    let k := ⌊(J:ℝ)/D⌋₊
    have hk : (k:ℝ) ≤ J/D := Nat.floor_le (by positivity)
    have hk' : (J:ℝ)/D < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hkb : 4*Real.pi*B+2 ≤ k := by unfold m at hbig; linarith
    have hk2 : 2 ≤ k := by
      have h2 : (2:ℝ) ≤ k := by linarith [show 0 ≤ 4*Real.pi*B by positivity]
      exact_mod_cast h2
    have hkw : 2*w*Real.log T ≤ k := by
      rw [hi]
      linarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
    have hy : D * k ≤ (J:ℝ) := by linarith [(le_div_iff₀ hd0).mp hk]
    refine (div_le_div_of_nonneg_right (exceed_mono T w (by positivity) hy) ht0.le).trans
      ((he k hk2 w hw hkw).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le
  apply le_add_of_nonneg_of_le (by positivity)
  have hv := measureReal_mono (exceed_support T w (Nat.cast_nonneg (α:=ℝ) J))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left ht0.le] at hv
  refine ((div_le_one ht0).mpr hv).trans ?_
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith)

theorem expTranslatedCountTail_unconditional (b : ℝ) : ExpTranslatedCountTail b := by
  obtain ⟨c,hc,h⟩ := uniform_exponential_counts
  obtain ⟨A,hA,h'⟩ := h |b| (abs_nonneg _)
  exact ⟨A,c,hA.le,hc,h'.mono (fun _ he => he b (le_abs_self _))⟩

/-- Both conclusions for actual zeros, with no separate count hypothesis. -/
theorem translated_fourth_and_square (b : ℝ) :
    BoundedTranslatedFourthMoment b ∧ ExpTranslatedSquareTail b := by
  have h := expTranslatedCountTail_unconditional b
  exact ⟨boundedTranslatedFourthMoment_of_countTail h, expTranslatedSquareTail_of_exceedances h⟩

/-- info: 'RiemannResearch.Analysis.MicroscopicCountTail.uniform_exponential_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_exponential_counts
/-- info: 'RiemannResearch.Analysis.MicroscopicCountTail.translated_fourth_and_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translated_fourth_and_square

end RiemannResearch.Analysis.MicroscopicCountTail
