import RiemannResearch.Analysis.SharpGapBlockRounding
import RiemannResearch.Analysis.CriticalGapBlockRounding
import RiemannResearch.Analysis.CriticalOrdinateLag
import RiemannResearch.Analysis.InverseLogAnchoredGapTests
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single approximation for all lengths of a consecutive gap block

Extend the finite-critical-lag calculation of SharpGapBlockRounding.
The test for a long block uses only the first floor(log² T) gaps.
Every counted start must still fit the full block. This distinction
produces the valid-start factor even for a macroscopic fraction of N(T).
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualZeroOrdinate ActualInfinitePrimeTorus OrdinateLagPhase

def spanDeviation (T : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (Ncount 0 T - m),
    |(Real.log T)⁻¹ * (cutoffOrdinate T (j + m) - cutoffOrdinate T j) -
      2 * Real.pi * c|) / (Ncount 0 T : ℝ)

theorem block_diameter (T : ℝ) {d : ℕ} (ξ : Fin d → ℝ) :
    blockRoundingError T ξ ≤ validFraction T d * 2 := by
  rw [blockRoundingError, roundedRatioBlock, ratioBlock_eq_gapBlockTransform]
  unfold gapBlockTransform
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    validFraction, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((_root_.norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  apply le_trans (b := ∑ _j ∈ Finset.range (Ncount 0 T - d), (2 : ℝ))
  · apply Finset.sum_le_sum
    intro j _
    apply (norm_sub_le _ _).trans
    rw [OrdinateLagPhase.norm_phase, OrdinateLagPhase.norm_phase]
    norm_num
  · simp

private theorem prefix_sum {m d : ℕ} (h : m ≤ d) (T : ℝ) (j : ℕ) (u : ℝ) :
    (∑ r : Fin d, (if r.val < m then u else 0) * cutoffGap T (j + r.val)) =
      u * (cutoffOrdinate T (j + m) - cutoffOrdinate T j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < m then u else 0) * cutoffGap T (j + i)),
    ← sum_consecutive_cutoffGap, Fin.sum_univ_eq_sum_range (fun i => cutoffGap T (j + i)),
    Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono h) (f := fun i =>
    (if i < m then u else 0) * cutoffGap T (j + i)) (by
      intro i _ hi
      simp [if_neg (mt Finset.mem_range.mpr hi)])]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]

/-- A coherent test on a prefix is a witness for any longer block. -/
theorem prefix_chord_lower {T c : ℝ} (ht : 1 < T) (hc : 0 ≤ c) {m d : ℕ} (hm : m ≤ d) :
    validFraction T d * limitingChord c ≤
      worstBlockRoundingError T d + spanDeviation T m c / 2 := by
  obtain ⟨a, ha, ha', hw⟩ := chord_witness hc
  let z := OrdinateLagPhase.phase a (2 * Real.pi * c)
  let ξ : Fin d → ℝ := fun r => if r.val < m then 2 * Real.pi * a / (Real.log T) ^ 2 else 0
  let u : Fin d → ℝ := fun r => if r.val < m then a * (Real.log T)⁻¹ else 0
  have hl := Real.log_pos ht
  have hu : (fun r => Real.log T / (2 * Real.pi) * ξ r) = u := by
    ext r
    dsimp [ξ, u]
    split
    · field_simp
    · rw [mul_zero]
  have hr : (fun r => roundedOrder (Real.log T)⁻¹ (u r)) = fun _ => (0 : ℤ) := by
    funext r
    unfold u roundedOrder
    rw [Int.floor_eq_zero_iff]
    split
    · rw [mul_div_cancel_right₀ _ (by positivity)]
      constructor <;> linarith
    · norm_num
  let J := Ncount 0 T - d
  let X := fun j => (Real.log T)⁻¹ * (cutoffOrdinate T (j + m) - cutoffOrdinate T j)
  have hid : blockRoundingError T ξ =
      ‖(∑ j ∈ Finset.range J, (1 - OrdinateLagPhase.phase a (X j)))‖ /
        (Ncount 0 T : ℝ) := by
    rw [blockRoundingError, roundedRatioBlock, hu]
    simp_rw [show ∀ r, Real.log T / (2 * Real.pi) * ξ r = u r from fun r => congrFun hu r]
    rw [hr, ratioBlock, gapBlockTransform,
      ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    simp only [u, prefix_sum hm, X, zpow_zero, Finset.prod_const_one, OrdinateLagPhase.phase,
      one_mul, mul_assoc]
  have hsup : blockRoundingError T ξ ≤ worstBlockRoundingError T d :=
    le_csSup (show BddAbove (Set.range (fun v : Fin d → ℝ => blockRoundingError T v)) from
      ⟨validFraction T d * 2, by rintro _ ⟨v, rfl⟩; exact block_diameter T v⟩) ⟨ξ, rfl⟩
  apply le_trans _ (add_le_add hsup le_rfl)
  have hz : validFraction T d * limitingChord c =
      ‖∑ _j ∈ Finset.range J, (1 - z)‖ / (Ncount 0 T : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      validFraction, div_mul_eq_mul_div, ← hw]
  rw [hid, hz, spanDeviation, div_right_comm _ _ 2, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let v := ∑ j ∈ Finset.range J, (1 - OrdinateLagPhase.phase a (X j))
  apply (norm_le_norm_sub_add _ v).trans
  rw [add_comm]
  refine add_le_add le_rfl ?_
  unfold v
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply (_root_.norm_sum_le _ _).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show J ≤ Ncount 0 T - m by unfold J; omega))
    (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro j _
  rw [sub_sub_sub_cancel_left]
  apply (OrdinateLagPhase.phase_norm_sub_le a (X j) (2 * Real.pi * c)).trans
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by rw [← one_div]; exact abs_le.mpr ⟨ha, ha'.le⟩)
    (abs_nonneg _)

/-- A common bound for all prefixes up to log² T. -/
theorem uniform_span_deviation :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (Real.log T)^2 →
      spanDeviation T m ((m : ℝ) / (Real.log T)^2) < ε := by
  intro ε hε
  obtain ⟨C, hC, hlow⟩ := eventually_all_span_lower
  have hlim : Tendsto (fun T : ℝ => T * Real.log T / (Ncount 0 T : ℝ)) atTop
      (𝓝 (2 * Real.pi)) := by
    have h := tendsto_count_div_mainTerm.inv₀ one_ne_zero
    have h' := h.const_mul (2 * Real.pi)
    rw [inv_one, mul_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T ht hn
    have ht' := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
    field_simp
  have hfrac := validFraction_of_log_sq_lag (tendsto_floor_log_sq_lag zero_le_one)
  simp only [one_mul] at hfrac
  have he := ((hlim.sub (hfrac.const_mul (2 * Real.pi))).abs).add
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const (2 * C))
  simp only [Function.comp_apply, mul_one, sub_self, abs_zero, zero_mul, add_zero] at he
  filter_upwards [he.eventually_lt_const hε, hlow, eventually_count_pos,
    eventually_gt_atTop (1 : ℝ)] with T hb hlower hn ht m hm
  have hl := Real.log_pos ht
  have hl' := inv_pos.mpr hl
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  let L := Real.log T
  let c := (m : ℝ) / L^2
  let v := validFraction T m
  let J := Ncount 0 T - m
  let X := fun j => cutoffOrdinate T (j + m) - cutoffOrdinate T j
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (sq_pos_of_pos hl)).mpr hm
  have hv : v ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast Nat.sub_le (Ncount 0 T) m)
  have hv' : validFraction T ⌊L^2⌋₊ ≤ v :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.sub_le_sub_left (Nat.le_floor hm) _)) hn'.le
  have hsum : (∑ j ∈ Finset.range J, X j) ≤ (m : ℝ) * T := by
    apply (OrdinateLagPhase.lag_gap_sum_le _ (cutoffOrdinate_monotone T) J m).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (sub_le_self _ (cutoffOrdinate_bounds (T := T) hn).1.le).trans (cutoffOrdinate_le T _)
  have hp (j : ℕ) (hj : j ∈ Finset.range J) :
      |L⁻¹ * X j - 2 * Real.pi * c| ≤ L⁻¹ * X j + (L⁻¹ * (2*C) - 2 * Real.pi * c) := by
    have hj' : j < Ncount 0 T - m := Finset.mem_range.mp hj
    have h1 := (div_le_iff₀ hl).mpr (hlower j m (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 hl'.le
    rw [show (Real.log T)⁻¹ * (2 * Real.pi * m / Real.log T) = 2 * Real.pi * c by
      dsimp [c, L]; ring] at h2
    unfold X L
    exact abs_le.mpr (by constructor <;> linarith only [h2, mul_nonneg hl'.le hC])
  have hbound : spanDeviation T m c ≤
      c * (T * L / (Ncount 0 T : ℝ) - 2 * Real.pi * v) + v * (L⁻¹ * (2*C)) := by
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hp) hn'.le).trans
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, add_div]
    apply (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum hl'.le) hn'.le) le_rfl).trans_eq
    dsimp only [v, validFraction, c, L, J]
    field_simp
    ring
  apply lt_of_le_of_lt hbound
  apply lt_of_le_of_lt _ hb
  apply add_le_add
  · have hp' := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 2 * Real.pi)
    apply (mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hp' _).trans (le_abs_self _)) hc).trans
    exact mul_le_of_le_one_left (abs_nonneg _) hc'
  · exact mul_le_of_le_one_left (by positivity) hv

/-- Exact asymptotic profile simultaneous over *all* lengths. No growth
or convergence assumption on the block length or on its frequencies. -/
theorem uniform_worstBlockRoundingError :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ d : ℕ,
      |worstBlockRoundingError T d - validFraction T d *
        limitingChord ((d : ℝ) / (Real.log T)^2)| < ε := by
  intro ε hε
  have hcrit := critical_span_mean_abs_tendsto (tendsto_floor_log_sq_lag zero_le_one)
  simp only [one_mul] at hcrit
  filter_upwards [eventually_gt_atTop (1 : ℝ), uniform_span_deviation ε hε,
    hcrit.eventually_lt_const hε] with T ht hs hb d
  let c := (d : ℝ) / (Real.log T)^2
  have hc : 0 ≤ c := by unfold c; positivity
  rw [abs_lt]
  by_cases hd : (d : ℝ) ≤ (Real.log T)^2
  · have he : spanDeviation T d c < ε := hs d hd
    have hu : worstBlockRoundingError T d ≤ validFraction T d * limitingChord c +
        spanDeviation T d c / 2 :=
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨ξ, rfl⟩
        exact blockRoundingError_le hc ht ξ)
    have hlo := prefix_chord_lower ht hc (le_refl d)
    change -ε < worstBlockRoundingError T d - validFraction T d * limitingChord c ∧ _
    constructor <;> linarith only [he, hε, hu, hlo]
  · have he : spanDeviation T ⌊(Real.log T)^2⌋₊ 1 < ε := hb
    have hm : ⌊(Real.log T)^2⌋₊ ≤ d :=
      (Nat.floor_lt (by positivity : 0 ≤ (Real.log T)^2)).mpr (lt_of_not_ge hd) |>.le
    have hlo := prefix_chord_lower ht zero_le_one hm
    have hc' : 1 ≤ c := (one_le_div (sq_pos_of_pos (Real.log_pos ht))).mpr (le_of_not_ge hd)
    have hu : worstBlockRoundingError T d ≤ validFraction T d * 2 :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact block_diameter T ξ)
    rw [limitingChord, min_self, mul_one, Real.sin_pi_div_two, mul_one] at hlo
    rw [limitingChord, min_eq_right hc', mul_one, Real.sin_pi_div_two, mul_one]
    constructor <;> linarith only [he, hε, hu, hlo]

/-- info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.uniform_worstBlockRoundingError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_worstBlockRoundingError

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
