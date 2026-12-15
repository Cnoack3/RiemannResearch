import RiemannResearch.Analysis.FZAnnularUniform
import Mathlib.Tactic

/-!
# Linear cost in phase mean, simultaneously for all stacks

An explicit integrable majorant avoids any choice of a measurable
stack and applies even to phase-dependent choices of its length.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

theorem total_tilt_linear_log {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, tilt T c i) ≤ B * T * Real.log T := by
  obtain ⟨C, H, hC, hH, hd⟩ := uniformSelbergDensity_one
  have hg := sub_pos.mpr hc'
  refine ⟨1 + 2 * C * (1 + c / (1 - c)), by positivity, ?_⟩
  filter_upwards [annular_count_upper, eventually_ge_atTop H] with T hN ht
  have hT := hH.trans_le ht
  have h0 := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have he := exterior_scaled hT hc hc' (K:=2 * C * T * Real.log T) (by positivity)
    (δ:=0) le_rfl (fun t hx => strictTail_of_selbergDensity T C 1 t h0 hx (hd T ht))
  rw [mul_zero, Real.exp_zero, mul_one] at he
  have hm : (∑ i : Copies T, tilt T c i) ≤ (Ncount 0 T : ℝ) + exterior T c 0 := by
    have heq : (Ncount 0 T : ℝ) = ∑ _ : Copies T, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_one]
    rw [heq, exterior, badWeightedSum, FiniteStrictTail.badSum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_left zero_le_one
    rename_i h
    have hi : copyDisplacement T i = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
    simp [tilt, hi]
  exact hm.trans ((add_le_add hN he).trans_eq (by ring))

def arcCover (x r z : ℝ) :=
  ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
    (Set.Icc (x - k - r) (x - k + r)).indicator (fun _ => (1 : ℝ)) z

theorem arcCover_nonneg (x r z : ℝ) : 0 ≤ arcCover x r z :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem arcCover_one {x r z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : |offset x z| ≤ r) :
    1 ≤ arcCover x r z := by
  let k := ⌊x - z + 1 / 2⌋
  have hk : k ∈ Finset.Icc (-1 : ℤ) 1 := by
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith [hx.1, hz.2]), ?_⟩
    have : k < 2 := Int.floor_lt.mpr (by push_cast; linarith [hx.2, hz.1])
    omega
  have he : offset x z = x - k - z := by unfold k offset Int.fract; ring
  rw [he, abs_le] at h
  unfold arcCover
  refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _) hk)
  rw [Set.indicator_of_mem (by constructor <;> linarith : z ∈ Set.Icc (x - k - r) (x - k + r))]

theorem arcCover_integrable (x r : ℝ) : Integrable (arcCover x r) volume := by
  unfold arcCover
  exact integrable_finsetSum _ fun k _ =>
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

theorem arcCover_integral (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ z, arcCover x r z) = 6 * r := by
  unfold arcCover
  rw [integral_finsetSum]
  · refine Eq.trans (b := ∑ _ ∈ Finset.Icc (-1 : ℤ) 1, 2 * r) ?_ (by
      rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc (-1 : ℤ) 1).card = 3 by decide]
      push_cast; ring)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  exact fun k _ =>
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

def phaseMajorant (α c T W z : ℝ) :=
  ∑ i : Copies T, tilt T c i * arcCover (point α T i) (W / Real.log T) z

theorem phaseMajorant_nonneg (α c T W z : ℝ) : 0 ≤ phaseMajorant α c T W z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (arcCover_nonneg _ _ _)

theorem phaseWindow_le_majorant {T z : ℝ} (ht : 1 < T) (hz : z ∈ Icc (0 : ℝ) 1)
    (α c W : ℝ) : phaseWindow α c T z W ≤ phaseMajorant α c T W z := by
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact le_mul_of_one_le_right (Real.exp_nonneg _) (arcCover_one (point_mem α T i) hz
      ((le_div_iff₀ (Real.log_pos ht)).mpr (by rwa [mul_comm])))
  exact mul_nonneg (Real.exp_nonneg _) (arcCover_nonneg _ _ _)

theorem phaseMajorant_integrable (α c T W : ℝ) : Integrable (phaseMajorant α c T W) volume := by
  unfold phaseMajorant
  exact integrable_finsetSum _ fun _ _ => (arcCover_integrable _ _).const_mul _

theorem phaseMajorant_integral {T W : ℝ} (ht : 1 < T) (hW : 0 ≤ W) (α c : ℝ) :
    (∫ z, phaseMajorant α c T W z) =
      (∑ i : Copies T, tilt T c i) * (6 * (W / Real.log T)) := by
  unfold phaseMajorant
  rw [integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, arcCover_integral _ (div_nonneg hW (Real.log_pos ht).le)]
  exact fun _ _ => (arcCover_integrable _ _).const_mul _

theorem phaseMajorant_bound {c W : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hw : 0 ≤ W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ α : ℝ, (∫ z, phaseMajorant α c T W z) ≤ D * T := by
  obtain ⟨B, hB, h⟩ := total_tilt_linear_log hc hc'
  refine ⟨6 * W * B, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht hT
  have hl := Real.log_pos hT
  intro α
  rw [phaseMajorant_integral hT hw]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 6 * (W / Real.log T))).trans_eq
    (by field_simp)

theorem annular_phase_majorant {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∃ g : ℝ → ℝ, Integrable g volume ∧ (∀ z, 0 ≤ g z) ∧ (∫ z, g z) ≤ C * T ∧
        ∀ z ∈ Icc (0 : ℝ) 1, fullAnnuli α c T z ≤ g z ∧ ∀ m : ℕ,
          ∑ j ∈ nodes α T z, annularExcess α c T z m j ≤ g z := by
  let W := 2 * α * outerScale α
  let F := annularFactor (outerScale α) c
  have hK := outerScale_pos ha
  have hF : 0 ≤ F := annularFactor_nonneg hK.le c
  have hb := lowerCost_nonneg α
  obtain ⟨D, hD, he⟩ := phaseMajorant_bound hc hc' (by unfold W;positivity : 0 ≤ W)
  refine ⟨F * (2 * D + lowerCost α), by positivity, ?_⟩
  filter_upwards [fullAnnuli_le_window ha hc, excess_le_clipped ha hc, eventually_ge_atTop (2 : ℝ),
    (tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually he] with T h h' ht hu
  let b := (Icc (0 : ℝ) 1).indicator (fun _ => lowerCost α)
  have hi : Integrable b volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hbi : (∫ z, b z) = lowerCost α := by
    unfold b
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]
    simp
  let G := phaseMajorant α c (T + 2) W
  have hG : Integrable G volume := phaseMajorant_integrable _ _ _ _
  refine ⟨fun z => F * (G z + b z), (hG.add hi).const_mul _, fun z =>
    mul_nonneg hF (add_nonneg (phaseMajorant_nonneg _ _ _ _ _)
      (Set.indicator_nonneg (fun _ _ => hb) z)), ?_, ?_⟩
  · rw [integral_const_mul, integral_add hG hi, hbi, mul_assoc F, add_mul]
    have hs : (∫ z, G z) ≤ D * (T + 2) := hu α
    exact mul_le_mul_of_nonneg_left (add_le_add
      (by linarith [mul_le_mul_of_nonneg_left ht hD])
      (le_mul_of_one_le_right hb (by linarith))) hF
  intro z hz
  have hg : fullAnnuli α c T z ≤ F * (G z + b z) := by
    rw [show b z = lowerCost α from Set.indicator_of_mem hz _]
    exact (h z hz).trans (mul_le_mul_of_nonneg_left
      (add_le_add (phaseWindow_le_majorant (by linarith : 1 < T + 2) hz α c W) le_rfl) hF)
  exact ⟨hg, fun m => (Finset.sum_le_sum fun j _ => (h' z m j).trans (min_le_left _ _)).trans hg⟩

#print axioms annular_phase_majorant

end RiemannResearch.Analysis.FZInterval
