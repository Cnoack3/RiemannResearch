import RiemannResearch.Analysis.FZCrowdedMesh
import RiemannResearch.Analysis.FZShiftedTransfer
import RiemannResearch.Analysis.FZThinWindow
import Mathlib.Tactic

/-!
# A necessary bound for crowding at each phase

Good nodes cost only the excess of the level square above one.
The exceptional nodes use the unweighted unit-interval estimate.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

theorem block_depth_unique {H T : ℝ} {m n : ℕ}
    (hm : blockRange H T m) (hm' : blockTop T m < H)
    (hn : blockRange H T n) (hn' : blockTop T n < H) : m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact (not_le.mpr hm' (hn m (Finset.mem_range.mpr h))).elim
  · exact h
  · exact (not_le.mpr hn' (hm n (Finset.mem_range.mpr h))).elim

theorem unweighted_tube_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T → ∀ δ t h : ℝ, |t| ≤ T + 1 → h < 1 / 2 →
      tubeMass T 0 δ t h ≤ B * Real.log T := by
  obtain ⟨B, hB, hb⟩ := local_zero_count
  have hb0 := zero_lt_one.trans_le hB
  refine ⟨2 * B, by positivity, ?_⟩
  intro T ht δ t h hpos hh
  have ht' : 1 < T := by linarith
  have hlt : |t - 1 / 2|+3 ≤ T^2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hpos
    have hh' : |t - 1 / 2| ≤ T + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  refine (tubeMass_unit ht' le_rfl hh (r := Real.log T * δ) le_rfl).trans ?_
  rw [zero_mul, Real.exp_zero, one_mul]
  exact ((hb _).trans (mul_le_mul_of_nonneg_left hlog hb0.le)).trans_eq (by ring)

theorem crowd_phase_bound {α c κ K a : ℝ} (hα : 0 < α)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ)
    (ha : 0 < a) (ha' : 3 * a < 1) (hw : 2 * α * a ≤ 1)
    (hcost : 36 * κ * circleCap κ K * a < 1) (hp : ShiftedComparison α c κ K) :
    ∀ᶠ H : ℝ in atTop, ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧ ∀ᶠ T : ℝ in atTop,
      ∀ m : ℕ, blockRange H T m → blockTop T m < H → ∀ z ∈ Icc (0:ℝ) 1,
        ∑ j ∈ nodes α T z, crowdedRow T (radiusCut 1 1 c T 0) a (node α z j) ≤
          G * T * Real.log T / Real.exp (thinMark c T) +
          C * ∑ j ∈ coarseIndices α T, shiftedStack α T z m j := by
  classical
  obtain ⟨C, hC, hg⟩ := crowded_product_bound hα hk hK hκ ha ha' hw hcost
  obtain ⟨B, hB, hb⟩ := unweighted_tube_uniform
  unfold ShiftedComparison at hp
  filter_upwards [hp, eventually_gt_atTop (1:ℝ)] with H hh hH
  obtain ⟨F, hF, hf⟩ := hh
  refine ⟨C, B * F, hC, by positivity, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (4:ℝ),
    (thinRadius_tendsto c).eventually_le_const (by norm_num : (0:ℝ) < 1 / 256),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max (512 * κ) (1 / α)))]
    with T ht hT hδ hl
  have ht' : 1 < T := by linarith
  have hL := Real.log_pos ht'
  have hq := (div_lt_iff₀ hα).mp ((le_max_right _ _).trans_lt hl)
  have hv : halfWidth α T < 1 / 2 := by
    rw [halfWidth, div_lt_iff₀ (by positivity)]
    linarith
  have hw' : a / Real.log T ≤ halfWidth α T := by
    rw [halfWidth, div_le_div_iff₀ hL (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hw hL.le]
  intro m hm hend z hz
  obtain ⟨n, hn, hen, E, hE, he⟩ := ht z hz
  have hmn := block_depth_unique hm hend hn hen
  subst n
  let J := nodes α T z
  rw [← Finset.sum_filter_add_sum_filter_not J (fun j => j ∈ E)]
  refine add_le_add ?_ ?_
  · have hs : (J.filter fun j => j ∈ E) ⊆ E := fun j hj => (Finset.mem_filter.mp hj).2
    refine le_trans (b := ∑ _ ∈ J.filter (fun j => j ∈ E), B * Real.log T) ?_ ?_
    · exact Finset.sum_le_sum fun j hj => (crowded_le_mass ht' ha hw').trans
        (hb T hT _ _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 hv)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
      (by positivity : 0 ≤ B * Real.log T)).trans ?_
    rw [le_div_iff₀ (Real.exp_pos _)]
    exact le_trans (show
      (E.card:ℝ) * (B * Real.log T) * Real.exp (thinMark c T) ≤
        (E.card * Real.exp (thinMark c T)) * (B * Real.log T) by apply le_of_eq; ring)
      ((mul_le_mul_of_nonneg_right hE (by positivity)).trans_eq (by ring))
  · rw [Finset.mul_sum]
    refine le_trans (b := ∑ j ∈ J.filter (fun j => j ∉ E), C * shiftedStack α T z m j) ?_ ?_
    · refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj', hh'⟩ := Finset.mem_filter.mp hj
      exact hg T _ _ _ _ hT ((le_max_left _ _).trans_lt hl) hδ
        (Finset.mem_filter.mp hj').2 hv (shiftedLevel_ge_one hH hm α z j)
        (shiftedLevel_identity hH hm α z j) (he j hj' hh')
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
      (fun j _ _ => mul_nonneg hC (stack_nonneg hH hm α z j))

end RiemannResearch.Analysis.FZInterval
