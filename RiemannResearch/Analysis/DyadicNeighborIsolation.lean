import RiemannResearch.Analysis.DyadicSparseContourBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Occupied neighbor windows and their factorial counts

Sample one occurrence label uniformly from the dyadic block. A nonisolated
label has another occurrence within the closed unfolded window, possibly at
the same ordinate. Cauchy--Schwarz separates the probability of this event
from the size of the clusters on which it occurs.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode

/-- The number of other occurrence labels in the closed window about i. -/
def boxRow (T r : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ (ranks T).erase i, weight T (-r) r i j

/-- Indicator of an anchor with at least one other label in its window. -/
def boxRowHit (T r : ℝ) (i : ℕ) : ℝ := if boxRow T r i = 0 then 0 else 1

def nonisolatedFraction (T r : ℝ) : ℝ :=
  (∑ i ∈ ranks T, boxRowHit T r i) / ((ranks T).card : ℝ)

def boxRowSecond (T r : ℝ) : ℝ :=
  (∑ i ∈ ranks T, (boxRow T r i) ^ 2) / ((ranks T).card : ℝ)

theorem boxRow_nonneg (T r : ℝ) (i : ℕ) : 0 ≤ boxRow T r i := by
  unfold boxRow
  apply Finset.sum_nonneg
  intro j _
  unfold weight
  split <;> norm_num

theorem boxRow_mono (T : ℝ) {r R : ℝ} (h : r ≤ R) (i : ℕ) :
    boxRow T r i ≤ boxRow T R i := by
  apply Finset.sum_le_sum
  intro j _
  unfold weight
  split_ifs with a b b
  · exact le_rfl
  · exact (b ⟨(neg_le_neg h).trans a.1, a.2.trans h⟩).elim
  · norm_num
  · exact le_rfl

theorem boxRowSecond_mono (T : ℝ) {r R : ℝ} (h : r ≤ R) :
    boxRowSecond T r ≤ boxRowSecond T R := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (boxRow_nonneg T r i) (boxRow_mono T h i) 2

private theorem rowHit_id (T r : ℝ) (i : ℕ) :
    boxRowHit T r i * boxRow T r i = boxRow T r i ∧
      boxRowHit T r i ^ 2 = boxRowHit T r i := by
  by_cases hz : boxRow T r i = 0 <;> simp [boxRowHit,hz]

theorem nonisolatedFraction_nonneg (T r : ℝ) : 0 ≤ nonisolatedFraction T r := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ => by unfold boxRowHit; split <;> norm_num

/-- The inequality is finite and remains valid for an empty block. -/
theorem closedBox_sq_le_fraction_mul_second (T r : ℝ) :
    actualIntervalMean T (-r) r ^ 2 ≤ nonisolatedFraction T r * boxRowSecond T r := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ranks T) (boxRowHit T r) (boxRow T r)
  simp_rw [(rowHit_id T r _).1,(rowHit_id T r _).2] at hcs
  change ((∑ i ∈ ranks T, boxRow T r i) / ((ranks T).card : ℝ)) ^ 2 ≤ _
  rw [div_pow]
  calc
    _ ≤ ((∑ i ∈ ranks T, boxRowHit T r i) * ∑ i ∈ ranks T, boxRow T r i ^ 2) /
        (((ranks T).card : ℝ) ^ 2) := div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = _ := by unfold nonisolatedFraction boxRowSecond; ring

/-- Under a uniform second moment at one fixed window, it suffices to bound
only the fraction of anchors having any neighbor, with no rate in height. -/
theorem sparseVarianceUpper_of_nonisolatedFraction {R C : ℝ} (hC : 0 < C)
    (h₂ : ∀ᶠ T : ℝ in atTop, boxRowSecond T R ≤ C)
    (h₁ : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ᶠ T : ℝ in atTop, nonisolatedFraction T r ≤ δ) :
    SparseVarianceUpper := by
  apply sparseVarianceUpper_iff_closed_boxes.mpr
  intro c hc
  obtain ⟨r,hr,hrR,hp⟩ := h₁ (c ^ 2 / C) (div_pos (pow_pos hc _) hC)
  refine ⟨r,hr,?_⟩
  filter_upwards [hp,h₂] with T ht he
  have hmoment := (boxRowSecond_mono T hrR).trans he
  have hmul := (mul_le_mul_of_nonneg_left hmoment (nonisolatedFraction_nonneg T r)).trans
    (mul_le_mul_of_nonneg_right ht hC.le)
  rw [div_mul_cancel₀ _ hC.ne'] at hmul
  have hsq := (closedBox_sq_le_fraction_mul_second T r).trans hmul
  change actualIntervalMean T (-r) r ≤ c
  by_contra! hn
  nlinarith only [hsq,mul_pos (sub_pos.mpr hn) (show 0 < actualIntervalMean T (-r) r + c by linarith)]

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.closedBox_sq_le_fraction_mul_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedBox_sq_le_fraction_mul_second

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.sparseVarianceUpper_of_nonisolatedFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseVarianceUpper_of_nonisolatedFraction

/-- Any nonisolated occurrence contributes at least one to its factorial row. -/
theorem boxRowHit_le (T r : ℝ) (i : ℕ) : boxRowHit T r i ≤ boxRow T r i := by
  classical
  have aux (s : Finset ℕ) :
      (∑ j ∈ s, weight T (-r) r i j) = 0 ∨ 1 ≤ ∑ j ∈ s, weight T (-r) r i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      have hw : weight T (-r) r i j = 0 ∨ weight T (-r) r i j = 1 := by
        unfold weight
        split <;> simp
      rcases hw with hz | ho
      · rw [hz,zero_add]; exact ih
      · rw [ho]
        rcases ih with he | he
        · exact Or.inr (by rw [he,add_zero])
        · exact Or.inr (by linarith)
  have h : boxRow T r i = 0 ∨ 1 ≤ boxRow T r i := aux _
  rcases h with h | h
  · simp [boxRowHit,h]
  · simpa only [boxRowHit,if_neg (by linarith : boxRow T r i ≠ 0)] using h

theorem nonisolatedFraction_le_closedBox (T r : ℝ) :
    nonisolatedFraction T r ≤ actualIntervalMean T (-r) r := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ => boxRowHit_le T r i

/-- At a fixed positive reference radius with bounded second row moment,
small nonisolation probabilities are equivalent to the sparse variance bound. -/
theorem sparseVarianceUpper_iff_nonisolatedFraction {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (h₂ : ∀ᶠ T : ℝ in atTop, boxRowSecond T R ≤ C) :
    SparseVarianceUpper ↔ ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ᶠ T : ℝ in atTop, nonisolatedFraction T r ≤ δ := by
  refine ⟨?_, sparseVarianceUpper_of_nonisolatedFraction hC h₂⟩
  intro H δ hδ
  obtain ⟨u,hu,hb⟩ := sparseVarianceUpper_iff_closed_boxes.mp H δ hδ
  refine ⟨min u R, lt_min hu hR, min_le_right _ _,?_⟩
  filter_upwards [hb] with T hT
  exact (nonisolatedFraction_le_closedBox T _).trans ((closedCount_mono T (min_le_left u R)).trans hT)


/-- The regular part of the signed rectangle is asymptotic to twice the
radius, with uniform relative error even for radii shrinking with height. -/
theorem eventually_horizontal_box_error {e : ℝ} (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      |horizontalMean T (-r) r + 2*r - 1 - actualIntervalMean T (-r) r| ≤ e*r := by
  obtain ⟨K,_,hsm⟩ := smoothEdgeMean_error
  obtain ⟨C,hC,hw⟩ := scaledWidthMean_loss_uniform
  have hg : Tendsto (fun T => K / scale T + C / T) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (scale_atTop.const_div_atTop K).add h
  filter_upwards [eventually_gt_atTop (2 * Real.pi),eventually_anchor_nonempty,
    scale_atTop.eventually_ge_atTop (1:ℝ),hw,hg.eventually_lt_const (half_pos he)]
    with T ht hn hL hw' hsmall
  intro r hr hr1
  have hl : -r ≤ r := by linarith
  have hc := hw' hl ((le_div_iff₀ (scale_pos ht)).mpr (by linarith) : -1 ≤ -r / scale T)
    ((div_le_iff₀ (scale_pos ht)).mpr (by linarith) : r / scale T ≤ 1)
  have hS := abs_le.mp (hsm ht hl hn)
  have ha := actual_zeroMode_edge_split ht hl hn
  simp only [selfWeight,if_pos (show -r ≤ 0 ∧ 0 ≤ r from ⟨neg_nonpos.mpr hr,hr⟩)] at ha
  change K / scale T + C / T < e / 2 at hsmall
  have small := mul_le_mul_of_nonneg_left hsmall.le (show 0 ≤ 2*r by positivity)
  rw [abs_le]
  have hpos := mul_nonneg hr (div_nonneg hC (by linarith [Real.pi_gt_three] : 0 ≤ T))
  simp only [div_eq_mul_inv] at hS hc small hpos
  constructor <;> linarith only [hS.1,hS.2,hc.1,hc.2,ha,small,hpos]

/-- Once the bulk slope dominates the gamma and clipping errors, the mean
smooth-edge increment is nonnegative simultaneously at all radii up to one. -/
theorem eventually_unit_smoothEdge_nonneg :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ smoothEdgeMean T (-r) r := by
  obtain ⟨K,_,hsm⟩ := smoothEdgeMean_error
  obtain ⟨C,_,hclip⟩ := scaledWidthMean_loss_uniform
  have he : Tendsto (fun T => K / scale T + C / T) atTop (𝓝 0) := by
    have hc : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (scale_atTop.const_div_atTop K).add hc
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty,
    scale_atTop.eventually_ge_atTop (1 : ℝ),he.eventually_lt_const zero_lt_one,hclip]
    with T ht hn hL hsmall hclip'
  intro r hr hr1
  have hl : -r ≤ r := by linarith
  have h := hclip' hl ((le_div_iff₀ (scale_pos ht)).mpr (by linarith) : -1 ≤ -r / scale T)
    ((div_le_iff₀ (scale_pos ht)).mpr (by linarith) : r / scale T ≤ 1)
  have hs := (abs_le.mp (hsm ht hl hn)).1
  have htotal := mul_le_mul_of_nonneg_left hsmall.le (sub_nonneg.mpr hl)
  simp only [div_eq_mul_inv] at h hs htotal
  linarith only [h.2, hs, htotal]

/-- The actual signed horizontal term, including its self jump, is at most
one plus the closed factorial box, with one common large-height threshold. -/
theorem eventually_unit_horizontal_le_closedBox :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      horizontalMean T (-r) r ≤ 1 + actualIntervalMean T (-r) r := by
  filter_upwards [eventually_unit_smoothEdge_nonneg, eventually_gt_atTop (2 * Real.pi),
    eventually_anchor_nonempty] with T h ht hn
  intro r hr hr1
  have hs := h r hr hr1
  have hh := actual_zeroMode_edge_split ht (show -r ≤ r by linarith) hn
  simp only [selfWeight,if_pos (show -r ≤ 0 ∧ 0 ≤ r from ⟨neg_nonpos.mpr hr,hr⟩)] at hh
  linarith only [hs,hh]

theorem nonisolatedFraction_le_one (T r : ℝ) : nonisolatedFraction T r ≤ 1 := by
  by_cases hc : (ranks T).card = 0
  · simp [nonisolatedFraction,hc]
  have hd : (0 : ℝ) < (ranks T).card := by exact_mod_cast Nat.pos_of_ne_zero hc
  apply (div_le_iff₀ hd).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ _i ∈ ranks T, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      unfold boxRowHit
      split <;> norm_num
    _ = _ := by simp

/-- A bounded second row moment suffices for one finite tolerance uniformly
over the whole unit window. It does not force arbitrarily small tolerances. -/
theorem eventually_horizontal_le_one_add_sqrt {C : ℝ} (hC : 0 ≤ C)
    (h₂ : ∀ᶠ T : ℝ in atTop, boxRowSecond T 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      horizontalMean T (-r) r ≤ 1 + Real.sqrt C := by
  filter_upwards [eventually_unit_horizontal_le_closedBox,h₂] with T h ht
  intro r hr hr1
  have hs := (boxRowSecond_mono T hr1).trans ht
  have hp := (mul_le_mul_of_nonneg_left hs (nonisolatedFraction_nonneg T r)).trans
    (mul_le_mul_of_nonneg_right (nonisolatedFraction_le_one T r) hC)
  rw [one_mul] at hp
  have hsq := (closedBox_sq_le_fraction_mul_second T r).trans hp
  have ha : actualIntervalMean T (-r) r ≤ Real.sqrt C := by
    by_contra! hx
    have hh := mul_pos (sub_pos.mpr hx)
      (show 0 < actualIntervalMean T (-r) r + Real.sqrt C by linarith [Real.sqrt_nonneg C])
    nlinarith only [hh,hsq,Real.sq_sqrt hC]
  exact (h r hr hr1).trans (by linarith only [ha])


open ActualZeroOrdinate Zeta23

/-- At every radius through one unfolded unit the unweighted factorial row
is bounded by an actual physical interval of length two, including ties.
The left physical endpoint is strictly below every admissible partner. -/
theorem boxRow_le_physical_unit_count {T r : ℝ} (ht : 2 * Real.pi < T)
    (hL : 2 ≤ scale T) (hr : r ≤ 1) {i : ℕ} (hi : i ∈ ranks T) :
    boxRow T r i ≤ (Ncount (cutoffOrdinate (2*T) i - 1) (cutoffOrdinate (2*T) i + 1) : ℝ) := by
  classical
  let x := cutoffOrdinate (2*T) i
  have hx : T < x := ((mem_ranks_iff (by linarith [Real.pi_gt_three])).mp hi).2
  have hxc : x ≤ 2*T := cutoffOrdinate_le _ _
  let s := ((ranks T).erase i).filter fun j => weight T (-r) r i j ≠ 0
  have hcard : boxRow T r i = (s.card : ℝ) := by
    calc
      _ = ∑ j ∈ (ranks T).erase i, if weight T (-r) r i j ≠ 0 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        unfold weight
        split <;> norm_num
      _ = _ := by rw [← Finset.sum_filter]; simp [s]
  have sub : s ⊆ Finset.Ico (Ncount 0 (x-1)) (Ncount 0 (x+1)) := by
    intro j hj
    obtain ⟨hjr,hw⟩ := Finset.mem_filter.mp hj
    have hjr' : j ∈ ranks T := (Finset.mem_erase.mp hjr).2
    have hjc : j < Ncount 0 (2*T) := (Finset.mem_Ico.mp hjr').2
    let y := cutoffOrdinate (2*T) j
    have hW : -r ≤ scale T * (y-x) ∧ scale T * (y-x) ≤ r := by
      by_contra hn
      exact hw (if_neg hn)
    have hLy : x-1 < y := by
      by_contra! hn
      have ha := mul_le_mul_of_nonneg_left (show y-x ≤ -1 by linarith) (scale_pos ht).le
      linarith only [hW.1,ha,hL,hr]
    have hUy : y ≤ x+1 := by
      by_contra! hn
      have ha := mul_lt_mul_of_pos_left (show 1 < y-x by linarith) (scale_pos ht)
      linarith only [hW.2,ha,hL,hr]
    have hlo := cutoffOrdinate_le_iff_lt_Ncount (b := x-1) hjc
    rw [min_eq_right (by linarith only [hxc] : x-1 ≤ 2*T)] at hlo
    refine Finset.mem_Ico.mpr ⟨le_of_not_gt (fun h => hLy.not_ge (hlo.mpr h)),?_⟩
    exact ((cutoffOrdinate_le_iff_lt_Ncount (b := x+1) hjc).mp hUy).trans_le
      (Ncount_mono (a := 0) (c := 0) le_rfl (min_le_right _ _))
  have ha := Ncount_add (a := 0) (b := x-1) (c := x+1) (by linarith [Real.pi_gt_three])
    (by linarith)
  have hNat := Finset.card_le_card sub
  rw [Nat.card_Ico] at hNat
  have hn : s.card ≤ Ncount (x-1) (x+1) := by omega
  rw [hcard]
  exact_mod_cast hn

/-- An unconditional arithmetic upper bound for the signed horizontal term
at every unfolded width through one. Its loss grows logarithmically in T. -/
theorem eventually_horizontal_unit_log_upper :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      horizontalMean T (-r) r ≤ 1 + 2 * A * Real.log (2*T+4) := by
  obtain ⟨A,hA,hb⟩ := exists_shortWindow_count_bound
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_gt_atTop (2*Real.pi),scale_atTop.eventually_ge_atTop 2,
    eventually_unit_horizontal_le_closedBox,eventually_anchor_nonempty] with T ht hL hH hne
  intro r hr hr1
  have hd : (0 : ℝ) < (ranks T).card := by
    have hne' : (ranks T).Nonempty := signedRanks_eq T ▸ hne
    exact_mod_cast hne'.card_pos
  apply (hH r hr hr1).trans
  apply add_le_add le_rfl
  change (∑ i ∈ ranks T, boxRow T r i) / ((ranks T).card:ℝ) ≤ _
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ ∑ _i ∈ ranks T, 2 * A * Real.log (2*T+4) := by
      apply Finset.sum_le_sum
      intro i hi
      let x := cutoffOrdinate (2*T) i
      have hx : T < x := ((mem_ranks_iff (by linarith [Real.pi_gt_three])).mp hi).2
      have hxc : x ≤ 2*T := cutoffOrdinate_le _ _
      have hx0 : 0 ≤ x-1 := by linarith [Real.pi_gt_three]
      have hh := hb (x-1) (x+1) hx0 (by linarith) (by linarith)
      have hl := Real.log_le_log (show 0 < x-1+4 by linarith) (show x-1+4 ≤ 2*T+4 by linarith)
      exact ((boxRow_le_physical_unit_count ht hL hr1 hi).trans hh).trans
        (mul_le_mul_of_nonneg_left hl (by linarith))
    _ = _ := by simp [nsmul_eq_mul,mul_comm]


/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.eventually_horizontal_unit_log_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_horizontal_unit_log_upper

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.eventually_horizontal_le_one_add_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_horizontal_le_one_add_sqrt

end RiemannResearch.Analysis.DyadicGapVarianceDuality
