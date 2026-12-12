import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Decay rate at the reflected passage edge

Below the critical cap, the tilted CDF counts each surviving occurrence
with weight one before division by Z. A floor of one such weight makes
the logarithm finite even when no occurrence survives. At every positive
CDF value under the cap the floor is inactive.

The finite error from replacing the decay rate by the tilted mean is at
most log N / τ. The bound is simultaneous in the observation level and
allows moving levels. No hypothesis about the ordinary Airy limit enters.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

def flooredEdgeCDF (order : RowOrder) (n : ℕ) (T τ s : ℝ) : ℝ :=
  max (1 / edgePartition order n T τ) (tiltedOriginCDF order n T τ s)

def flooredEdgeRate (order : RowOrder) (n : ℕ) (T τ s : ℝ) : ℝ :=
  -Real.log (flooredEdgeCDF order n T τ s) / τ

private theorem count_ge_one_of_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) {s z : ℝ}
    (hp : 0 < (∑ i, if f i ≤ s then (1 : ℝ) else 0) / z) :
    1 ≤ ∑ i, if f i ≤ s then (1 : ℝ) else 0 := by
  classical
  have hex : ∃ i, f i ≤ s := by
    by_contra! h
    have hz : (∑ i, if f i ≤ s then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => if_neg (not_le.mpr (h i)))
    rw [hz,zero_div] at hp
    exact lt_irrefl _ hp
  obtain ⟨i,hi⟩ := hex
  let g := fun j => if f j ≤ s then (1 : ℝ) else 0
  have hg (j : ι) : 0 ≤ g j := by unfold g; split <;> norm_num
  have h : g i = 1 := if_pos hi
  exact h.symm.trans_le (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ i))

/-- The floor only changes an empty event in the range of levels used. -/
theorem flooredEdgeCDF_eq_of_pos (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T τ s : ℝ} (hs : s ≤ passageEdgeThreshold n 0)
    (hp : 0 < tiltedOriginCDF order n T τ s) :
    flooredEdgeCDF order n T τ s = tiltedOriginCDF order n T τ s := by
  unfold flooredEdgeCDF
  apply max_eq_right
  rw [tiltedOriginCDF_eq order hn T τ hs] at hp ⊢
  exact div_le_div_of_nonneg_right
    (count_ge_one_of_pos (fun c : Copies T => markedOriginScore order n c.1.1) hp)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem flooredEdgeCDF_bounds (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T τ s : ℝ} (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0) :
    1 / edgePartition order n T τ ≤ flooredEdgeCDF order n T τ s ∧
      flooredEdgeCDF order n T τ s ≤ (Ncount 0 T : ℝ) / edgePartition order n T τ := by
  have hZ : 0 ≤ edgePartition order n T τ :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hN' : (1 : ℝ) ≤ Ncount 0 T := by
    exact_mod_cast (show 1 ≤ Ncount 0 T from hN)
  unfold flooredEdgeCDF
  refine ⟨le_max_left _ _, max_le (div_le_div_of_nonneg_right hN' hZ) ?_⟩
  rw [tiltedOriginCDF_eq order hn T τ hs]
  apply div_le_div_of_nonneg_right _ hZ
  calc
    _ ≤ ∑ _c : Copies T, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := edge_copy_sum_one T

/-- Each log weight is bounded by log Z. The reverse bound follows from
the entropy identity with its nonnegative remainder. -/
theorem edgeTiltMean_logPartition_bounds (order : RowOrder) (n : ℕ) {T τ : ℝ}
    (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) :
    τ * edgeTiltMean order n T τ ≤ Real.log (edgePartition order n T τ) ∧
      Real.log (edgePartition order n T τ) ≤
        τ * edgeTiltMean order n T τ + Real.log (Ncount 0 T) := by
  have hZ := (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T).trans_le
    (count_le_edgePartition order n T hτ)
  constructor
  · rw [edgeTiltMean,← mul_div_assoc,div_le_iff₀ hZ,Finset.mul_sum,edgePartition,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have hw := Real.log_le_log (Real.exp_pos _) (edgePartition_ge_weight order n τ c.1.2)
    rw [Real.log_exp] at hw
    rw [← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
  · rw [edgeTiltMean_entropy order n hN hτ]
    linarith only [div_nonneg (edgeEntropySlack_nonneg order n hN hτ) hZ.le]

theorem flooredEdgeRate_error (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T τ s : ℝ} (hN : 0 < Ncount 0 T) (hτ : 0 < τ) (hs : s ≤ passageEdgeThreshold n 0) :
    |flooredEdgeRate order n T τ s - edgeTiltMean order n T τ| ≤
      Real.log (Ncount 0 T) / τ := by
  have hN' : (0:ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  have hZ := hN'.trans_le (count_le_edgePartition order n T hτ.le)
  obtain ⟨ha,hb⟩ := flooredEdgeCDF_bounds order hn (τ := τ) hN hs
  have hl := Real.log_le_log (one_div_pos.mpr hZ) ha
  have hu := Real.log_le_log ((one_div_pos.mpr hZ).trans_le ha) hb
  rw [Real.log_div one_ne_zero hZ.ne',Real.log_one] at hl
  rw [Real.log_div hN'.ne' hZ.ne'] at hu
  obtain ⟨h₁,h₂⟩ := edgeTiltMean_logPartition_bounds order n hN hτ.le
  rw [flooredEdgeRate,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hτ,add_mul,neg_mul,div_mul_cancel₀ _ hτ.ne']
    linarith only [hu,h₁]
  · rw [sub_le_iff_le_add,div_le_iff₀ hτ,add_mul,div_mul_cancel₀ _ hτ.ne']
    linarith only [hl,h₂]

private theorem edgeRate_count_large :
    ∀ᶠ T : ℝ in atTop, 1 < (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_count_ge_log,Real.tendsto_log_atTop.eventually_ge_atTop
    (16 * Real.pi),eventually_gt_atTop (1:ℝ)] with T hN hlog ht
  have ht' := zero_lt_one.trans ht
  apply ht.trans_le
  apply le_trans _ hN
  calc
    T = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The same error bound holds for all levels below the cap at a given height. -/
theorem eventually_flooredEdgeRate_error (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    ∀ᶠ T : ℝ in atTop, ∀ s ≤ passageEdgeThreshold (n T) 0,
      |flooredEdgeRate order (n T) T (u T * Real.log (Ncount 0 T)) s -
        edgeTiltMean order (n T) T (u T * Real.log (Ncount 0 T))| ≤ 1 / u T := by
  filter_upwards [hn.eventually_gt_atTop 0,hu.eventually_gt_atTop 0,edgeRate_count_large]
    with T hi huT hN s hs
  have hL := Real.log_pos hN
  have hp : 0 < Ncount 0 T := Nat.cast_pos.mp (zero_lt_one.trans hN)
  apply (flooredEdgeRate_error order hi hp (mul_pos huT hL) hs).trans_eq
  field_simp

theorem flooredEdgeRate_tendsto_below_cap (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ} (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => flooredEdgeRate order (n T) T (u T * Real.log (Ncount 0 T)) (s T))
      atTop (𝓝 maximalDisplacement) := by
  have hd : Tendsto (fun T => flooredEdgeRate order (n T) T
      (u T * Real.log (Ncount 0 T)) (s T) -
      edgeTiltMean order (n T) T (u T * Real.log (Ncount 0 T))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hu.const_div_atTop (1:ℝ))
    filter_upwards [eventually_flooredEdgeRate_error order hn hu,hs] with T h hT
    rw [Real.norm_eq_abs]
    exact h (s T) hT
  simpa only [sub_add_cancel,zero_add] using hd.add (edgeTiltMean_maximal order hn hu)

/-- Every fixed finite level is eventually below the critical cap. -/
theorem flooredEdgeRate_tendsto (order : RowOrder) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (s : ℝ) :
    Tendsto (fun T => flooredEdgeRate order (n T) T (u T * Real.log (Ncount 0 T)) s)
      atTop (𝓝 maximalDisplacement) :=
  flooredEdgeRate_tendsto_below_cap order hn hu (s := fun _ => s)
    ((passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s)

#print axioms flooredEdgeCDF_eq_of_pos
#print axioms flooredEdgeRate_error
#print axioms flooredEdgeRate_tendsto_below_cap
#print axioms flooredEdgeRate_tendsto

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
