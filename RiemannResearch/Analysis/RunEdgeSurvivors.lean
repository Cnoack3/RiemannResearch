import RiemannResearch.Analysis.RunEdgeRate
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.Linarith

/-!
# Survivors at a slightly larger marked level

On the cubic schedule the ordinary and marked scores differ by at most
fieldBudget outside a set of relative size tending to zero. Consequently
an ordinary CDF bounded away from zero at r supplies a surviving marked
copy at every fixed s > r. No lower bound for the proportion of zeros
exactly on the critical line is required.

The last theorem uses a positive ordinary Airy limit at r as an explicit
input. The earlier transfer estimates are unconditional.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate GUEHermite.SoftEdge

/-- The marked scores before any reweighting of the occurrence labels. -/
def markedEdgeCDF (T s : ℝ) : ℝ :=
  copyCDF T (fun i => markedOriginScore .decreasing (rows T) i.1.1) s

theorem eventually_markedOriginScore_close :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, |z.re - 1 / 2| ≤ markCut T →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ fieldBudget T := by
  let K : Set (ℝ × ℝ) := {(0,0)}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  let p : K := ⟨(0,0),by simp [K]⟩
  filter_upwards [good_field_bound K .decreasing] with T h z hz
  have hd := (ContinuousMap.dist_apply_le_dist
    (f := observation K .pareto .decreasing T z)
    (g := observation K .orbit .decreasing T z) p).trans (h z hz .pareto .orbit)
  rw [observation_orbit,Real.dist_eq] at hd
  exact hd

/-- Transport the actual occurrence CDF outside any horizontal exceptional set. -/
theorem copyCDF_le_add_strictTail (T cut r s : ℝ) (f g : Copies T → ℝ)
    (hg : ∀ i : Copies T, |i.1.1.re - 1 / 2| ≤ cut → f i ≤ r → g i ≤ s) :
    copyCDF T f r ≤ copyCDF T g s + strictTail T (cut) / (Ncount 0 T : ℝ) := by
  rw [copyCDF,copyCDF,strictTail_eq_realSum,realSum_eq_copies,← add_div,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : |i.1.1.re - 1 / 2| ≤ cut
  · rw [if_neg (not_lt.mpr h),add_zero]
    by_cases hf : f i ≤ r
    · simp [hf,hg i h hf]
    · rw [if_neg hf]
      split <;> norm_num
  · rw [if_pos (lt_of_not_ge h)]
    split_ifs <;> norm_num

/-- One exceptional set and one horizontal tolerance work for all levels
simultaneously. Both errors vanish on the actual cubic schedule. -/
theorem eventually_markedEdgeCDF_bounds :
    ∀ᶠ T : ℝ in atTop, ∀ r s : ℝ, r + fieldBudget T ≤ s →
      occurrenceCDF T r ≤ markedEdgeCDF T s + strictTail T (markCut T) / (Ncount 0 T : ℝ) ∧
      markedEdgeCDF T r ≤ occurrenceCDF T s + strictTail T (markCut T) / (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_markedOriginScore_close] with T h r s hrs
  unfold occurrenceCDF markedEdgeCDF
  constructor
  · apply copyCDF_le_add_strictTail
    intro i hi hf
    change originScore T i.1.1.im ≤ r at hf
    change markedOriginScore .decreasing (rows T) i.1.1 ≤ s
    linarith only [hf,hrs,(abs_le.mp (h i.1.1 hi)).2]
  · apply copyCDF_le_add_strictTail
    intro i hi hf
    change markedOriginScore .decreasing (rows T) i.1.1 ≤ r at hf
    change originScore T i.1.1.im ≤ s
    linarith only [hf,hrs,(abs_le.mp (h i.1.1 hi)).1]

theorem eventually_markedEdgeCDF_pos {r s c : ℝ} (hrs : r < s) (hc : 0 < c)
    (hbase : ∀ᶠ T : ℝ in atTop, c ≤ occurrenceCDF T r) :
    ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T s := by
  filter_upwards [eventually_markedEdgeCDF_bounds,hbase,
    fieldBudget_tendsto.eventually_le_const (sub_pos.mpr hrs),
    exceptional_fraction.eventually_lt_const hc] with T hb hT hd he
  have hl := (hb r s (by linarith only [hd])).1
  linarith only [hl,hT,he]

/-- Each marked survivor carries a positive weight at every finite tilt. -/
theorem eventually_tiltedOriginCDF_pos_of_survivors {r s c : ℝ}
    (hrs : r < s) (hc : 0 < c) (hbase : ∀ᶠ T : ℝ in atTop, c ≤ occurrenceCDF T r) :
    ∀ᶠ T : ℝ in atTop, ∀ τ : ℝ, 0 < tiltedOriginCDF .decreasing (rows T) T τ s := by
  have hn := cubic_schedule_limits.rows_atTop
  filter_upwards [eventually_markedEdgeCDF_pos hrs hc hbase,hn.eventually_gt_atTop 0,
    (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s,eventually_count_pos]
    with T hp hi hs hN τ
  have hN' : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  rw [markedEdgeCDF,copyCDF,lt_div_iff₀ hN',zero_mul] at hp
  rw [tiltedOriginCDF_eq .decreasing hi T τ hs]
  obtain ⟨i⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  exact div_pos hp ((Real.exp_pos _).trans_le
    (edgePartition_ge_weight .decreasing (rows T) τ i.1.2))

/-- An ordinary lower bound at a smaller level removes the floor entirely. -/
theorem tiltedOriginCDF_rate_of_survivors {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {r s c : ℝ} (hrs : r < s) (hc : 0 < c)
    (hbase : ∀ᶠ T : ℝ in atTop, c ≤ occurrenceCDF T r) :
    Tendsto (fun T => -Real.log (tiltedOriginCDF .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) s) / (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 maximalDisplacement) := by
  have hn := cubic_schedule_limits.rows_atTop
  apply (flooredEdgeRate_tendsto .decreasing hn hu s).congr'
  filter_upwards [hn.eventually_gt_atTop 0,
    (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s,
    eventually_tiltedOriginCDF_pos_of_survivors hrs hc hbase] with T hi hs hp
  rw [flooredEdgeRate,
    flooredEdgeCDF_eq_of_pos .decreasing hi hs (hp (u T * Real.log (Ncount 0 T)))]

/-- Only one positive ordinary Airy limit is assumed. The level s can be
arbitrarily close to r from above. No marked limit is a premise. -/
theorem tiltedOriginCDF_rate_of_airy {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {r s : ℝ} (hrs : r < s) (hp : 0 < airyFredholm r)
    (hbase : Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (airyFredholm r))) :
    Tendsto (fun T => -Real.log (tiltedOriginCDF .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) s) / (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 maximalDisplacement) :=
  tiltedOriginCDF_rate_of_survivors hu hrs (half_pos hp)
    ((hbase.eventually_const_lt (half_lt_self hp)).mono (fun _ h => h.le))

#print axioms eventually_markedEdgeCDF_bounds
#print axioms eventually_tiltedOriginCDF_pos_of_survivors
#print axioms tiltedOriginCDF_rate_of_airy

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
