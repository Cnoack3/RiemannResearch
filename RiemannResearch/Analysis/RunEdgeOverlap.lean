import RiemannResearch.Analysis.RunEdgeRate
import Mathlib.Tactic.Linarith

/-!
# Removing the one-occurrence floor at an Airy level

A positive share of critical-line copies and an ordinary CDF larger
than the complementary share force an overlap. A critical copy in this
overlap keeps its ordinary score on the marked array and contributes
positive mass at every finite tilt. Both the critical-line share and the
ordinary Airy limit are explicit hypotheses of the rate theorem.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate GUEHermite.SoftEdge

def edgeLineFraction (T : ℝ) : ℝ :=
  (∑ i : Copies T, if i.1.1.re = 1 / 2 then (1 : ℝ) else 0) / (Ncount 0 T : ℝ)

/-- The two counts use the very same occurrence labels, including multiplicity. -/
theorem critical_survivor_of_overlap {T s : ℝ} (hN : 0 < Ncount 0 T)
    (h : 1 - edgeLineFraction T < occurrenceCDF T s) :
    ∃ i : Copies T, i.1.1.re = 1 / 2 ∧ originScore T i.1.1.im ≤ s := by
  by_contra! hall
  have hN' : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  have hle : edgeLineFraction T + occurrenceCDF T s ≤ 1 := by
    rw [edgeLineFraction,occurrenceCDF,copyCDF,← add_div,div_le_iff₀ hN',one_mul,
      ← Finset.sum_add_distrib,← edge_copy_sum_one T]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.1.1.re = 1 / 2
    · simp [hi,not_le.mpr (hall i hi)]
    · rw [if_neg hi,zero_add]
      split <;> norm_num
  linarith only [h,hle]

theorem markedOriginScore_on_line (T : ℝ) {z : ℂ} (hz : z.re = 1 / 2) :
    markedOriginScore .decreasing (rows T) z = originScore T z.im := by
  rw [markedOriginScore,hz,sub_self,originScore,← field_orbit .decreasing (rows T) (mesh T) 0]
  have hr (j : ℕ) : row .pareto (mesh T) 0 z.im j = row .orbit (mesh T) 0 z.im j := by
    funext t
    simp only [row,step,View.amplitude,zero_mul,Real.cosh_zero,one_mul]
  change field .pareto .decreasing (rows T) (mesh T) 0 z.im 0 0 = _
  simp only [field,hr]

private theorem positive_weighted_event {ι : Type*} [Fintype ι] (f w : ι → ℝ)
    (hw : ∀ i, 0 < w i) {s : ℝ} {i : ι} (hi : f i ≤ s) :
    0 < ∑ j, if f j ≤ s then w j else 0 := by
  classical
  let g := fun j => if f j ≤ s then w j else 0
  have hg (j : ι) : 0 ≤ g j := by
    unfold g
    split
    · exact (hw j).le
    · exact le_rfl
  have he : g i = w i := if_pos hi
  exact ((hw i).trans_eq he.symm).trans_le
    (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ i))

/-- The overlap works simultaneously for every tilt, with no cap condition. -/
theorem tiltedOriginCDF_pos_of_overlap {T s : ℝ} (hN : 0 < Ncount 0 T)
    (h : 1 - edgeLineFraction T < occurrenceCDF T s) (τ : ℝ) :
    0 < tiltedOriginCDF .decreasing (rows T) T τ s := by
  obtain ⟨i,hi,hs⟩ := critical_survivor_of_overlap hN h
  have hm : markedOriginScore .decreasing (rows T) i.1.1 ≤ s :=
    (markedOriginScore_on_line T hi).trans_le hs
  unfold tiltedOriginCDF
  apply div_pos
  · exact positive_weighted_event
      (fun j : Copies T => markedOriginScore .decreasing (rows T) j.1.1)
      (fun j => Real.exp (τ * passageDisplacement .decreasing (rows T) j.1.1))
      (fun _ => Real.exp_pos _) (i := i) hm
  · exact (Real.exp_pos _).trans_le (edgePartition_ge_weight .decreasing (rows T) τ i.1.2)

theorem eventually_tiltedOriginCDF_pos_of_airy {s c : ℝ}
    (hline : ∀ᶠ T : ℝ in atTop, c ≤ edgeLineFraction T)
    (hlevel : 1 - c < airyFredholm s)
    (hbase : Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s))) :
    ∀ᶠ T : ℝ in atTop, ∀ τ : ℝ, 0 < tiltedOriginCDF .decreasing (rows T) T τ s := by
  filter_upwards [eventually_count_pos,hline,hbase.eventually_const_lt hlevel] with T hN hc hs
  exact tiltedOriginCDF_pos_of_overlap hN ((sub_le_sub_left hc 1).trans_lt hs)

/-- The unfloored rate recovers the full extremal displacement. The ordinary
Airy limit alone is not a claim about stability under exponential tilting. -/
theorem tiltedOriginCDF_rate_of_airy_overlap {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s c : ℝ} (hline : ∀ᶠ T : ℝ in atTop, c ≤ edgeLineFraction T)
    (hlevel : 1 - c < airyFredholm s)
    (hbase : Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s))) :
    Tendsto (fun T => -Real.log (tiltedOriginCDF .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) s) / (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 maximalDisplacement) := by
  have hn := cubic_schedule_limits.rows_atTop
  apply (flooredEdgeRate_tendsto .decreasing hn hu s).congr'
  filter_upwards [hn.eventually_gt_atTop 0,
    (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s,
    eventually_tiltedOriginCDF_pos_of_airy hline hlevel hbase] with T hi hs hp
  rw [flooredEdgeRate,
    flooredEdgeCDF_eq_of_pos .decreasing hi hs (hp (u T * Real.log (Ncount 0 T)))]

#print axioms critical_survivor_of_overlap
#print axioms tiltedOriginCDF_pos_of_overlap
#print axioms tiltedOriginCDF_rate_of_airy_overlap

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
