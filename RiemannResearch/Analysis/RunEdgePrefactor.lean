import RiemannResearch.Analysis.RunEdgeSurvivors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prefactor at a continuity point of the passage limit

The tilted CDF multiplied by Z/N is eventually the empirical marked CDF,
simultaneously for all tilts. The ordinary limit at neighboring levels and
continuity transfer this empirical CDF. For a positive limit the centered
negative logarithm also converges. Neither asymptotic requires the tilt
to have a sign or a growth rate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate GUEHermite.SoftEdge

private theorem adjacent_levels {s : ℝ} {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 s, p x) :
    (∃ r, r < s ∧ p r) ∧ (∃ r, s < r ∧ p r) := by
  have hm : {x | p x} ∈ 𝓝 s := hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨⟨s - δ/2,by linarith,hball ?_⟩,⟨s + δ/2,by linarith,hball ?_⟩⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- Only ordinary convergence in a neighborhood of s is needed. -/
theorem markedEdgeCDF_tendsto {F : ℝ → ℝ} {s : ℝ} (hF : ContinuousAt F s)
    (hbase : ∀ᶠ r : ℝ in 𝓝 s, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r))) :
    Tendsto (fun T => markedEdgeCDF T s) atTop (𝓝 (F s)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,ha',h₀⟩ := (adjacent_levels
      ((hF.tendsto.eventually_const_lt ha).and hbase)).1
    have hlim := h₀.sub exceptional_fraction
    rw [sub_zero] at hlim
    filter_upwards [eventually_markedEdgeCDF_bounds,
      fieldBudget_tendsto.eventually_le_const (sub_pos.mpr hr),
      hlim.eventually_const_lt ha'] with T h hδ hlo
    exact hlo.trans_le (sub_le_iff_le_add.mpr (h r s (by linarith only [hδ])).1)
  · intro b hb
    obtain ⟨r,hr,hb',h₀⟩ := (adjacent_levels
      ((hF.tendsto.eventually_lt_const hb).and hbase)).2
    have hlim := h₀.add exceptional_fraction
    rw [add_zero] at hlim
    filter_upwards [eventually_markedEdgeCDF_bounds,
      fieldBudget_tendsto.eventually_le_const (sub_pos.mpr hr),
      hlim.eventually_lt_const hb'] with T h hδ hhi
    exact (h s r (by linarith only [hδ])).2.trans_lt hhi

/-- The same finite identity holds for all tilts and all levels below the cap. -/
theorem tiltedOriginCDF_prefactor_eq {T s : ℝ} (hn : 0 < rows T)
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold (rows T) 0) (τ : ℝ) :
    edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
      tiltedOriginCDF .decreasing (rows T) T τ s = markedEdgeCDF T s := by
  obtain ⟨i⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  have hZ : 0 < edgePartition .decreasing (rows T) T τ :=
    (Real.exp_pos _).trans_le (edgePartition_ge_weight .decreasing (rows T) τ i.1.2)
  rw [tiltedOriginCDF_eq .decreasing hn T τ hs,markedEdgeCDF,copyCDF,div_mul_eq_mul_div,
    mul_comm (edgePartition .decreasing (rows T) T τ),div_mul_cancel₀ _ hZ.ne']

theorem tiltedOriginCDF_prefactor_tendsto (τ : ℝ → ℝ) {F : ℝ → ℝ} {s : ℝ}
    (hF : ContinuousAt F s)
    (hbase : ∀ᶠ r : ℝ in 𝓝 s, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r))) :
    Tendsto (fun T => edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ) *
      tiltedOriginCDF .decreasing (rows T) T (τ T) s) atTop (𝓝 (F s)) := by
  have hn := cubic_schedule_limits.rows_atTop
  apply (markedEdgeCDF_tendsto hF hbase).congr'
  filter_upwards [hn.eventually_gt_atTop 0,eventually_count_pos,
    (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s] with T hi hN hs
  exact (tiltedOriginCDF_prefactor_eq hi hN hs (τ T)).symm

theorem tiltedOriginCDF_centered_log_tendsto (τ : ℝ → ℝ) {F : ℝ → ℝ} {s : ℝ}
    (hF : ContinuousAt F s) (hp : 0 < F s)
    (hbase : ∀ᶠ r : ℝ in 𝓝 s, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r))) :
    Tendsto (fun T => -Real.log (tiltedOriginCDF .decreasing (rows T) T (τ T) s) -
      Real.log (edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ)))
      atTop (𝓝 (-Real.log (F s))) := by
  have hlim := tiltedOriginCDF_prefactor_tendsto τ hF hbase
  apply (hlim.log hp.ne').neg.congr'
  filter_upwards [hlim.eventually_const_lt hp] with T hT
  let A := edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ)
  let B := tiltedOriginCDF .decreasing (rows T) T (τ T) s
  change 0 < A * B at hT
  change -Real.log (A * B) = -Real.log B - Real.log A
  rw [Real.log_mul (left_ne_zero_of_mul hT.ne') (right_ne_zero_of_mul hT.ne')]
  ring

/-- Airy specialization. Ordinary convergence and continuity are premises. -/
theorem tiltedOriginCDF_airy_prefactor (τ : ℝ → ℝ) {s : ℝ}
    (hF : ContinuousAt airyFredholm s)
    (hbase : ∀ r : ℝ, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (airyFredholm r))) :
    Tendsto (fun T => edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ) *
      tiltedOriginCDF .decreasing (rows T) T (τ T) s) atTop (𝓝 (airyFredholm s)) :=
  tiltedOriginCDF_prefactor_tendsto τ hF (Eventually.of_forall hbase)

#print axioms markedEdgeCDF_tendsto
#print axioms tiltedOriginCDF_prefactor_eq
#print axioms tiltedOriginCDF_prefactor_tendsto
#print axioms tiltedOriginCDF_centered_log_tendsto
#print axioms tiltedOriginCDF_airy_prefactor

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
