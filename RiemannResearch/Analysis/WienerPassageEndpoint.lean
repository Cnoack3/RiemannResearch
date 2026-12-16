import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.FinitePassageConcatenation
import RiemannResearch.Analysis.BrownianPassageBridgeTail
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous endpoint obstruction to low finite Brownian passages

A comparison schedule can spend the entire time on any one of the rows.
Consequently a negative upper barrier on the maximum forces all endpoints
to be negative. Optimize the Gaussian exponential bound before taking the
independent product. This uses the actual finite stack, with no matrix law.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

theorem endpoint_le {r i : ℕ} (hi : i < r) {t : ℝ} (ht : 0 ≤ t) (ω : Stack) :
    ω i t.toNNReal - ω i 0 ≤ block 0 r 0 t ω := by
  let u (j : ℕ) : ℝ := if j ≤ i then 0 else t
  have hu : Schedule r 0 t u := by
    refine ⟨by simp [u],by simp [u,not_le.mpr hi],?_⟩
    intro j k hjk _
    unfold u
    split_ifs <;> first | exact le_rfl | exact ht | omega
  have h := schedule_le (afterRows (rows ω) 0) (fun j => rows_cont ω _) (by omega) hu
  rw [reward,Finset.sum_eq_single i] at h
  · simpa only [block,u,afterRows,rows,zero_add,if_pos le_rfl,if_neg
      (show ¬ i + 1 ≤ i by omega),Real.toNNReal_zero] using h
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj | hj
    · simp [u,hj.le, show j + 1 ≤ i by omega]
    · simp [u,not_le.mpr hj,show ¬ j + 1 ≤ i by omega]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr hi))

theorem row_tail (i : ℕ) {t : ℝ≥0} {u L : ℝ}
    (ht : (t : ℝ) ≤ L) (hL : 0 < L) (hu : 0 ≤ u) :
    law.real {ω | u ≤ -(ω i t - ω i 0)} ≤ Real.exp (-(u ^ 2) / (2 * L)) := by
  let X (ω : Stack) := -(ω i t - ω i 0)
  have h : HasLaw X (gaussianReal 0 t) law := by
    have he := ((brownian_row i).shift 0).neg.hasLaw_eval t
    simp only [Pi.neg_apply,zero_add] at he
    exact he
  let η := u / L
  have him : Integrable (fun x : ℝ => Real.exp (η * x)) (law.map X) := by
    rw [h.map_eq]
    exact integrable_exp_mul_gaussianReal _
  have hi : Integrable (fun ω => Real.exp (η * X ω)) law :=
    (integrable_map_measure (by fun_prop) h.aemeasurable).mp him
  have hb := measure_ge_le_exp_mul_mgf (μ := law) (X := X) u (show 0 ≤ η by
    unfold η; positivity) hi
  rw [mgf_gaussianReal h.map_eq η,← Real.exp_add] at hb
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  simp only [zero_mul,zero_add]
  have hd := mul_le_mul_of_nonneg_right ht (sq_nonneg η)
  have he : -(u ^ 2) / (2 * L) = -η * u + L * η ^ 2 / 2 := by
    unfold η
    field_simp
    <;> ring
  rw [he]
  linarith

theorem stack_tail {r : ℕ} {t u L : ℝ} (ht : 0 ≤ t) (ht' : t ≤ L) (hL : 0 < L)
    (hu : 0 ≤ u) :
    law.real {ω | block 0 r 0 t ω ≤ -u} ≤ Real.exp (-(r : ℝ) * u ^ 2 / (2 * L)) := by
  let F : Set Row := {w | u ≤ -(w t.toNNReal - w 0)}
  have hm : MeasurableSet F := measurableSet_le measurable_const
    (((continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable).neg)
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp iid_rows (Finset.range r)
    (sets := fun _ => F) (fun _ _ => hm)
  refine le_trans (b := law.real (⋂ j ∈ Finset.range r, (fun ω : Stack => ω j) ⁻¹' F))
    (measureReal_mono ?_) ?_
  · intro ω hw
    refine mem_iInter₂.mpr fun i hi => ?_
    exact le_neg.mpr ((endpoint_le (Finset.mem_range.mp hi) ht ω).trans hw)
  · rw [Measure.real,he,ENNReal.toReal_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.range r, Real.exp (-(u ^ 2) / (2 * L)) :=
        Finset.prod_le_prod (by intros; exact ENNReal.toReal_nonneg) (fun i _ =>
          row_tail i (t := t.toNNReal) (by rwa [Real.coe_toNNReal _ ht]) hL hu)
      _ = _ := by
        rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
        congr 1
        ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.endpoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_le
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.row_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_tail
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.stack_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stack_tail

end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
