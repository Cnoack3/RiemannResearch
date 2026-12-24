import RiemannResearch.Analysis.NativeWienerPassageCalibration
import RiemannResearch.Analysis.PassageRowCoupling

/-! # Identification of the native compact Wiener passage marginal -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

private def windowClock (t : ℝ) : ℝ := max (-1) (min 2 t)

private theorem windowClock_eq {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 2) :
    windowClock t = t := by
  simp only [windowClock, min_eq_right hu, max_eq_right hl]

/-- Anchor a row at the left edge and extend it by constants off the clock. -/
def anchoredWindowRow (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => w (windowClock t) - w (-1), by
    have hc : Continuous windowClock := by unfold windowClock; fun_prop
    exact (w.continuous.comp hc).sub continuous_const⟩

private theorem measurable_anchoredWindowRow : Measurable anchoredWindowRow :=
  (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).2 fun t =>
    (continuous_eval_const (windowClock t)).measurable.sub
      (continuous_eval_const (-1)).measurable

/-- The law of the anchored window depends only on the Brownian elapsed-time law. -/
theorem anchoredWindowRow_map_eq (W V : Measure C(ℝ, ℝ))
    (hW : IsBrownianReal (fun (r : ℝ≥0) (w : C(ℝ, ℝ)) =>
      w ((r : ℝ) - 1) - w (-1)) W)
    (hV : IsBrownianReal (fun (r : ℝ≥0) (w : C(ℝ, ℝ)) =>
      w ((r : ℝ) - 1) - w (-1)) V) :
    W.map anchoredWindowRow = V.map anchoredWindowRow := by
  let j : C(ℝ, ℝ) → ℝ → ℝ := fun w t => w t
  let e : C(ℝ, ℝ) → ℝ≥0 → ℝ := fun w r => w ((r : ℝ) - 1) - w (-1)
  let q : (ℝ≥0 → ℝ) → ℝ → ℝ := fun f t => f (windowClock t + 1).toNNReal
  have hj : Measurable j := measurable_pi_lambda _ fun t =>
    (continuous_eval_const t).measurable
  have he : Measurable e := measurable_pi_lambda _ fun r =>
    (continuous_eval_const ((r : ℝ) - 1)).measurable.sub
      (continuous_eval_const (-1)).measurable
  have hq : Measurable q := measurable_pi_lambda _ fun t =>
    measurable_pi_apply (windowClock t + 1).toNNReal
  have hcomp : j ∘ anchoredWindowRow = q ∘ e := by
    funext w t
    have hc : 0 ≤ windowClock t + 1 := by
      have h : (-1 : ℝ) ≤ windowClock t := le_max_left _ _
      linarith
    change w (windowClock t) - w (-1) =
      w (((windowClock t + 1).toNNReal : ℝ) - 1) - w (-1)
    rw [Real.coe_toNNReal _ hc, add_sub_cancel_right]
  have hjlaw (U : Measure C(ℝ, ℝ))
      (hU : IsBrownianReal (fun (r : ℝ≥0) (w : C(ℝ, ℝ)) =>
        w ((r : ℝ) - 1) - w (-1)) U) :
      (U.map anchoredWindowRow).map j = gaussianLimit.map q := by
    have hlaw : U.map e = gaussianLimit :=
      (hU.hasLaw_gaussianLimit he.aemeasurable).map_eq
    rw [Measure.map_map hj measurable_anchoredWindowRow, hcomp,
      ← Measure.map_map hq he, hlaw]
  have hσ : (inferInstance : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.comap j (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [ProbabilityTheory.ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change _ = MeasurableSpace.comap (fun (w : C(ℝ, ℝ)) t => w t) MeasurableSpace.pi
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
  apply Measure.ext
  intro s hs
  have hs' : @MeasurableSet _ (MeasurableSpace.comap j inferInstance) s := by
    rw [← hσ]
    exact hs
  obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  have h := congrArg (fun μ : Measure (ℝ → ℝ) => μ u)
    ((hjlaw W hW).trans (hjlaw V hV).symm)
  simpa only [Measure.map_apply hj hu] using h

private theorem field_eq_anchoredWindowRows (K : Set (ℝ × ℝ)) {n : ℕ}
    (hK : ∀ p : K, -1 ≤ RowCoupling.left n p.val.1 ∧
      RowCoupling.left n p.val.1 ≤ RowCoupling.right n p.val.2 ∧
      RowCoupling.right n p.val.2 ≤ 2) (w : RowCoupling.Rows n) :
    RowCoupling.field K w = RowCoupling.field K (fun i => anchoredWindowRow (w i)) := by
  apply RowCoupling.field_eq_of_increment_eq K _ _ hK
  intro i u z hu huz hz
  change (w i) z - (w i) u =
    ((w i) (windowClock z) - (w i) (-1)) - ((w i) (windowClock u) - (w i) (-1))
  rw [windowClock_eq (hu.trans huz) hz, windowClock_eq hu (huz.trans hz)]
  ring

/-- Exact compact passage marginal on the physical clock window. -/
theorem productPassageLaw_eq_of_anchoredBrownian (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] (n : ℕ)
    (hK : ∀ p : K, -1 ≤ RowCoupling.left n p.val.1 ∧
      RowCoupling.left n p.val.1 ≤ RowCoupling.right n p.val.2 ∧
      RowCoupling.right n p.val.2 ≤ 2)
    (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (r : ℝ≥0) (w : C(ℝ, ℝ)) =>
      w ((r : ℝ) - 1) - w (-1)) W) :
    productPassageLaw K W n = productPassageLaw K physicalWienerLaw n := by
  let a : RowCoupling.Rows n → RowCoupling.Rows n := fun w i => anchoredWindowRow (w i)
  have hrow := anchoredWindowRow_map_eq W physicalWienerLaw hW physicalWienerLaw_standard
  let V := physicalWienerLaw.map anchoredWindowRow
  let : IsProbabilityMeasure V :=
    Measure.isProbabilityMeasure_map measurable_anchoredWindowRow.aemeasurable
  have hm (U : Measure C(ℝ, ℝ)) [IsProbabilityMeasure U]
      (hh : U.map anchoredWindowRow = V) :
      MeasurePreserving a (Measure.pi (fun _ : Fin n => U)) (Measure.pi (fun _ : Fin n => V)) :=
    measurePreserving_pi (fun _ : Fin n => U) (fun _ : Fin n => V)
      (f := fun _ => anchoredWindowRow) fun _ => ⟨measurable_anchoredWindowRow, hh⟩
  have hfield := (continuous_passage_rows K n).measurable
  have hmap (U : Measure C(ℝ, ℝ)) [IsProbabilityMeasure U]
      (hh : U.map anchoredWindowRow = V) :
      (Measure.pi (fun _ : Fin n => U)).map (RowCoupling.field K) =
        (Measure.pi (fun _ : Fin n => V)).map (RowCoupling.field K) := by
    calc
      _ = (Measure.pi (fun _ : Fin n => U)).map (RowCoupling.field K ∘ a) :=
        Measure.map_congr (ae_of_all _ (field_eq_anchoredWindowRows K hK))
      _ = _ := by rw [← Measure.map_map hfield (hm U hh).measurable, (hm U hh).map_eq]
  apply Subtype.ext
  exact (hmap W hrow).trans (hmap physicalWienerLaw rfl).symm

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.productPassageLaw_eq_of_anchoredBrownian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productPassageLaw_eq_of_anchoredBrownian

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
