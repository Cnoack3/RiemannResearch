/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width

set_option autoImplicit false

/-! # Low charge via width increase -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

/-- Per low signal the charge is the log alphabet size times
the increase in width, from adjoining the destination. -/
lemma charge_eq (a : Low Q E) :
    a.charge = Real.log Q.q * ((a.cell ⊔ Cell.seg a.dest).width - a.cell.width) := by
  rw [Cell.width_sup_seg_sub]
  simp only [charge, dest, real_inner_smul_left, axis_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
