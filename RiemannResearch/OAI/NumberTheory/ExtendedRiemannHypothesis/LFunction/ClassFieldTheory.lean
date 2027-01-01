/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Existence
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev

set_option autoImplicit false

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
public theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
