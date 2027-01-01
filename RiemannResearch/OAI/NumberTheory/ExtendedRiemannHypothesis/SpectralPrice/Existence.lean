/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.StrictComparison

set_option autoImplicit false

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

attribute [local instance] priceHull labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  joint := jointConvexity
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis
