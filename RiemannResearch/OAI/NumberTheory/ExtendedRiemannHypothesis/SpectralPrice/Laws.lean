/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Patch
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Space
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Placement
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Comparison
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Normalization

set_option autoImplicit false

/-!
# Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

attribute [scoped instance] canon world placements cloning widthScale spectral

end SpectralPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
