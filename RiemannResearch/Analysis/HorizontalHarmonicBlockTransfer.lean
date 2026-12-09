import RiemannResearch.Analysis.HarmonicCover
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# From individual frequency-block estimates to all circle harmonics

The block inputs are the nonmaximal estimates (5)–(7) of
`RiemannResearch/RH/HorizontalTransferExceptionalDimension.md`.
There is an ordered, zero-padded family at each scale. The estimate pays for
a single block by the sum of its weights, with a separate derivative bound.
The maximal square estimate and the exceptional set are constructed in Lean.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology BigOperators

namespace RiemannResearch.Analysis.HorizontalHarmonicCover
open HorizontalCellSquare

/-- Arithmetic estimates before maximizing over height prefixes. -/
structure BlockSquareInput (D : ℝ≥0) where
  row : ℕ → ℕ → ℝ → ℂ
  derivRow : ℕ → ℕ → ℝ → ℂ
  derivative : ∀ j i t, HasDerivAt (row j i) (derivRow j i t) t
  continuous_derivative : ∀ j i, Continuous (derivRow j i)
  depth : ℕ → ℕ
  columns : ℕ → ℕ
  grid_extent : ∀ᶠ T : ℝ in atTop,
    cutoff T 0 < gridEdge (radius (clock T)) (columns (clock T))
  weight : ℕ → ℕ → ℝ
  valueCost : ℕ → ℝ
  derivativeCost : ℕ → ℝ
  value_square : ∀ j a l, (∫ t in 0..gridEdge (radius j) (columns j),
    ‖blockSum (fun i => row j i t) a (2^l)‖^2) ≤ valueCost j * blockSum (weight j) a (2^l)
  derivative_square : ∀ j a l, (∫ t in 0..gridEdge (radius j) (columns j),
    ‖blockSum (fun i => derivRow j i t) a (2^l)‖^2) ≤
      derivativeCost j * blockSum (weight j) a (2^l)
  diagonal : ∀ d : ℝ, (D : ℝ) < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    ((depth j : ℝ)+1)^2 * (valueCost j + (radius j)^2 * derivativeCost j) *
      blockSum (weight j) 0 (2^(depth j)) ≤ C * ((2 : ℝ)^(d-1))^j
  edge : ℝ
  edge_nonneg : 0 ≤ edge
  remainder : ℝ → ℝ
  remainder_zero : Tendsto remainder atTop (𝓝 0)
  comparison : ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ cutoff T 0 →
    ∃ m ≤ 2^(depth (clock T)), signedError T u ≤
      edge * Real.exp ((1/2 - (1 - ActualZeroOrdinate.bellottiAbscissa T)) * |u| - Real.log T) +
        remainder T + 2 * ‖blockSum (fun i => row (clock T) i |u|) 0 m‖

/-- A common envelope for all real cutoffs follows from the binary prefix
inequality. The same radius weights the derivative in the cover and the energy. -/
noncomputable def dyadicSquare_of_blocks {D : ℝ≥0} (H : BlockSquareInput D) : DyadicSquareInput D := by
  classical
  have hc (j i : ℕ) : Continuous (H.row j i) :=
    continuous_iff_continuousAt.mpr fun t => (H.derivative j i t).continuousAt
  choose W hcont hnon hpoint hcost using fun j =>
    maximal_square_of_block_bounds (H.row j) (H.derivRow j) (hc j) (H.continuous_derivative j)
      (H.weight j) (H.valueCost j) (H.derivativeCost j) (radius j)
      (gridEdge (radius j) (H.columns j)) (H.depth j) (H.value_square j) (H.derivative_square j)
  refine { Prefix := fun j => {m : ℕ // m ≤ 2^(H.depth j)}
           f := fun j m t => blockSum (fun i => H.row j i t) 0 m.1
           df := fun j m t => blockSum (fun i => H.derivRow j i t) 0 m.1
           derivative := ?_, derivative_continuous := ?_, W := W, continuous_W := hcont
           nonneg_W := hnon, dominates := fun j m t => hpoint j m.1 m.2 t
           columns := H.columns, grid_extent := H.grid_extent, energy := ?_
           edge := H.edge, edge_nonneg := H.edge_nonneg, remainder := H.remainder
           remainder_zero := H.remainder_zero, comparison := ?_ }
  · intro j m t
    exact HasDerivAt.fun_sum (u := Finset.range m.1) (fun i _ => H.derivative j (0+i) t)
  · intro j m
    exact continuous_finsetSum (Finset.range m.1) (fun i _ => H.continuous_derivative j (0+i))
  · intro d hd
    obtain ⟨C,hC,h⟩ := H.diagonal d hd
    exact ⟨C,hC,h.mono fun j hj => (hcost j).trans hj⟩
  · filter_upwards [H.comparison] with T ht u hu
    obtain ⟨m,hm,h⟩ := ht u hu
    exact ⟨⟨m,hm⟩,h⟩

/-- All harmonics through the moving horizontal cutoff at the sharp exceptional
dimension from the six chosen density exponents. The arithmetic hypotheses do
not mention a set of scales, harmonic sampling, or a maximal square estimate. -/
theorem all_harmonics_of_block_bounds (H : BlockSquareInput (32447 / 56947)) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((32447/56947 : ℝ≥0) : ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E → ∀ g : ℝ → ℝ, Tendsto g atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
        |2*Real.pi*(k:ℝ)*α| ≤ cutoff T (g T) →
          signedError T (2*Real.pi*(k:ℝ)*α) < ε :=
  all_harmonics_of_dyadicSquare (dyadicSquare_of_blocks H)

/-- info: 'RiemannResearch.Analysis.HorizontalHarmonicCover.all_harmonics_of_block_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_harmonics_of_block_bounds

end RiemannResearch.Analysis.HorizontalHarmonicCover
