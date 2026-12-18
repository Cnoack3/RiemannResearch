import RiemannResearch.Analysis.ActualConsecutiveModerateGaps
import RiemannResearch.Analysis.AdaptiveChronologicalHaar
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Ring

/-!
# Simultaneous inverse prime powers at adaptively selected zeta zeros

Source: RH edition, consecutive prime phases, p. i. We allow a countable
family of offsets chosen separately at each starting rank inside a window
of width o(log T). A single Haar sample drives all the limiting rows.
This law for fixed prime coordinates differs from a microscopic gap law.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators BoundedContinuousFunction ComplexConjugate
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactGaugeOrbitLaw ZeroOrdinate
local instance inverseRankTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance inverseRankTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩

def radial (z : PrimeTorus) (p : Nat.Primes) : ℂ :=
  (Real.exp (-Real.log (p : ℕ) / 2) : ℂ) * conj (z p : ℂ)

theorem continuous_radial : Continuous radial := by
  refine continuous_pi fun p => ?_
  exact continuous_const.mul (continuous_star.comp
    (continuous_subtype_val.comp (continuous_apply p)))

def inversePower (ρ : ℂ) (p : Nat.Primes) : ℂ :=
  Complex.exp ((-Real.log (p : ℕ) : ℝ) * ρ)

theorem inversePower_line {ρ : ℂ} (h : ρ.re = 1 / 2) :
    inversePower ρ = radial (phasePoint ρ.im) := by
  funext p
  let u := Real.log (p : ℕ)
  have hu : Complex.exp (((-u : ℝ) : ℂ) * (ρ - 1 / 2)) = phase (-u) ρ.im := by
    rw [exp_centered_eq]; simp [h]
  have he : (phasePoint ρ.im p : ℂ) = phase u ρ.im := by
    simp only [phasePoint, Circle.coe_exp, phase, u]
  rw [inversePower, radial, he, ← show star (phase u ρ.im) = conj (phase u ρ.im) from rfl,
    ← phase_neg, ← hu, Complex.ofReal_exp, ← Complex.exp_add]
  unfold u
  congr 1
  push_cast
  ring

def rankedRoot (T : ℝ) (j : ℕ) : ℂ :=
  if hj : j < Ncount 0 T then (orderedCopies T ⟨j,hj⟩).1.1 else 0

theorem inversePower_rank (rh : RiemannHypothesis) (T : ℝ) {j : ℕ}
    (hj : j < Ncount 0 T) :
    inversePower (rankedRoot T j) = radial (phasePoint (cutoffOrdinate T j)) := by
  rw [rankedRoot, dif_pos hj, inversePower_line
    (RH_implies_on_line rh (mem_cutoff.mp (orderedCopies T ⟨j,hj⟩).1.2).1)]
  rw [← orderedCopy_ordinate T ⟨j,hj⟩]
  rfl

/-- Any continuous test is allowed. Its restriction to the product of
the prime circles of the specified radii is automatically bounded. -/
theorem adaptive_inverse_limit {ι : Type} [Countable ι] (rh : RiemannHypothesis)
    (ell : ℝ → ℕ) (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0))
    (pick : ℝ → ℕ → ι → ℕ) (hp : ∀ T j i, pick T j i ≤ ell T)
    (F : C(ι → Nat.Primes → ℂ, ℂ)) :
    Tendsto (fun T => ((Ncount 0 T - ell T : ℕ) : ℝ)⁻¹ •
      ∑ j ∈ Finset.range (Ncount 0 T - ell T),
        F (fun i => inversePower (rankedRoot T (j + pick T j i))))
      atTop (𝓝 (∫ z, F (fun _ : ι => radial z) ∂primeHaar)) := by
  let G : C(ι → PrimeTorus, ℂ) :=
    ⟨fun z => F (fun i => radial (z i)),
      F.continuous.comp (continuous_pi fun i => continuous_radial.comp (continuous_apply i))⟩
  let B := ContinuousMap.equivBoundedOfCompact (ι → PrimeTorus) ℂ G
  let f : (ℝ × (ι → PrimeTorus)) →ᵇ ℂ :=
    ⟨⟨fun x => B x.2, B.continuous.comp continuous_snd⟩, by
      obtain ⟨C, hc⟩ := B.map_bounded'
      exact ⟨C, fun x y => hc x.2 y.2⟩⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_adaptiveRankLaw ell h pick hp) f
  unfold markedDiagonal at ht
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (show Continuous (fun z : PrimeTorus => ((1/2:ℝ), fun _ : ι => z)) from
      continuous_const.prodMk (continuous_pi fun _ => continuous_id)).measurable.aemeasurable
    f.continuous.aestronglyMeasurable] at ht
  apply ht.congr'
  filter_upwards [valid_eventually ell (validFraction_tendsto ell h)] with T hn
  unfold adaptiveRankLaw
  rw [integral_rankLaw hn]
  refine congrArg (fun z : ℂ => ((Ncount 0 T - ell T : ℕ) : ℝ)⁻¹ • z)
    (Finset.sum_congr rfl ?_)
  intro j hj
  change F (fun i => radial (phasePoint (cutoffOrdinate T (j + pick T j i)))) = _
  refine congrArg F (funext fun i => ?_)
  have hj' := Finset.mem_range.mp hj
  have hi := hp T j i
  exact (inversePower_rank rh T (j := j + pick T j i) (by omega)).symm

/-- info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.adaptive_inverse_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_inverse_limit

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
