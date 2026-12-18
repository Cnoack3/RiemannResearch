import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OccurrenceCollisionWeightedEnergy
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform finite-mode tests and compression of the observed zeros

Sources: RH editions of the tent, sparse Mellin Gram, modular, marked
and multiplicity inversion papers, p. i. The finite-mode estimate is
unconditional because the internal fixed-frequency limit is unconditional.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open GeneralFrequencyFMZ ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- No invariance of the weight is needed on the line. -/
theorem marked_collapse {T : ℝ} (h : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) (u : ℝ) (w : ℂ → ℂ) :
    weightedLandauSum T u w = weightedOrdinateSum T u w ∧
    weightedCoshCorrection T u w = 0 := by
  constructor
  · unfold weightedLandauSum weightedOrdinateSum sum
    exact Finset.sum_congr rfl fun ρ hρ => by
      dsimp only
      rw [exp_centered_eq, h _ hρ]
      simp
  · unfold weightedCoshCorrection sum
    exact Finset.sum_eq_zero fun ρ hρ => by simp [h _ hρ]

/-- The coefficients may depend on height, positions and on all observed
zeros. The frequencies and the finite index set are fixed. -/
theorem finite_mode_bound {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ I, u i ≠ 0) :
    ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ a : ι → ℂ, (∀ i ∈ I, ‖a i‖ ≤ δ) →
    ‖∑ i ∈ I, a i * (ordinateSum T (u i) / (T : ℂ))‖ ≤
      δ * ∑ i ∈ I, (‖mainMode (u i)‖ + 1) := by
  have he : ∀ᶠ T : ℝ in atTop, ∀ i ∈ I,
      ‖ordinateMode T (u i)‖ ≤ ‖mainMode (u i)‖ + 1 := by
    apply (eventually_all_finset I).mpr
    intro i _
    exact ((ordinateMode_limit (u i)).norm.eventually_lt_const (by linarith :
      ‖mainMode (u i)‖ < ‖mainMode (u i)‖ + 1)).mono fun _ hx => hx.le
  filter_upwards [he] with T hT δ hd a ha
  rw [Finset.mul_sum]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hh := hT i hi
  rw [ordinateMode_eq, if_neg (hu i hi), sub_zero] at hh
  rw [norm_mul]
  exact mul_le_mul (ha i hi) hh (norm_nonneg _) hd

/-- Entrywise complex Gram compression. The feature dimension need not
be fixed as the cutoff grows. -/
theorem gram_entry (T : ℝ) (v w : ℝ → ℂ) :
    (∑ i : Copies T, v (copyOrdinate T i) * conj (w (copyOrdinate T i))) =
    ∑ x ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T x : ℂ) * (v x * conj (w x)) := by
  classical
  have hm : ∀ i ∈ (Finset.univ : Finset (Copies T)),
      copyOrdinate T i ∈ actualOrdinateSupport T :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hs := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Copies T))) (t := actualOrdinateSupport T)
    (g := copyOrdinate T) hm (fun x => v x * conj (w x))
  simpa only [Finset.sum_const, nsmul_eq_mul, actualOrdinateMultiplicity,
    ordinateMultiplicity] using hs.symm

/-- Inversion from an arbitrary normalized kernel with a pointwise
off-centre error. All copies are kept, including at the evaluation site. -/
theorem kernel_inversion (T y : ℝ) (K : ℝ → ℂ) (E : ℝ → ℝ) (h0 : K 0 = 1)
    (he : ∀ d, d ≠ 0 → ‖K d‖ ≤ E d) :
    ‖(∑ i : Copies T, K (copyOrdinate T i - y)) - (actualOrdinateMultiplicity T y : ℂ)‖ ≤
      ∑ i : Copies T, if copyOrdinate T i = y then 0 else E (copyOrdinate T i - y) := by
  classical
  have hc : (actualOrdinateMultiplicity T y : ℂ) =
      ∑ i : Copies T, if copyOrdinate T i = y then (1 : ℂ) else 0 := by
    simp only [actualOrdinateMultiplicity, ordinateMultiplicity, Finset.sum_boole]
  rw [hc, ← Finset.sum_sub_distrib]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases hy : copyOrdinate T i = y
  · simp [hy, h0]
  · simpa only [if_neg hy, sub_zero] using he _ (sub_ne_zero.mpr hy)


/-- Transfer from finite Fourier sums to a fixed test. Each accuracy may
use a different number of frequencies and a different height threshold.
No uniform convergence over those frequencies is required. -/
theorem signed_limit_of_approx (M : ℝ → ℂ) (m : ℂ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (u : Fin k → ℝ) (a : Fin k → ℂ),
      ‖(∑ i, a i * mainMode (u i)) - m‖ ≤ ε ∧
      ∀ᶠ T : ℝ in atTop, ‖M T - ∑ i, a i * ordinateMode T (u i)‖ ≤ ε) :
    Tendsto M atTop (𝓝 m) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k, u, a, hm, ht⟩ := ha (ε / 3) (by positivity)
  have h : Tendsto (fun T => ∑ i, a i * ordinateMode T (u i)) atTop
      (𝓝 (∑ i, a i * mainMode (u i))) :=
    tendsto_finsetSum _ (fun i _ => (ordinateMode_limit (u i)).const_mul (a i))
  filter_upwards [ht, Metric.tendsto_nhds.mp h (ε / 3) (by positivity)] with T hT hP
  rw [← dist_eq_norm] at hm hT
  let S := ∑ i, a i * ordinateMode T (u i)
  let s := ∑ i, a i * mainMode (u i)
  have h₁ := dist_triangle (M T) S m
  have h₂ := dist_triangle S s m
  change dist (M T) S ≤ ε / 3 at hT
  change dist S s < ε / 3 at hP
  change dist s m ≤ ε / 3 at hm
  linarith

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.finite_mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_mode_bound

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.gram_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram_entry

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.kernel_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_inversion

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.marked_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_collapse

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.signed_limit_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_limit_of_approx

end RiemannResearch.Analysis.ActualZeroOrdinate
