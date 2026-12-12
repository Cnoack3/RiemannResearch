import RiemannResearch.Analysis.PrimeOrbitSparseSpectrum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Signs and pair cancellation of the prime-orbit second variation

The coefficient is supported within a prime block. At a strict top weight
of that block, its sign detects whether a second active power is present.
Pairwise antisymmetry explains finite-block trace conservation. These
identities do not justify an unconditionally rearranged sum over all
eigenvalues when the spectral gaps shrink.
-/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow PrimeTorusHaar PoissonHaar

/-- Second-order pair charges cancel on exchanging their endpoints. -/
theorem secondTerm_swap (h : HilbertSpace) (i j : Index) :
    secondTerm h i j = -secondTerm h j i := by
  rcases i with ⟨p,k⟩
  rcases j with ⟨q,l⟩
  by_cases hp : q = p
  · subst q
    by_cases hkl : k = l
    · subst l
      simp [secondTerm]
    have hn : ((l : ℤ) - k).natAbs = ((k : ℤ) - l).natAbs := by
      rw [show (l : ℤ) - k = -((k : ℤ) - l) by ring, Int.natAbs_neg]
    rw [secondTerm, secondTerm, response_norm_sq h p l k (Ne.symm hkl),
      response_norm_sq h p k l hkl, hn]
    rw [show mass h (p,k) - mass h (p,l) = -(mass h (p,l) - mass h (p,k)) by ring,
      div_neg]
    ring
  · rw [other_prime h hp, other_prime h (Ne.symm hp)]
    simp

/-- A maximum within its own prime block has nonnegative pair charges. -/
theorem secondTerm_nonneg_of_prime_max (h : HilbertSpace) (i : Index)
    (hmax : ∀ j : Index, j.1 = i.1 → mass h j ≤ mass h i) (j : Index) :
    0 ≤ secondTerm h i j := by
  by_cases hp : j.1 = i.1
  · exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hmax j hp))
  · rw [other_prime h hp]

/-- No ordering between different prime blocks is needed for this sign. -/
theorem secondCoefficient_nonneg_of_prime_max (h : HilbertSpace) (i : Index)
    (hmax : ∀ j : Index, j.1 = i.1 → mass h j ≤ mass h i) :
    0 ≤ ∑' j, secondTerm h i j :=
  tsum_nonneg (secondTerm_nonneg_of_prime_max h i hmax)

theorem secondTerm_pos_same_prime (h : HilbertSpace) {i j : Index}
    (hp : j.1 = i.1) (hi : 0 < mass h i) (hj : 0 < mass h j)
    (hlt : mass h j < mass h i) : 0 < secondTerm h i j := by
  rcases i with ⟨p,k⟩
  rcases j with ⟨q,l⟩
  dsimp only [Prod.fst] at hp
  subst q
  have hlk : l ≠ k := by
    intro he
    exact hlt.ne (by rw [he])
  have hpp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hlog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast p.property.one_lt)
  rw [secondTerm, response_norm_sq h p l k hlk]
  apply div_pos _ (sub_pos.mpr hlt)
  exact mul_pos (mul_pos (mul_pos hj hi) (sq_pos_of_pos hlog))
    (pow_pos (inv_pos.mpr hpp) _)

/-- At a strict own-prime maximum, any other active power produces a
strictly positive second-order coefficient. -/
theorem secondCoefficient_pos_of_prime_max (h : HilbertSpace) (i : Index)
    (hs : Summable (secondTerm h i)) (hi : 0 < mass h i)
    (hmax : ∀ j : Index, j.1 = i.1 → j ≠ i → mass h j < mass h i)
    (j : Index) (hp : j.1 = i.1) (hne : j ≠ i) (hj : h j ≠ 0) :
    0 < ∑' k, secondTerm h i k := by
  have hweak : ∀ k : Index, k.1 = i.1 → mass h k ≤ mass h i := by
    intro k hk
    by_cases hki : k = i
    · subst k
      exact le_rfl
    exact (hmax k hk hki).le
  apply hs.tsum_pos (secondTerm_nonneg_of_prime_max h i hweak) j
  exact secondTerm_pos_same_prime h hp hi
    (pow_pos (norm_pos_iff.mpr hj) 2) (hmax j hp hne)

/-- Vanishing at a strict own-prime maximum means that this is the only
active power of its prime. -/
theorem secondCoefficient_eq_zero_iff_singleton_prime (h : HilbertSpace) (i : Index)
    (hs : Summable (secondTerm h i)) (hi : 0 < mass h i)
    (hmax : ∀ j : Index, j.1 = i.1 → j ≠ i → mass h j < mass h i) :
    (∑' j, secondTerm h i j) = 0 ↔
      ∀ j : Index, j.1 = i.1 → j ≠ i → h j = 0 := by
  constructor
  · intro hz j hp hne
    by_contra hj
    have hh := secondCoefficient_pos_of_prime_max h i hs hi hmax j hp hne hj
    rw [hz] at hh
    exact (lt_irrefl 0) hh
  · exact singleton_prime h i

/-- Cancellation is valid for a finite pair sum without any interchange
of two infinite spectral sums. -/
theorem finite_secondTerm_cancel (h : HilbertSpace) (s : Finset Index) :
    (∑ i ∈ s, ∑ j ∈ s, secondTerm h i j) = 0 := by
  classical
  have he : (∑ i ∈ s, ∑ j ∈ s, secondTerm h i j) =
      -(∑ i ∈ s, ∑ j ∈ s, secondTerm h i j) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, -(secondTerm h j i) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact secondTerm_swap h i j
      _ = -(∑ i ∈ s, ∑ j ∈ s, secondTerm h j i) := by
        simp only [Finset.sum_neg_distrib]
      _ = _ := by rw [Finset.sum_comm]
  linarith

end RiemannResearch.Analysis.PrimeOrbitCovariance
