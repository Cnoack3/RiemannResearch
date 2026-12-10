import RiemannResearch.RH.ParetoCorePrimeRecovery

/-!
# One common full Pareto core coordinate system

The finite mode matrices are restrictions of the same triangular
coefficient array. Increasing the enclosing conductor rank therefore
does not change a labeled mode symbol. This supplies one canonical core
coordinate for every actual mode and lets all primes in a finite array
be recovered from restrictions of one common vector.

The factorization by the zeta envelope is a finite polynomial identity at
every real height. The coordinates are defined before evaluation and do
not use division by the envelope, including at its zeros.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.CorePrimeRecovery
open MellinFrequency CoefficientStabilization
open SparseMellin.ArithmeticCore

theorem modeSymbol_eq_range (n : ℕ) (j : Fin n) (t : ℝ) :
    modeSymbol n j t = ∑ i ∈ Finset.range n,
      (modeCoefficient (i + 2) j.val : ℂ) * residueSymbol i t := by
  unfold modeSymbol modeMatrix
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (modeCoefficient (i + 2) j.val : ℂ) * residueSymbol i t) n

/-- Adding higher conductors leaves each already present mode unchanged. -/
theorem modeSymbol_stable {n N : ℕ} (hnN : n ≤ N) (j : Fin n) (t : ℝ) :
    modeSymbol N ⟨j.val, lt_of_lt_of_le j.isLt hnN⟩ t = modeSymbol n j t := by
  rw [modeSymbol_eq_range, modeSymbol_eq_range]
  symm
  apply Finset.sum_subset (Finset.range_mono hnN)
  intro i _ hi
  have hni : n ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hji : j.val < i := lt_of_lt_of_le j.isLt hni
  rw [modeCoefficient_eq_zero_of_lt hji, Complex.ofReal_zero, zero_mul]

/-- The complete labeled core mode, defined at its first legal finite rank. -/
def canonicalModeSymbol (j : ℕ) (t : ℝ) : ℂ :=
  modeSymbol (j + 1) (Fin.last j) t

theorem modeSymbol_eq_canonical (n : ℕ) (j : Fin n) (t : ℝ) :
    modeSymbol n j t = canonicalModeSymbol j.val t := by
  exact modeSymbol_stable (Nat.succ_le_of_lt j.isLt) (Fin.last j.val) t

def weightedCoreCoordinate (θ : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (Real.sqrt (θ j) : ℂ) * canonicalModeSymbol j t

theorem weightedModeSymbol_eq_coordinate (θ : ℕ → ℝ) (n : ℕ)
    (j : Fin n) (t : ℝ) :
    weightedModeSymbol θ n j t = weightedCoreCoordinate θ j.val t := by
  rw [weightedModeSymbol, modeSymbol_eq_canonical, weightedCoreCoordinate]

/-- The factor identity also holds at a zero of the common envelope. -/
theorem canonicalModeSymbol_factor (j : ℕ) (t : ℝ) :
    modeFeature j t = zetaEnvelope t * canonicalModeSymbol j t := by
  change modeFeature (Fin.last j).val t =
    zetaEnvelope t * modeSymbol (j + 1) (Fin.last j) t
  rw [modeFeature_expansion (j + 1) (Fin.last j) t]
  simp only [residueAtom_transform, modeSymbol, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem weightedCoreCoordinate_factor (θ : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    (Real.sqrt (θ j) : ℂ) * modeFeature j t =
      zetaEnvelope t * weightedCoreCoordinate θ j t := by
  rw [canonicalModeSymbol_factor, weightedCoreCoordinate]
  ring

/-- Every finite reconstruction uses restrictions of the same infinite
labeled coordinate family. This is an identity, not a random-series limit. -/
theorem recoveredSymbol_eq_coordinate_sum (θ : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    recoveredSymbol θ i t = ∑ j : Fin (i + 1),
      (weightedCoefficient θ i j : ℂ) * weightedCoreCoordinate θ j.val t := by
  unfold recoveredSymbol
  simp_rw [weightedModeSymbol_eq_coordinate]

/-- One enclosing core vector recovers every raw conductor in its prefix. -/
theorem rawSymbol_expansion_in_prefix (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    {i N : ℕ} (hi : i < N) (t : ℝ) :
    (∑ j : Fin (i + 1), (weightedCoefficient θ i j : ℂ) *
      weightedModeSymbol θ N
        ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hi)⟩ t) =
      residueSymbol i t := by
  rw [← recoveredSymbol_eq θ hθ i t, recoveredSymbol_eq_coordinate_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weightedModeSymbol_eq_coordinate]

end RiemannResearch.RH.Pareto.CorePrimeRecovery
