import RiemannResearch.RH.CenteredResidueCombinationTail
import RiemannResearch.RH.ParetoResidueCeiling

/-!
# Exact signed tails for finite residue trials

Source: direct centering of a finite rational residue trial, combined with the
exact covariance-tail assembly in `CenteredResidueCombinationTail`.  This is
the reusable bridge from raw trial coefficients to the centered variables used
by the reflected physical-cardinal certificates.

The primary identity is exact: no signed covariance term or incomplete-period
remainder is discarded.  The final inequality is only the explicit Abel
envelope already proved for the retained signed remainder.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

/-- A finite raw-residue trial evaluated at the physical site `k`. -/
def finiteResidueTrialValue (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ s, α d * residue d k

/-- The constant left after centering every raw residue counter. -/
def finiteResidueTrialMean (s : Finset ℕ) (α : ℕ → ℝ) : ℝ :=
  1 - ∑ d ∈ s, α d * (((d : ℝ) - 1) / 2)

/-- Coefficients in the normalized centered-residue convention. -/
def finiteResidueTrialCenteredCoefficient (α : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * α d

/-- Exact raw-to-centered identity for a finite positive-conductor trial. -/
theorem finiteResidueTrial_residual_eq_centeredCombination
    (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    1 - finiteResidueTrialValue s α k =
      finiteResidueTrialMean s α -
        centeredResidueCombination s
          (finiteResidueTrialCenteredCoefficient α) k := by
  have hcenter :
      centeredResidueCombination s
          (finiteResidueTrialCenteredCoefficient α) k =
        ∑ d ∈ s, α d * (residue d k - (((d : ℝ) - 1) / 2)) := by
    unfold centeredResidueCombination finiteResidueTrialCenteredCoefficient
      normalizedCenteredResidue centeredResidue
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hs d hd))
    field_simp
  rw [hcenter]
  unfold finiteResidueTrialMean finiteResidueTrialValue
  rw [show
      (1 - ∑ d ∈ s, α d * (((d : ℝ) - 1) / 2)) -
          ∑ d ∈ s, α d * (residue d k - (((d : ℝ) - 1) / 2)) =
        1 - ((∑ d ∈ s, α d * (((d : ℝ) - 1) / 2)) +
          ∑ d ∈ s, α d * (residue d k - (((d : ℝ) - 1) / 2))) by ring,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Complete shifted square tail of a finite raw-residue residual. -/
def finiteResidueTrialSquareTail
    (s : Finset ℕ) (α : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑' i : ℕ, positiveWeight (i + (H + 1)) *
    (1 - finiteResidueTrialValue s α (i + (H + 1))) ^ 2

/-- Exact identification with the centered-combination tail. -/
theorem finiteResidueTrialSquareTail_eq_centered
    (s : Finset ℕ) (α : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    finiteResidueTrialSquareTail s α H =
      centeredResidueCombinationSquareTail
        (finiteResidueTrialMean s α) s
        (finiteResidueTrialCenteredCoefficient α) H := by
  unfold finiteResidueTrialSquareTail centeredResidueCombinationSquareTail
  apply tsum_congr
  intro i
  rw [finiteResidueTrial_residual_eq_centeredCombination s α _ hs]

/-- Direct computable signed-covariance tail certificate for a finite raw
residue trial. -/
theorem finiteResidueTrialSquareTail_le
    (s : Finset ℕ) (α : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    finiteResidueTrialSquareTail s α H ≤
      centeredResidueCombinationMeanSquare
          (finiteResidueTrialMean s α) s
          (finiteResidueTrialCenteredCoefficient α) / ((H : ℝ) + 1) +
        centeredResidueCombinationDefectEnvelope
          (finiteResidueTrialMean s α) s
          (finiteResidueTrialCenteredCoefficient α) /
            (((H : ℝ) + 1) * ((H : ℝ) + 2)) := by
  rw [finiteResidueTrialSquareTail_eq_centered s α H hs]
  exact centeredResidueCombinationSquareTail_le
    (finiteResidueTrialMean s α) s
    (finiteResidueTrialCenteredCoefficient α) H hs

open ResidueCeiling

/-- The list-indexed raw trial used by the integer ceiling certificates. -/
def listResidueTrialValue
    (i D : ℕ) (a : List ℤ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range a.length,
    ((a.getD j 0 : ℝ) / (D : ℝ)) * residue (i + j + 2) k

/-- The distinct conductors represented by a coefficient list. -/
def listResidueTrialSupport (i : ℕ) (a : List ℤ) : Finset ℕ :=
  (Finset.range a.length).image (fun j => i + j + 2)

/-- The coefficient function on the conductor support of a list trial. -/
def listResidueTrialCoefficient
    (i D : ℕ) (a : List ℤ) (d : ℕ) : ℝ :=
  (a.getD (d - (i + 2)) 0 : ℝ) / (D : ℝ)

theorem listResidueTrialSupport_pos
    (i : ℕ) (a : List ℤ) (d : ℕ)
    (hd : d ∈ listResidueTrialSupport i a) : 0 < d := by
  rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
  omega

/-- Reindexing the list trial by its actual conductor support changes no
summand. -/
theorem finiteResidueTrialValue_listResidueTrialCoefficient
    (i D : ℕ) (a : List ℤ) (k : ℕ) :
    finiteResidueTrialValue (listResidueTrialSupport i a)
        (listResidueTrialCoefficient i D a) k =
      listResidueTrialValue i D a k := by
  unfold finiteResidueTrialValue listResidueTrialSupport
    listResidueTrialCoefficient listResidueTrialValue
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [show i + j + 2 - (i + 2) = j by omega]
  · intro j hj l hl h
    dsimp at h
    omega

/-- Exact bridge from the recursive integer numerator to the finite raw trial. -/
theorem listResidueTrialValue_eq_rawValue_div
    (i D : ℕ) (a : List ℤ) (k : ℕ) (hD : 0 < D) :
    listResidueTrialValue i D a k =
      (rawValue i a k : ℝ) / (D : ℝ) := by
  induction a generalizing i with
  | nil => simp [listResidueTrialValue, rawValue]
  | cons c cs ih =>
      unfold listResidueTrialValue
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [show
          (∑ j ∈ Finset.range cs.length,
            (↑(cs.getD j 0) / (D : ℝ)) * residue (i + (j + 1) + 2) k) =
          listResidueTrialValue (i + 1) D cs k by
            unfold listResidueTrialValue
            apply Finset.sum_congr rfl
            intro j hj
            congr 2 <;> omega,
        ih (i + 1)]
      change
        (↑(rawValue (i + 1) cs k) / (D : ℝ)) +
            (↑c / (D : ℝ)) * residue (i + 2) k =
          (↑(c * (k % (i + 2) : ℕ) + rawValue (i + 1) cs k) : ℝ) / (D : ℝ)
      unfold residue
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring

/-- The complete shifted square tail of an integer coefficient list. -/
def listResidueTrialSquareTail
    (i D : ℕ) (a : List ℤ) (H : ℕ) : ℝ :=
  ∑' n : ℕ, positiveWeight (n + (H + 1)) *
    (1 - (rawValue i a (n + (H + 1)) : ℝ) / (D : ℝ)) ^ 2

theorem listResidueTrialSquareTail_eq_finite
    (i D : ℕ) (a : List ℤ) (H : ℕ) (hD : 0 < D) :
    listResidueTrialSquareTail i D a H =
      finiteResidueTrialSquareTail (listResidueTrialSupport i a)
        (listResidueTrialCoefficient i D a) H := by
  unfold listResidueTrialSquareTail finiteResidueTrialSquareTail
  apply tsum_congr
  intro n
  rw [finiteResidueTrialValue_listResidueTrialCoefficient,
    listResidueTrialValue_eq_rawValue_div i D a _ hD]

/-- Direct signed-covariance tail certificate for the recursive integer-list
representation used by `ResidueCeiling.trial`. -/
theorem listResidueTrialSquareTail_le
    (i D : ℕ) (a : List ℤ) (H : ℕ) (hD : 0 < D) :
    listResidueTrialSquareTail i D a H ≤
      centeredResidueCombinationMeanSquare
          (finiteResidueTrialMean (listResidueTrialSupport i a)
            (listResidueTrialCoefficient i D a))
          (listResidueTrialSupport i a)
          (finiteResidueTrialCenteredCoefficient
            (listResidueTrialCoefficient i D a)) / ((H : ℝ) + 1) +
        centeredResidueCombinationDefectEnvelope
          (finiteResidueTrialMean (listResidueTrialSupport i a)
            (listResidueTrialCoefficient i D a))
          (listResidueTrialSupport i a)
          (finiteResidueTrialCenteredCoefficient
            (listResidueTrialCoefficient i D a)) /
            (((H : ℝ) + 1) * ((H : ℝ) + 2)) := by
  rw [listResidueTrialSquareTail_eq_finite i D a H hD]
  exact finiteResidueTrialSquareTail_le _ _ H
    (listResidueTrialSupport_pos i a)

#print axioms finiteResidueTrial_residual_eq_centeredCombination
#print axioms finiteResidueTrialSquareTail_eq_centered
#print axioms finiteResidueTrialSquareTail_le
#print axioms listResidueTrialValue_eq_rawValue_div
#print axioms listResidueTrialSquareTail_le

end RiemannResearch.RH.Pareto
