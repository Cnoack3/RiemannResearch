import RiemannResearch.RH.CenteredResidueProductTail
import RiemannResearch.RH.CenteredResiduePrefixes

/-!
# Finite centered-residue combinations and their exact Pareto tails

Source: direct finite expansion of the uniform residue covariance, combined
with the exact incomplete-period cancellation in
`CenteredResidueProductTail`.  This module supplies the quadratic assembly
needed by reflected mixed-conductor certificates.  It proves an exact mean
plus signed-remainder identity; it does not assert that a particular finite
trial passes the next reflected site.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

/-- The centered residue counter normalized by its conductor. -/
def normalizedCenteredResidue (d k : ℕ) : ℝ :=
  centeredResidue d k / (d : ℝ)

/-- A finite normalized centered-residue combination. -/
def centeredResidueCombination (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ s, c d * normalizedCenteredResidue d k

/-- Exact period mean of the square of `m - centeredResidueCombination`. -/
def centeredResidueCombinationMeanSquare
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  m ^ 2 + ∑ d ∈ s, ∑ e ∈ s,
    c d * c e * (centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ)))

/-- The signed fluctuation around the exact uniform mean square. -/
def centeredResidueCombinationSquareDefect
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (m - centeredResidueCombination s c k) ^ 2 -
    centeredResidueCombinationMeanSquare m s c

theorem normalizedCenteredResidue_product_sub_covariance
    (d e k : ℕ) (hd : 0 < d) (he : 0 < e) :
    normalizedCenteredResidue d k * normalizedCenteredResidue e k -
        centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ)) =
      centeredResidueProductDefect d e k / ((d : ℝ) * (e : ℝ)) := by
  unfold normalizedCenteredResidue centeredResidueProductDefect
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have he0 : (e : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exact signed expansion: no pair term or boundary term is discarded. -/
theorem centeredResidueCombinationSquareDefect_eq
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    centeredResidueCombinationSquareDefect m s c k =
      -2 * m * centeredResidueCombination s c k +
      ∑ d ∈ s, ∑ e ∈ s,
        (c d * c e / ((d : ℝ) * (e : ℝ))) *
          centeredResidueProductDefect d e k := by
  have hsq :
      (centeredResidueCombination s c k) ^ 2 =
        ∑ d ∈ s, ∑ e ∈ s,
          (c d * normalizedCenteredResidue d k) *
            (c e * normalizedCenteredResidue e k) := by
    unfold centeredResidueCombination
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
  unfold centeredResidueCombinationSquareDefect
    centeredResidueCombinationMeanSquare
  rw [show (m - centeredResidueCombination s c k) ^ 2 =
      m ^ 2 - 2 * m * centeredResidueCombination s c k +
        (centeredResidueCombination s c k) ^ 2 by ring, hsq]
  rw [show
      m ^ 2 - 2 * m * centeredResidueCombination s c k +
          (∑ d ∈ s, ∑ e ∈ s,
            (c d * normalizedCenteredResidue d k) *
              (c e * normalizedCenteredResidue e k)) -
        (m ^ 2 + ∑ d ∈ s, ∑ e ∈ s,
          c d * c e *
            (centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ)))) =
      -2 * m * centeredResidueCombination s c k +
        ((∑ d ∈ s, ∑ e ∈ s,
            (c d * normalizedCenteredResidue d k) *
              (c e * normalizedCenteredResidue e k)) -
          ∑ d ∈ s, ∑ e ∈ s,
            c d * c e *
              (centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ)))) by ring]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [show
      (c d * normalizedCenteredResidue d k) *
          (c e * normalizedCenteredResidue e k) -
        c d * c e *
          (centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ))) =
      c d * c e *
        (normalizedCenteredResidue d k * normalizedCenteredResidue e k -
          centeredResidueCovariance d e / ((d : ℝ) * (e : ℝ))) by ring,
    normalizedCenteredResidue_product_sub_covariance d e k
      (hs d hd) (hs e he)]
  ring

/-- Shifted-prefix envelope for the linear centered term. -/
def centeredResidueCombinationLinearEnvelope
    (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ d ∈ s, |c d| * (d : ℝ)) / 8

/-- Sum of the explicit pairwise incomplete-period envelopes. -/
def centeredResidueCombinationQuadraticEnvelope
    (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ s, ∑ e ∈ s,
    |c d * c e / ((d : ℝ) * (e : ℝ))| *
      ((Nat.lcm d e : ℝ) * centeredResidueProductDefectEnvelope d e)

/-- Complete signed-prefix envelope for the square defect. -/
def centeredResidueCombinationDefectEnvelope
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  2 * |m| * centeredResidueCombinationLinearEnvelope s c +
    centeredResidueCombinationQuadraticEnvelope s c

theorem centeredResidueCombination_prefix_abs_le
    (s : Finset ℕ) (c : ℕ → ℝ) (K L : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    |∑ i ∈ Finset.range L, centeredResidueCombination s c (K + i)| ≤
      centeredResidueCombinationLinearEnvelope s c := by
  simpa only [centeredResidueCombination, normalizedCenteredResidue,
    centeredResidue, centeredResidueCombinationLinearEnvelope] using
    centeredResidue_combination_prefix_abs_le s c K L hs

/-- All complete periods cancel.  The bound is the sum of the exact linear
primitive envelope and the ordered pairwise incomplete-period envelopes. -/
theorem centeredResidueCombinationSquareDefect_prefix_abs_le
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (K L : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    |∑ i ∈ Finset.range L,
      centeredResidueCombinationSquareDefect m s c (K + i)| ≤
      centeredResidueCombinationDefectEnvelope m s c := by
  simp_rw [centeredResidueCombinationSquareDefect_eq m s c _ hs,
    Finset.sum_add_distrib]
  have hlin :
      |∑ i ∈ Finset.range L,
        -2 * m * centeredResidueCombination s c (K + i)| ≤
        2 * |m| * centeredResidueCombinationLinearEnvelope s c := by
    rw [← Finset.mul_sum, abs_mul]
    have h := mul_le_mul_of_nonneg_left
      (centeredResidueCombination_prefix_abs_le s c K L hs)
      (abs_nonneg (-2 * m))
    norm_num [abs_mul] at h ⊢
    nlinarith only [h]
  have hquad_eq :
      (∑ i ∈ Finset.range L, ∑ d ∈ s, ∑ e ∈ s,
        (c d * c e / ((d : ℝ) * (e : ℝ))) *
          centeredResidueProductDefect d e (K + i)) =
      ∑ d ∈ s, ∑ e ∈ s,
        (c d * c e / ((d : ℝ) * (e : ℝ))) *
          (∑ i ∈ Finset.range L,
            centeredResidueProductDefect d e (K + i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mul_sum]
  have hquad :
      |∑ i ∈ Finset.range L, ∑ d ∈ s, ∑ e ∈ s,
        (c d * c e / ((d : ℝ) * (e : ℝ))) *
          centeredResidueProductDefect d e (K + i)| ≤
        centeredResidueCombinationQuadraticEnvelope s c := by
    rw [hquad_eq]
    calc
      _ ≤ ∑ d ∈ s, |∑ e ∈ s,
          (c d * c e / ((d : ℝ) * (e : ℝ))) *
            (∑ i ∈ Finset.range L,
              centeredResidueProductDefect d e (K + i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ s, ∑ e ∈ s,
          |(c d * c e / ((d : ℝ) * (e : ℝ))) *
            (∑ i ∈ Finset.range L,
              centeredResidueProductDefect d e (K + i))| := by
        apply Finset.sum_le_sum
        intro d hd
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ centeredResidueCombinationQuadraticEnvelope s c := by
        unfold centeredResidueCombinationQuadraticEnvelope
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (centeredResidueProductDefect_prefix_abs_le d e K L
            (hs d hd) (hs e he))
          (abs_nonneg _)
  unfold centeredResidueCombinationDefectEnvelope
  exact (abs_add_le _ _).trans (add_le_add hlin hquad)

theorem centeredResidueCombinationSquareDefect_abs_le
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    |centeredResidueCombinationSquareDefect m s c k| ≤
      centeredResidueCombinationDefectEnvelope m s c := by
  simpa using
    centeredResidueCombinationSquareDefect_prefix_abs_le m s c k 1 hs

/-- The complete shifted signed square-defect tail. -/
def centeredResidueCombinationDefectTail
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑' i : ℕ, positiveWeight (i + (H + 1)) *
    centeredResidueCombinationSquareDefect m s c (i + (H + 1))

/-- The complete shifted square energy. -/
def centeredResidueCombinationSquareTail
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑' i : ℕ, positiveWeight (i + (H + 1)) *
    (m - centeredResidueCombination s c (i + (H + 1))) ^ 2

theorem centeredResidueCombinationDefectTail_summable
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    Summable (fun i : ℕ => positiveWeight (i + (H + 1)) *
      centeredResidueCombinationSquareDefect m s c (i + (H + 1))) := by
  have hglobal : Summable (fun k : ℕ => positiveWeight k *
      centeredResidueCombinationSquareDefect m s c k) :=
    weighted_summable_of_bounded
      (fun k => centeredResidueCombinationSquareDefect_abs_le m s c k hs)
  simpa only [Nat.add_assoc] using
    (summable_nat_add_iff (H + 1)).mpr hglobal

/-- Abel summation turns the complete signed-prefix envelope into a
two-denominator tail bound. -/
theorem centeredResidueCombinationDefectTail_abs_le
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    |centeredResidueCombinationDefectTail m s c H| ≤
      centeredResidueCombinationDefectEnvelope m s c /
        (((H : ℝ) + 1) * ((H : ℝ) + 2)) := by
  let B := centeredResidueCombinationDefectEnvelope m s c
  let a : ℕ → ℝ := fun i =>
    centeredResidueCombinationSquareDefect m s c (i + (H + 1))
  have hp (L : ℕ) : |∑ i ∈ Finset.range L, a i| ≤ B := by
    simpa only [a, B, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      centeredResidueCombinationSquareDefect_prefix_abs_le
        m s c (H + 1) L hs
  let f : ℕ → ℝ := fun i =>
    a i / (((H : ℝ) + i + 1) * ((H : ℝ) + i + 2))
  have hid (i : ℕ) : f i = positiveWeight (i + (H + 1)) * a i := by
    dsimp [f, positiveWeight]
    push_cast
    ring
  have hf : Summable f := by
    apply (centeredResidueCombinationDefectTail_summable m s c H hs).congr
    intro i
    exact (hid i).symm
  have ht := RiemannResearch.Analysis.reciprocal_tsum_abs_le_of_abs_prefix
    a H B (Nat.cast_nonneg H) hp hf
  change |∑' i : ℕ, f i| ≤ _ at ht
  simp_rw [hid] at ht
  exact ht

/-- Exact complete-tail identity: the covariance mean contributes
`M/(H+1)`; the entire remaining signed tail is retained. -/
theorem centeredResidueCombinationSquareTail_eq_mean_add_defect
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    centeredResidueCombinationSquareTail m s c H =
      centeredResidueCombinationMeanSquare m s c / ((H : ℝ) + 1) +
        centeredResidueCombinationDefectTail m s c H := by
  let M := centeredResidueCombinationMeanSquare m s c
  have hw : Summable (fun i : ℕ => positiveWeight (i + (H + 1))) :=
    (summable_nat_add_iff (H + 1)).mpr positiveWeight_summable
  have hM : Summable (fun i : ℕ => positiveWeight (i + (H + 1)) * M) :=
    hw.mul_right M
  have hdef := centeredResidueCombinationDefectTail_summable m s c H hs
  unfold centeredResidueCombinationSquareTail
    centeredResidueCombinationDefectTail
  rw [show
      (∑' i : ℕ, positiveWeight (i + (H + 1)) *
        (m - centeredResidueCombination s c (i + (H + 1))) ^ 2) =
      ∑' i : ℕ,
        (positiveWeight (i + (H + 1)) * M +
          positiveWeight (i + (H + 1)) *
            centeredResidueCombinationSquareDefect
              m s c (i + (H + 1))) by
      apply tsum_congr
      intro i
      dsimp [M, centeredResidueCombinationSquareDefect]
      ring]
  rw [hM.tsum_add hdef, hw.tsum_mul_right,
    positiveWeight_tail_tsum (H + 1) (by omega)]
  dsimp [M]
  push_cast
  ring

/-- Direct computable upper certificate for the entire tail. -/
theorem centeredResidueCombinationSquareTail_le
    (m : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ)
    (hs : ∀ d ∈ s, 0 < d) :
    centeredResidueCombinationSquareTail m s c H ≤
      centeredResidueCombinationMeanSquare m s c / ((H : ℝ) + 1) +
      centeredResidueCombinationDefectEnvelope m s c /
        (((H : ℝ) + 1) * ((H : ℝ) + 2)) := by
  rw [centeredResidueCombinationSquareTail_eq_mean_add_defect m s c H hs]
  have h := (le_abs_self (centeredResidueCombinationDefectTail m s c H)).trans
    (centeredResidueCombinationDefectTail_abs_le m s c H hs)
  linarith only [h]

#print axioms centeredResidueCombinationSquareDefect_prefix_abs_le
#print axioms centeredResidueCombinationSquareTail_eq_mean_add_defect
#print axioms centeredResidueCombinationSquareTail_le

end RiemannResearch.RH.Pareto
