import RiemannResearch.Analysis.ShiftedGramLeakage
import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the zero-label diagonal at unmatched Gram sites

The real trace square contains both orientations of the frequency.
Exclude only identical analytic labels, keeping distinct labels at a tie.
On the smaller band both the frequency and its double are short. The
absolute errors are summed before averaging over any prime rows.
-/

noncomputable section
open Zeta23 Finset

namespace RiemannResearch.Analysis.ShiftedGramCancellation
open ActualZeroOrdinate MarkedHalfMass ShiftedGramLeakage

open Classical in
def off (T u : ℝ) : ℝ :=
  ∑ i : Copies T, ∑ j ∈ univ.erase i,
    (Real.cos ((copyOrdinate T i - copyOrdinate T j) * u) +
     Real.cos ((copyOrdinate T i + copyOrdinate T j) * u))

theorem signed_split (T u : ℝ) :
    off T u + Ncount 0 T + waveRe T (2*u) = 2 * (waveRe T u)^2 := by
  classical
  let f (i j : Copies T) :=
    Real.cos ((copyOrdinate T i - copyOrdinate T j) * u) +
    Real.cos ((copyOrdinate T i + copyOrdinate T j) * u)
  have hd (i : Copies T) : f i i = 1 + Real.cos (copyOrdinate T i * (2*u)) := by
    simp only [f, sub_self, zero_mul, Real.cos_zero, ← two_mul]
    rw [mul_assoc, mul_left_comm]
  have hsum : (∑ i : Copies T, (1 : ℝ)) = Ncount 0 T := by
    rw [sum_const, card_univ, card_copies, nsmul_eq_mul, mul_one]
  calc
    _ = ∑ i : Copies T, ∑ j : Copies T, f i j := by
      rw [add_assoc, ← hsum, trace_copies T (2*u), ← sum_add_distrib]
      unfold off
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← hd i]
      exact sum_erase_add _ (f i) (mem_univ i)
    _ = _ := by
      rw [trace_copies, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [f, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
      ring

/-- The doubled-frequency diagonal is included in the error budget.
For a prime row take a = p+2 and restrict Q to the band before erasing a. -/
theorem row_cancellation (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T Y : ℝ, 9 ≤ T → ∀ (a : ℕ) (Q : Finset ℕ),
      0 < a → (a : ℝ) ≤ Y → (∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y ∧ freq a b ≤ 1/8) →
      (∑ b ∈ Q.erase a, |off T (freq a b) + Ncount 0 T|) ≤
        2 * ((Q.card : ℝ) * (2 * (C * Real.log (T+3)^2 + 2)^2) +
          8 * (C * Real.log (T+3) * Y)^2) +
        (Q.card : ℝ) * (D * (Real.log (T+3)^2 + Real.log (T+3) * Y) + 2) := by
  obtain ⟨C,hC,hE⟩ := row_leakage rh
  obtain ⟨D,hD,hW⟩ := short_trace rh
  refine ⟨C,D,hC,hD,?_⟩
  intro T Y ht a Q ha haY hQ
  specialize hE T Y ht a Q ha haY (fun b hb => ⟨(hQ b hb).1,(hQ b hb).2.1⟩)
  let L := Real.log (T+3)
  let B := D * (L^2 + L * Y) + 2
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) haY
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ b ∈ Q.erase a, (2 * energy T a b + B) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      obtain ⟨hb0,hbY,hband⟩ := hQ b hm
      have hd : (1 : ℝ) ≤ |(a : ℝ) - b| := by
        rcases lt_or_gt_of_ne hne with h|h
        · have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
          linarith [le_abs_self ((a : ℝ) - b)]
        · have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
          linarith [neg_le_abs ((a : ℝ) - b)]
      have hg := hd.trans (ShiftedGramLeakage.gap_le ha hb0 haY hbY)
      have hu : 0 < freq a b := pos_of_mul_pos_right (by linarith : 0 < Y * freq a b) hY.le
      have hdbl : 0 < 2 * freq a b := by positivity
      have hdiv : L / (2 * freq a b) ≤ L * Y := by
        apply (div_le_iff₀ hdbl).mpr
        linarith only [mul_le_mul_of_nonneg_left hg hL, hL]
      have hw : |waveRe T (2 * freq a b)| ≤ B := by
        refine (hW T _ ht hdbl (by linarith)).trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hdiv) hD.le) le_rfl
      rw [eq_sub_of_add_eq (signed_split T (freq a b)), energy, if_pos (by linarith)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * waveRe T (freq a b)^2)]
      exact add_le_add le_rfl hw
    _ = 2 * (∑ b ∈ Q.erase a, energy T a b) + ((Q.erase a).card : ℝ) * B := by
      rw [sum_add_distrib, Finset.mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hB)

/--
info: 'RiemannResearch.Analysis.ShiftedGramCancellation.signed_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_split

/--
info: 'RiemannResearch.Analysis.ShiftedGramCancellation.row_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_cancellation

end RiemannResearch.Analysis.ShiftedGramCancellation
