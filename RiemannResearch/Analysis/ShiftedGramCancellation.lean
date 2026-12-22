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
Source: user-provided harmonic summation argument at doubled frequency.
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

/-- The sum is zero when the row is empty or has only its matching column. -/
theorem harmonic_row {Y : ℝ} {a w : ℕ} {Q : Finset ℕ}
    (hw : 0 < w) (hwQ : ∀ b ∈ Q, b % w = a % w)
    (ha : 0 < a) (haY : (a : ℝ) ≤ Y) (hQ : ∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y) :
    ∑ b ∈ Q.erase a, 1 / (2 * freq a b) ≤ Y / w * H (Q.erase a).card := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) haY
  calc
    _ ≤ (Y/2) * ∑ b ∈ Q.erase a, 1 / |(a : ℝ) - b| := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      obtain ⟨hb0,hbY⟩ := hQ b hm
      have hd : 0 < |(a : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr
        (by exact_mod_cast Ne.symm hne))
      have hg := ShiftedGramLeakage.gap_le ha hb0 haY hbY
      have hu : 0 < freq a b := pos_of_mul_pos_right (hd.trans_le hg) hY.le
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) hd).mpr
      linarith only [hg]
    _ ≤ (Y/2) * (2 * H (Q.erase a).card / w) :=
      mul_le_mul_of_nonneg_left (gap_moments Q a w hw hwQ).1 (by positivity)
    _ = _ := by ring

/-- Only the trace at twice the frequency. No squared-energy cost here. -/
theorem doubled_trace (rh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ T Y : ℝ, 9 ≤ T → ∀ (a : ℕ) (Q : Finset ℕ),
      ∀ w : ℕ, 0 < w → (∀ b ∈ Q, b % w = a % w) →
      0 < a → (a : ℝ) ≤ Y → (∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y ∧ freq a b ≤ 1/8) →
      (∑ b ∈ Q.erase a, |waveRe T (2 * freq a b)|) ≤
        ((Q.erase a).card : ℝ) * (D * Real.log (T+3)^2 + 2) +
        D * Real.log (T+3) * Y / w * H (Q.erase a).card := by
  obtain ⟨D,hD,hW⟩ := short_trace rh
  refine ⟨D,hD,?_⟩
  intro T Y ht a Q w hw hwQ ha haY hQ
  let L := Real.log (T+3)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) haY
  have hH := harmonic_row hw hwQ ha haY (fun b hb => ⟨(hQ b hb).1,(hQ b hb).2.1⟩)
  calc
    _ ≤ ∑ b ∈ Q.erase a, ((D*L^2 + 2) + D*L * (1 / (2 * freq a b))) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      obtain ⟨hb0,hbY,hband⟩ := hQ b hm
      have hd : 0 < |(a : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr
        (by exact_mod_cast Ne.symm hne))
      have hu : 0 < freq a b := pos_of_mul_pos_right
        (hd.trans_le (ShiftedGramLeakage.gap_le ha hb0 haY hbY)) hY.le
      refine (hW T _ ht (by positivity) (by linarith)).trans ?_
      unfold L
      exact le_of_eq (by ring)
    _ = ((Q.erase a).card : ℝ) * (D*L^2 + 2) +
        D*L * ∑ b ∈ Q.erase a, 1 / (2 * freq a b) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ _ := by
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hH
        (by positivity : 0 ≤ D*L)).trans ?_)
      unfold L
      exact le_of_eq (by ring)

/-- The full absolute cost of the unmatched signed sum. The modulus can
vary with the row and height. Both constants are uniform. -/
def rowCost (C D T Y : ℝ) (w m : ℕ) : ℝ :=
  2 * ((m : ℝ) * (2 * (C * Real.log (T+3)^2 + 2)^2) +
    8 * (C * Real.log (T+3) * Y / w)^2) +
  ((m : ℝ) * (D * Real.log (T+3)^2 + 2) +
    D * Real.log (T+3) * Y / w * H m)

theorem row_cancellation_spaced (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T Y : ℝ, 9 ≤ T → ∀ (a : ℕ) (Q : Finset ℕ),
      ∀ w : ℕ, 0 < w → (∀ b ∈ Q, b % w = a % w) →
      0 < a → (a : ℝ) ≤ Y → (∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y ∧ freq a b ≤ 1/8) →
      (∑ b ∈ Q.erase a, |off T (freq a b) + Ncount 0 T|) ≤
        rowCost C D T Y w (Q.erase a).card := by
  obtain ⟨C,hC,hE⟩ := row_leakage_spaced rh
  obtain ⟨D,hD,hW⟩ := doubled_trace rh
  refine ⟨C,D,hC,hD,?_⟩
  intro T Y ht a Q w hw hwQ ha haY hQ
  specialize hE T Y ht a Q w hw hwQ ha haY (fun b hb => ⟨(hQ b hb).1,(hQ b hb).2.1⟩)
  specialize hW T Y ht a Q w hw hwQ ha haY hQ
  calc
    _ ≤ ∑ b ∈ Q.erase a, (2 * energy T a b + |waveRe T (2 * freq a b)|) := by
      apply sum_le_sum
      intro b hb
      have hband := (hQ b (mem_erase.mp hb).2).2.2
      rw [eq_sub_of_add_eq (signed_split T (freq a b)), energy, if_pos (by linarith)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * waveRe T (freq a b)^2)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num)) hW

/-- Integer columns. Both cardinality terms use only unmatched columns. -/
theorem row_cancellation (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T Y : ℝ, 9 ≤ T → ∀ (a : ℕ) (Q : Finset ℕ),
      0 < a → (a : ℝ) ≤ Y → (∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y ∧ freq a b ≤ 1/8) →
      (∑ b ∈ Q.erase a, |off T (freq a b) + Ncount 0 T|) ≤
        2 * (((Q.erase a).card : ℝ) * (2 * (C * Real.log (T+3)^2 + 2)^2) +
          8 * (C * Real.log (T+3) * Y)^2) +
        (((Q.erase a).card : ℝ) * (D * Real.log (T+3)^2 + 2) +
          D * Real.log (T+3) * Y * H (Q.erase a).card) := by
  obtain ⟨C,D,hC,hD,h⟩ := row_cancellation_spaced rh
  refine ⟨C,D,hC,hD,?_⟩
  intro T Y ht a Q ha haY hQ
  simpa only [rowCost, Nat.cast_one, div_one] using
    h T Y ht a Q 1 (by decide) (fun b _ => by rw [Nat.mod_one, Nat.mod_one]) ha haY hQ

/--
info: 'RiemannResearch.Analysis.ShiftedGramCancellation.harmonic_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_row

/--
info: 'RiemannResearch.Analysis.ShiftedGramCancellation.doubled_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms doubled_trace

/--
info: 'RiemannResearch.Analysis.ShiftedGramCancellation.row_cancellation_spaced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_cancellation_spaced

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
