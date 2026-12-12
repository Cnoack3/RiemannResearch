/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import Mathlib.Data.Nat.ModEq

/-!
# A bounded primitive of the centered progression

In reduced coordinates the two congruences give one residue a
modulo P = D E. The centered indicator is a discrete difference
of normalized remainders. This works for every terminal index,
including those shorter than the modulus.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open RiemannResearch.NumberTheory.DivisorIncidence

theorem reduced_density {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    let g := Nat.gcd d e
    (g : ℝ) / Nat.lcm d e = 1 / (((d / g) * (e / g) : ℕ) : ℝ) := by
  have hg : (0 : ℝ) < Nat.gcd d e := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left e hd)
  dsimp only
  rw [commonDivisor_density hd he, Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_left _ _) hg.ne',
    Nat.cast_div (Nat.gcd_dvd_right _ _) hg.ne']
  field_simp

theorem classMark_crt {D E : ℕ} (hc : D.Coprime E) (j r : ℕ) :
    classMark D E j r =
      if r ≡ (Nat.chineseRemainder hc 0 j).val [MOD D * E] then 1 else 0 := by
  have h : (D ∣ r ∧ r ≡ j [MOD E]) ↔ r ≡ (Nat.chineseRemainder hc 0 j).val [MOD D * E] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
    · intro h
      have q := (Nat.chineseRemainder hc 0 j).property
      exact ⟨(Nat.ModEq.of_dvd (dvd_mul_right D E) h).trans q.1,
        (Nat.ModEq.of_dvd (dvd_mul_left E D) h).trans q.2⟩
  simp only [classMark, h]

private theorem mod_succ {P : ℕ} (hp : 0 < P) (b : ℕ) :
    (if (b + 1) % P = 0 then (1 : ℝ) else 0) - 1 / P =
      ((b % P : ℕ) : ℝ) / P - (((b + 1) % P : ℕ) : ℝ) / P := by
  have hlt := Nat.mod_lt b hp
  have h : (b + 1) % P = (b % P + 1) % P := by
    rw [Nat.add_mod b 1 P, Nat.add_mod (b % P) 1 P, Nat.mod_mod]
  by_cases he : b % P + 1 = P
  · rw [h, he, Nat.mod_self, if_pos rfl]
    have he' : ((b % P : ℕ) : ℝ) + 1 = P := by exact_mod_cast he
    push_cast
    field_simp
    linarith
  · rw [h, Nat.mod_eq_of_lt (by omega : b % P + 1 < P), if_neg (by omega)]
    push_cast
    ring

def progressionPhase (P a n : ℕ) : ℝ :=
  (((n + (P - a % P)) % P : ℕ) : ℝ) / P

theorem progressionPhase_bounds {P : ℕ} (hp : 0 < P) (a n : ℕ) :
    0 ≤ progressionPhase P a n ∧ progressionPhase P a n ≤ 1 := by
  unfold progressionPhase
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (P : ℝ))).mpr
    (Nat.cast_le.mpr (Nat.mod_lt _ hp).le)⟩

theorem classMark_difference {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    (j n : ℕ) :
    let u := progressionPhase (D * E) (Nat.chineseRemainder hc 0 j).val
    classMark D E j (n + 1) - 1 / ((D * E : ℕ) : ℝ) = u n - u (n + 1) := by
  let P := D * E
  let a := (Nat.chineseRemainder hc 0 j).val
  let b := P - a % P
  have hp : 0 < P := Nat.mul_pos hD hE
  have hm : a + b ≡ 0 [MOD P] := by
    have h : a ≡ a % P [MOD P] := (Nat.mod_mod a P).symm
    have h' := h.add_right b
    rw [show a % P + b = P from Nat.add_sub_of_le (Nat.mod_lt a hp).le] at h'
    exact h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl P))
  have hiff : n + 1 ≡ a [MOD P] ↔ (n + 1 + b) % P = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_right b).trans hm, fun h =>
      Nat.ModEq.add_right_cancel' b (h.trans hm.symm)⟩
  rw [classMark_crt hc]
  change (if n + 1 ≡ a [MOD P] then (1 : ℝ) else 0) - 1 / P =
    progressionPhase P a n - progressionPhase P a (n + 1)
  simp only [hiff, progressionPhase]
  change (if (n + 1 + b) % P = 0 then (1 : ℝ) else 0) - 1 / P =
    (((n + b) % P : ℕ) : ℝ) / P - (((n + 1 + b) % P : ℕ) : ℝ) / P
  rw [show n + 1 + b = n + b + 1 by omega]
  exact mod_succ hp (n + b)

/-- Abel summation for one falling and one rising factor, with both
endpoints retained in the induction invariant. -/
theorem bounded_phase_product {u f w : ℕ → ℝ} {F H : ℝ}
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ F) (hdec : ∀ n, f (n + 1) ≤ f n)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ H) (hinc : ∀ n, w n ≤ w (n + 1)) (M : ℕ) :
    |∑ i ∈ Finset.range M, (u i - u (i + 1)) * (f i * w i)| ≤ F * H := by
  let A (m : ℕ) := ∑ i ∈ Finset.range m, (u i - u (i + 1)) * (f i * w i)
  have huf (i : ℕ) : 0 ≤ u i * f i ∧ u i * f i ≤ F := by
    exact ⟨mul_nonneg (hu i).1 (hf i).1, (mul_le_of_le_one_left (hf i).1 (hu i).2).trans (hf i).2⟩
  have hinv (m : ℕ) : (f m - F) * H ≤ A m + u m * f m * w m ∧
      A m + u m * f m * w m ≤ F * w m := by
    induction m with
    | zero =>
      unfold A
      rw [Finset.range_zero, Finset.sum_empty, zero_add]
      exact ⟨(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf 0).2)
        ((hw 0).1.trans (hw 0).2)).trans (mul_nonneg (huf 0).1 (hw 0).1),
        mul_le_mul_of_nonneg_right (huf 0).2 (hw 0).1⟩
    | succ i ih =>
      have hA : A (i + 1) = A i + (u i - u (i + 1)) * (f i * w i) :=
        Finset.sum_range_succ _ _
      have hu' : 0 ≤ u (i + 1) * w i ∧ u (i + 1) * w i ≤ H :=
        ⟨mul_nonneg (hu _).1 (hw _).1,
          (mul_le_of_le_one_left (hw i).1 (hu _).2).trans (hw i).2⟩
      constructor
      · linarith only [hA, ih.1, mul_le_mul_of_nonneg_right hu'.2 (sub_nonneg.mpr (hdec i)),
          mul_nonneg (huf (i + 1)).1 (sub_nonneg.mpr (hinc i))]
      · linarith only [hA, ih.2, mul_le_mul_of_nonneg_right (huf (i + 1)).2
          (sub_nonneg.mpr (hinc i)), mul_nonneg hu'.1 (sub_nonneg.mpr (hdec i))]
  change |A M| ≤ F * H
  rw [abs_le]
  constructor
  · have hb : u M * f M * w M ≤ f M * H :=
      mul_le_mul (mul_le_of_le_one_left (hf M).1 (hu M).2) (hw M).2 (hw M).1 (hf M).1
    linarith only [(hinv M).1, hb]
  · linarith only [(hinv M).2, mul_nonneg (huf M).1 (hw M).1,
      mul_le_mul_of_nonneg_left (hw M).2 ((hf M).1.trans (hf M).2)]

end RiemannResearch.Analysis.ConreyBaluyot
