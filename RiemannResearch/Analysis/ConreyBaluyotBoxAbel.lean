/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotBoxMass
import RiemannResearch.Analysis.ConreyBaluyotResiduePrimitive
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotWeightedResidue
import RiemannResearch.Analysis.HaarLogWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two successive Abel summations for the paired tent

The first difference in the shift variable factors as a falling step
times a rising ramp. This makes the rectangular discrepancy usable with
a harmonic loss even when the shift range grows with the height.

Source: the moving detector problem and the finite identities in the imported modules.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open TentFourierIntegral HaarLogWindow RiemannResearch.NumberTheory.DivisorIncidence

private theorem box_abel (a f : ℕ → ℝ) (Q : ℕ) :
    ∑ j ∈ Finset.Icc 1 Q, a j * f j =
      (∑ q ∈ Finset.Icc 1 Q, (∑ j ∈ Finset.Icc 1 q, a j) * (f q - f (q + 1))) +
      (∑ j ∈ Finset.Icc 1 Q, a j) * f (Q + 1) := by
  simp_rw [sum_Icc_one]
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := Q) (f := fun i =>
      (∑ j ∈ Finset.range (i + 1), a (j+1)) * (f (i + 1) - f (i + 1+1)))]
    rw [Finset.sum_range_succ, ih]
    ring

def boxRamp (T b q r : ℝ) : ℝ := min 1 (max 0 (b * r / T - q))

theorem tent_step {T b q r : ℝ} (ht : 0 < T) (hb : b ≤ 2) (hq : 0 < q) (hr : 0 < r) :
    tent b (T * q / r) - tent b (T * (q + 1) / r) =
      min (2 / q) (T / r) * boxRamp T b q r := by
  unfold tent boxRamp
  rw [abs_of_pos (by positivity : 0 < T * q / r),
    abs_of_pos (by positivity : 0 < T * (q + 1) / r)]
  by_cases hl : b * r / T ≤ q
  · have h := (div_le_iff₀ ht).mp hl
    rw [max_eq_left (sub_nonpos.mpr hl), min_eq_right zero_le_one, mul_zero,
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))),
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))), sub_zero]
  have hh := (lt_div_iff₀ ht).mp (not_le.mp hl)
  rw [max_eq_right (sub_nonneg.mpr (not_le.mp hl).le),
    min_eq_right ((div_le_div_iff₀ hr hq).mpr (by
      linarith only [hh, mul_le_mul_of_nonneg_right hb hr.le])),
    max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith)))]
  by_cases hu : b * r / T ≤ q + 1
  · have h := (div_le_iff₀ ht).mp hu
    rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))),
      min_eq_right (by linarith : b * r / T - q ≤ 1)]
    field_simp <;> ring
  · have h := (lt_div_iff₀ ht).mp (not_le.mp hu)
    rw [max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith))),
      min_eq_left (by linarith : 1 ≤ b * r / T - q)]
    field_simp <;> ring

private theorem signed_abel {A f w : ℕ → ℝ} {F P : ℝ} (hp : 0 < P)
    (ha : ∀ i, |A i| ≤ P) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F)
    (hd : ∀ i, f (i + 1) ≤ f i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hi : ∀ i, w i ≤ w (i + 1)) (n : ℕ) :
    |∑ i ∈ Finset.range n, (A (i + 1) - A i) * (f i * w i)| ≤ 2 * P * F := by
  let u := fun i => (P - A i) / (2 * P)
  have hu (i : ℕ) : 0 ≤ u i ∧ u i ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_le.mp (ha i)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have h := bounded_phase_product hu hf hd hw hi n
  rw [mul_one] at h
  have he (i : ℕ) : A (i + 1) - A i = (2 * P) * (u i - u (i + 1)) := by
    unfold u
    field_simp <;> ring
  simp_rw [he, mul_assoc (2 * P), ← Finset.mul_sum]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * P)]
  exact mul_le_mul_of_nonneg_left h (by positivity)


private def rowBox (D E r q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ))

private def tentRow (T s b : ℝ) (D E Q r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 Q, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
    ((r : ℝ) ^ (-s) * tent b (T * j / r))

private def stepRow (T s b : ℝ) (D E r q : ℕ) : ℝ :=
  rowBox D E r q * (((r : ℝ) ^ (-s) * min (2 / (q : ℝ)) (T / r)) *
    boxRamp T b q r)

private theorem tentRow_eq {T b : ℝ} (ht : 0 < T) (hb : b ≤ 2)
    (s : ℝ) (D E J r : ℕ) (hr : 0 < r) (hr' : (r : ℝ) ≤ T * J) :
    tentRow T s b D E (2 * J) r =
      ∑ q ∈ Finset.Icc 1 (2 * J), stepRow T s b D E r q := by
  have hz : tent b (T * ((2 * J + 1 : ℕ) : ℝ) / r) = 0 := by
    apply tent_eq_zero_of_le_abs
    apply hb.trans
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [ht, hr']
  unfold tentRow
  rw [box_abel (fun j => classMark D E j r - 1 / ((D * E : ℕ) : ℝ))
    (fun j => (r : ℝ) ^ (-s) * tent b (T * j / r)), hz, mul_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  rw [← mul_sub, Nat.cast_add, Nat.cast_one, tent_step ht hb (by positivity) (by positivity)]
  unfold stepRow rowBox
  ring

private theorem stepRow_bound {T s b c : ℝ} (ht : 0 < T) (hs : 0 < s) (hb : 0 ≤ b)
    (hc0 : 0 < c) {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {q J L : ℕ} (hq : 0 < q) (hj : q ≤ 2 * J) (hl : c ≤ (L : ℝ) + 1) (n : ℕ) :
    |∑ i ∈ Finset.range n, stepRow T s b D E (L + i + 1) q| ≤
      4 * gridMass D E J * c ^ (-s) * (1 / (q : ℝ)) := by
  let A := fun i => boxDeviation D E (L + i) q
  let R := fun i : ℕ => ((L + i + 1 : ℕ) : ℝ)
  let f := fun i => (R i) ^ (-s) * min (2 / (q : ℝ)) (T / R i)
  let w := fun i => boxRamp T b q (R i)
  have hJ : 0 < J := by omega
  have hp : 0 < gridMass D E J := add_pos_of_nonneg_of_pos (boxMass_nonneg _ _) (by positivity)
  have ha (i : ℕ) : |A i| ≤ gridMass D E J := by
    apply (boxDeviation_le hD hE hc _ _).trans
    unfold gridMass
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  have hR (i : ℕ) : c ≤ R i := by
    unfold R
    push_cast
    linarith only [hl, Nat.cast_nonneg (α := ℝ) i]
  have h0 (i) := hc0.trans_le (hR i)
  have hR' (i : ℕ) : R i ≤ R (i + 1) := Nat.cast_le.mpr (by omega)
  have hf (i) : 0 ≤ f i ∧ f i ≤ c ^ (-s) * (2 / (q : ℝ)) := by
    have hi := h0 i
    exact ⟨by unfold f; positivity, mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hc0 (hR i) (neg_nonpos.mpr hs.le))
      (min_le_left _ _) (by positivity) (by positivity)⟩
  have hd (i) : f (i + 1) ≤ f i := by
    have hi := h0 i
    have hi' := h0 (i + 1)
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hi (hR' i) (neg_nonpos.mpr hs.le))
      (min_le_min le_rfl (div_le_div_of_nonneg_left ht.le hi (hR' i)))
      (by positivity) (by positivity)
  have hw (i) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hi (i) : w i ≤ w (i + 1) := by
    unfold w boxRamp
    gcongr
    exact hR' i
  have he (i) : stepRow T s b D E (L + i + 1) q =
      (A (i + 1) - A i) * (f i * w i) := by
    have h : A (i + 1) = A i + rowBox D E (L + i + 1) q := by
      unfold A boxDeviation
      rw [← Nat.add_assoc, sum_Icc_one (L + i + 1), Finset.sum_range_succ, sum_Icc_one (L + i)]
      rfl
    rw [h, add_sub_cancel_left]
    rfl
  simp_rw [he]
  exact (signed_abel hp ha hf hd hw hi n).trans_eq (by ring)

private theorem tentRow_bound {T s b c : ℝ} (ht : 0 < T) (hs : 0 < s)
    (hb : 0 ≤ b) (hb' : b ≤ 2) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J) :
    |∑ i ∈ Finset.range (M - L), tentRow T s b D E (2 * J) (L + i + 1)| ≤
      4 * gridMass D E J * c ^ (-s) * reciprocalMass (2 * J) := by
  have he (i : ℕ) (hi : i ∈ Finset.range (M - L)) :
      tentRow T s b D E (2 * J) (L + i + 1) =
        ∑ q ∈ Finset.Icc 1 (2 * J), stepRow T s b D E (L + i + 1) q := by
    have := Finset.mem_range.mp hi
    exact tentRow_eq ht hb' _ _ _ _ _ (by omega) ((Nat.cast_le.mpr (by omega : L + i + 1 ≤ M)).trans hx)
  rw [Finset.sum_congr rfl he, Finset.sum_comm, reciprocalMass, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun q hq => stepRow_bound ht hs hb hc0 hD hE hc
    (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 hl _

theorem box_tail {T s c : ℝ} (ht : 0 < T) (hs : 0 < s) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J) :
    let F := fun X => ∑ r ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (2 * J),
      (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * classWeight T s r j
    |F M - F L| ≤ 20 * gridMass D E J * c ^ (-s) * reciprocalMass (2 * J) := by
  intro F
  let A (b : ℝ) := ∑ i ∈ Finset.range (M - L), tentRow T s b D E (2 * J) (L + i + 1)
  have he : F M - F L = 4 * A 1 - A 2 := by
    have heq (n : ℕ) : F (L + n) - F L = ∑ i ∈ Finset.range n,
        ∑ j ∈ Finset.Icc 1 (2 * J), (classMark D E j (L + i + 1) - 1 / ((D * E : ℕ) : ℝ)) *
          classWeight T s (L + i + 1) j := by
      unfold F
      rw [sum_Icc_one (L + n), sum_Icc_one L, Finset.sum_range_add, add_sub_cancel_left]
    have h := heq (M - L)
    rw [Nat.add_sub_of_le hm] at h
    unfold A
    rw [h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold tentRow
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold classWeight shiftWeight kernel
    ring
  have ha (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 2) :
      |A b| ≤ 4 * gridMass D E J * c ^ (-s) * reciprocalMass (2 * J) :=
    tentRow_bound ht hs hb hb' hc0 hD hE hc hl hm hx
  have h1 := abs_le.mp (ha 1 (by norm_num) (by norm_num))
  have h2 := abs_le.mp (ha 2 (by norm_num) le_rfl)
  rw [he, abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem residueError_box {T s : ℝ} (ht : 0 < T) (hs : 0 < s)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) {H J X : ℕ} (hH : 1 ≤ H)
    (hx : ⌊T * H⌋₊ ≤ X) (hx' : (X : ℝ) ≤ T * J) :
    |residueError T s J X d e - residueError T s J ⌊T * H⌋₊ d e| ≤
      20 * (T * H) ^ (-s) * reciprocalMass (2 * J) *
        gridMass (d / Nat.gcd d e) (e / Nat.gcd d e) J := by
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hD := Nat.div_pos (Nat.gcd_le_left e hd) hg
  have hE := Nat.div_pos (Nat.gcd_le_right d he) hg
  let L := ⌊T * H⌋₊ / g
  have hl : T * H / (g : ℝ) ≤ (L : ℝ) + 1 := by
    rw [div_le_iff₀ hg0]
    have h : ⌊T * H⌋₊ < (L + 1) * g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self L)
    have h' : (⌊T * H⌋₊ : ℝ) + 1 ≤ ((L : ℝ) + 1) * g := by exact_mod_cast Nat.succ_le_of_lt h
    exact (Nat.lt_floor_add_one _).le.trans h'
  have hm : L ≤ X / g := Nat.div_le_div_right hx
  have h := box_tail ht hs (by positivity) hD hE (Nat.coprime_div_gcd_div_gcd hg)
    hl hm ((Nat.cast_le.mpr (Nat.div_le_self X g)).trans hx')
  unfold residueError
  dsimp only
  rw [reduced_density hd he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (Nat.gcd d e : ℝ) ^ (-s))]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (g : ℝ) ^ (-s))).trans_eq
  have heq : (g : ℝ) ^ (-s) * (T * H / (g : ℝ)) ^ (-s) = (T * H) ^ (-s) := by
    rw [← Real.mul_rpow hg0.le (by positivity), mul_div_cancel₀ _ hg0.ne']
  rw [← heq]
  dsimp only [g]
  ring

#print axioms residueError_box

end RiemannResearch.Analysis.ConreyBaluyot
