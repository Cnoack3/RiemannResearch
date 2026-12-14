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
a harmonic loss for positive s. For s ≥ 1 the support condition Tq ≤ 2r
allows us to sum the caps by differences of c/(c+Tq), removing that loss.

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

private theorem stepRow_bound {T s b c : ℝ} (ht : 0 < T) (hs : 0 < s) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc0 : 0 < c) {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {q J L : ℕ} (hq : 0 < q) (hj : q ≤ 2 * J) (hl : c ≤ (L : ℝ) + 1)
    (F : ℝ) (hF : ∀ r : ℝ, c ≤ r → T * q ≤ 2 * r →
      r ^ (-s) * min (2 / (q : ℝ)) (T / r) ≤ F) (n : ℕ) :
    |∑ i ∈ Finset.range n, stepRow T s b D E (L + i + 1) q| ≤
      2 * gridMass D E J * F := by
  let A := fun i => boxDeviation D E (L + i) q
  let R := fun i : ℕ => ((L + i + 1 : ℕ) : ℝ)
  let U := fun i => max (R i) (T * q / 2)
  let f := fun i => (U i) ^ (-s) * min (2 / (q : ℝ)) (T / U i)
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
  have hu (i) : c ≤ U i := (hR i).trans (le_max_left _ _)
  have hf (i) : 0 ≤ f i ∧ f i ≤ F := by
    have hi := hc0.trans_le (hu i)
    have hj : T * q / 2 ≤ U i := le_max_right _ _
    exact ⟨by unfold f; positivity, hF _ (hu i) (by linarith only [hj])⟩
  have hd (i) : f (i + 1) ≤ f i := by
    have hi := hc0.trans_le (hu i)
    have hi' := hc0.trans_le (hu (i + 1))
    have hstep : U i ≤ U (i + 1) := max_le_max (hR' i) le_rfl
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hi hstep (neg_nonpos.mpr hs.le))
      (min_le_min le_rfl (div_le_div_of_nonneg_left ht.le hi hstep))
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
    change rowBox D E (L + i + 1) q * ((R i ^ (-s) * min (2 / (q : ℝ)) (T / R i)) * w i) = _
    by_cases hh : T * q / 2 ≤ R i
    · unfold f U
      rw [max_eq_left hh]
    have hz : w i = 0 := by
      have hlow : b * R i / T ≤ q := (div_le_iff₀ ht).mpr (by
        linarith only [not_le.mp hh, mul_le_mul_of_nonneg_right hb' (h0 i).le])
      unfold w boxRamp
      rw [max_eq_left (sub_nonpos.mpr hlow), min_eq_right zero_le_one]
    simp only [hz, mul_zero]
  simp_rw [he]
  exact signed_abel hp ha hf hd hw hi n

private theorem tentRow_bound {T s b c : ℝ} (ht : 0 < T) (hs : 0 < s)
    (hb : 0 ≤ b) (hb' : b ≤ 2) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J)
    (P : ℕ → ℝ) (hP : ∀ q : ℕ, 0 < q → ∀ r : ℝ, c ≤ r → T * q ≤ 2 * r →
      r ^ (-s) * min (2 / (q : ℝ)) (T / r) ≤ P q) :
    |∑ i ∈ Finset.range (M - L), tentRow T s b D E (2 * J) (L + i + 1)| ≤
      2 * gridMass D E J * (∑ q ∈ Finset.Icc 1 (2 * J), P q) := by
  have he (i : ℕ) (hi : i ∈ Finset.range (M - L)) :
      tentRow T s b D E (2 * J) (L + i + 1) =
        ∑ q ∈ Finset.Icc 1 (2 * J), stepRow T s b D E (L + i + 1) q := by
    have := Finset.mem_range.mp hi
    exact tentRow_eq ht hb' _ _ _ _ _ (by omega)
      ((Nat.cast_le.mpr (by omega : L + i + 1 ≤ M)).trans hx)
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun q hq => stepRow_bound ht hs hb hb' hc0 hD hE hc
    (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 hl _ (hP q (Finset.mem_Icc.mp hq).1) _

private theorem box_tail_cap {T s c : ℝ} (ht : 0 < T) (hs : 0 < s) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J)
    (P : ℕ → ℝ) (hP : ∀ q : ℕ, 0 < q → ∀ r : ℝ, c ≤ r → T * q ≤ 2 * r →
      r ^ (-s) * min (2 / (q : ℝ)) (T / r) ≤ P q) :
    let F := fun X => ∑ r ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (2 * J),
      (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * classWeight T s r j
    |F M - F L| ≤ 10 * gridMass D E J * (∑ q ∈ Finset.Icc 1 (2 * J), P q) := by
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
      |A b| ≤ 2 * gridMass D E J * (∑ q ∈ Finset.Icc 1 (2 * J), P q) :=
    tentRow_bound ht hs hb hb' hc0 hD hE hc hl hm hx P hP
  have h1 := abs_le.mp (ha 1 (by norm_num) (by norm_num))
  have h2 := abs_le.mp (ha 2 (by norm_num) le_rfl)
  rw [he, abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem box_tail {T s c : ℝ} (ht : 0 < T) (hs : 0 < s) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J) :
    let F := fun X => ∑ r ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (2 * J),
      (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * classWeight T s r j
    |F M - F L| ≤ 20 * gridMass D E J * c ^ (-s) * reciprocalMass (2 * J) := by
  intro F
  apply (box_tail_cap ht hs hc0 hD hE hc hl hm hx
    (fun q => c ^ (-s) * (2 / (q : ℝ))) (by
      intro q hq r hr _
      have hr' := hc0.trans_le hr
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hc0 hr (neg_nonpos.mpr hs.le))
        (min_le_left _ _) (by positivity) (by positivity))).trans_eq
  unfold reciprocalMass
  simp_rw [show ∀ q : ℕ, c ^ (-s) * (2 / (q : ℝ)) =
    (2 * c ^ (-s)) * (1 / (q : ℝ)) from fun _ => by ring, ← Finset.mul_sum]
  ring

private def boxStep (T c : ℝ) (q : ℕ) : ℝ :=
  c / (c + T * ((q : ℝ) - 1)) - c / (c + T * q)

private theorem boxStep_sum {T c : ℝ} (ht : 0 < T) (hc : 0 < c) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, boxStep T c q ≤ 1 := by
  rw [sum_Icc_one]
  have he (i : ℕ) : boxStep T c (i + 1) =
      c / (c + T * i) - c / (c + T * ((i + 1 : ℕ) : ℝ)) := by
    simp [boxStep]
  simp_rw [he]
  rw [Finset.sum_range_sub' (fun n : ℕ => c / (c + T * n)), Nat.cast_zero, mul_zero,
    add_zero, div_self hc.ne']
  exact sub_le_self _ (by positivity)

private theorem boxStep_cap {T s c : ℝ} (ht : 0 < T) (hs : 1 ≤ s) (hc : 0 < c)
    (q : ℕ) (hq : 0 < q) (r : ℝ) (hr : c ≤ r) (hu : T * q ≤ 2 * r) :
    r ^ (-s) * min (2 / (q : ℝ)) (T / r) ≤ 9 * c ^ (-s) * boxStep T c q := by
  have hr0 := hc.trans_le hr
  have hp : r ^ (-s) ≤ c ^ (-s) * (c / r) := by
    have hh := Real.rpow_le_rpow_of_nonpos hc hr (sub_nonpos.mpr hs)
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_add hc, Real.rpow_one,
      Real.rpow_one] at hh
    rw [← mul_div_assoc, le_div_iff₀ hr0]
    linarith only [hh]
  let A := c + T * ((q : ℝ) - 1)
  let B := c + T * q
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hA : 0 < A := add_pos_of_pos_of_nonneg hc (mul_nonneg ht.le (sub_nonneg.mpr hq'))
  have hB : 0 < B := by unfold B; positivity
  have hd : B - A = T := by unfold A B; ring
  have he : boxStep T c q = c * T / (A * B) := by
    change c / A - c / B = _
    rw [div_sub_div _ _ hA.ne' hB.ne', mul_comm A c, ← mul_sub, hd]
  have hb : B ≤ 3 * r := by unfold B; linarith only [hr, hu]
  have ha : A ≤ 3 * r := by linarith only [hb, ht, hd]
  have hm := mul_le_mul ha hb hB.le (by positivity)
  have hstep : c / r * (T / r) ≤ 9 * boxStep T c q := by
    rw [he, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c * T)]
  calc
    _ ≤ c ^ (-s) * (c / r) * (T / r) :=
      mul_le_mul hp (min_le_right _ _) (by positivity) (by positivity)
    _ = c ^ (-s) * (c / r * (T / r)) := by ring
    _ ≤ c ^ (-s) * (9 * boxStep T c q) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by ring

theorem box_tail_sharp {T s c : ℝ} (ht : 0 < T) (hs : 1 ≤ s) (hc0 : 0 < c)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {J L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) (hx : (M : ℝ) ≤ T * J) :
    let F := fun X => ∑ r ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (2 * J),
      (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * classWeight T s r j
    |F M - F L| ≤ 90 * gridMass D E J * c ^ (-s) := by
  intro F
  apply (box_tail_cap ht (by linarith : 0 < s) hc0 hD hE hc hl hm hx
    (fun q => 9 * c ^ (-s) * boxStep T c q) (boxStep_cap ht hs hc0)).trans
  rw [← Finset.mul_sum]
  have hg : 0 ≤ gridMass D E J := add_nonneg (boxMass_nonneg _ _) (by positivity)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (boxStep_sum ht hc0 (2*J)) (by positivity :
      0 ≤ 9 * c ^ (-s))) (by positivity : 0 ≤ 10 * gridMass D E J)).trans_eq (by ring)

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

theorem residueError_box_sharp {T s : ℝ} (ht : 0 < T) (hs : 1 ≤ s)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) {H J X : ℕ} (hH : 1 ≤ H)
    (hx : ⌊T * H⌋₊ ≤ X) (hx' : (X : ℝ) ≤ T * J) :
    |residueError T s J X d e - residueError T s J ⌊T * H⌋₊ d e| ≤
      90 * (T * H) ^ (-s) *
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
  have h := box_tail_sharp ht hs (by positivity) hD hE (Nat.coprime_div_gcd_div_gcd hg)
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
#print axioms residueError_box_sharp

end RiemannResearch.Analysis.ConreyBaluyot
