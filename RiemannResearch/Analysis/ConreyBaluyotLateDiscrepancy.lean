/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth

/-!
# Centered residue discrepancies past a product cutoff

First difference the two exact terminal sums. For small shifts the bounded
primitive now costs the inverse power of the new lower endpoint. For large
shifts retain the decay from the tent's support. Together these give an
additional factor H^(1-2σ) past the product index T H.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

open TentFourierIntegral HaarLogWindow RiemannResearch.NumberTheory.DivisorIncidence

private theorem late_tent {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {s x b c : ℝ} (hs : 0 < s) (hx : 0 < x) (hb : 0 ≤ b) (hc0 : 0 < c)
    (j : ℕ) {L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) :
    let A := fun N : ℕ => ∑ r ∈ Finset.Icc 1 N,
      (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * ((r : ℝ) ^ (-s) * tent b (x / r))
    |A M - A L| ≤ c ^ (-s) * b := by
  intro A
  let R (i : ℕ) : ℝ := ((L + i + 1 : ℕ) : ℝ)
  let u := fun i : ℕ => progressionPhase (D * E) (Nat.chineseRemainder hc 0 j).val (L + i)
  let f := fun i => (R i) ^ (-s)
  let w := fun i => tent b (x / R i)
  have hR (i : ℕ) : c ≤ R i := by
    unfold R
    push_cast
    linarith only [hl, Nat.cast_nonneg (α := ℝ) i]
  have hR' (i : ℕ) : R i ≤ R (i + 1) := Nat.cast_le.mpr (by omega)
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ c ^ (-s) :=
    ⟨Real.rpow_nonneg (hc0.le.trans (hR i)) _,
      Real.rpow_le_rpow_of_nonpos hc0 (hR i) (neg_nonpos.mpr hs.le)⟩
  have hdec (i : ℕ) : f (i + 1) ≤ f i :=
    Real.rpow_le_rpow_of_nonpos (hc0.trans_le (hR i)) (hR' i) (neg_nonpos.mpr hs.le)
  have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ b := by
    unfold w tent
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) hb⟩
  have hinc (i : ℕ) : w i ≤ w (i + 1) := by
    unfold w tent
    rw [abs_of_nonneg (div_nonneg hx.le (hc0.le.trans (hR i))),
      abs_of_nonneg (div_nonneg hx.le (hc0.le.trans (hR (i + 1))))]
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left hx.le (hc0.trans_le (hR i))
      (hR' i)) b) le_rfl
  unfold A
  rw [sum_Icc_one, sum_Icc_one, show M = L + (M - L) by omega, Finset.sum_range_add,
    add_sub_cancel_left]
  apply le_trans _ (bounded_phase_product (u := u)
    (fun _ => progressionPhase_bounds (Nat.mul_pos hD hE) _ _) hf hdec hw hinc (M - L))
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [classMark_difference hD hE hc j (L + i)]
  simp only [u, R, f, w, Nat.add_assoc]

def crtLine (T s : ℝ) (D E j M : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 M, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
    classWeight T s r j

theorem crtLine_late {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {s T c : ℝ} (hs : 0 < s) (ht : 0 < T) (hc0 : 0 < c) {j : ℕ} (hj : 0 < j)
    {L M : ℕ} (hl : c ≤ (L : ℝ) + 1) (hm : L ≤ M) :
    |crtLine T s D E j M - crtLine T s D E j L| ≤ 6 * c ^ (-s) := by
  let x := T * j
  have hx : 0 < x := by unfold x; positivity
  let A (b : ℝ) (N : ℕ) := ∑ r ∈ Finset.Icc 1 N,
    (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) * ((r : ℝ) ^ (-s) * tent b (x / r))
  have he (N : ℕ) : crtLine T s D E j N = 4 * A 1 N - A 2 N := by
    unfold crtLine A
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold classWeight shiftWeight kernel x
    ring
  have ha (b : ℝ) (hb : 0 ≤ b) : |A b M - A b L| ≤ c ^ (-s) * b :=
    late_tent hD hE hc hs hx hb hc0 j hl hm
  have h1 := abs_le.mp (ha 1 (by norm_num))
  have h2 := abs_le.mp (ha 2 (by norm_num))
  rw [he, he, abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

private theorem later_shifts {σ : ℝ} (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    {H : ℕ} (hH : 1 ≤ H) :
    rowPowerTail (2 * σ) H ≤ 2 * (H : ℝ) ^ (1 - 2 * σ) * poleZeta σ := by
  have h1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have ha := (abs_le.mp (rowPowerTail_approx (by linarith : 1 < 2 * σ)
    (by norm_num : 0 < (1 : ℕ)) hH)).2
  rw [Nat.div_one, Nat.cast_one, div_one] at ha
  have hb := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -(2 * σ) ≤ 1 - 2 * σ)
  have hz : 1 / (2 * σ - 1) ≤ poleZeta σ := (weightZeta_power_bounds hs).1
  have hz' : 1 ≤ poleZeta σ := le_trans ((one_le_div (by linarith : 0 < 2 * σ - 1)).mpr
    (by linarith)) hz
  have h0 : 0 ≤ (H : ℝ) ^ (1 - 2 * σ) := by positivity
  rw [div_eq_mul_inv] at ha
  rw [one_div] at hz
  linarith only [ha, hb, mul_le_mul_of_nonneg_left hz h0, mul_le_mul_of_nonneg_left hz' h0]

theorem residueError_late {T σ : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) {H J X : ℕ} (hH : 1 ≤ H) (hj : H ≤ 2 * J)
    (hx : ⌊T * H⌋₊ ≤ X) :
    |residueError T (2 * σ) J X d e - residueError T (2 * σ) J ⌊T * H⌋₊ d e| ≤
      102 * T ^ (-(2 * σ)) * (H : ℝ) ^ (1 - 2 * σ) * poleZeta σ := by
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hD := Nat.div_pos (Nat.gcd_le_left e hd) hg
  have hE := Nat.div_pos (Nat.gcd_le_right d he) hg
  have hc := Nat.coprime_div_gcd_div_gcd hg
  let L := ⌊T * H⌋₊ / g
  let M := X / g
  let s := 2 * σ
  have hm : L ≤ M := Nat.div_le_div_right hx
  have hh : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hl : T * H / (g : ℝ) ≤ (L : ℝ) + 1 := by
    rw [div_le_iff₀ hg0]
    have h : ⌊T * H⌋₊ < (L + 1) * g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self L)
    have h' : (⌊T * H⌋₊ : ℝ) + 1 ≤ ((L : ℝ) + 1) * g := by exact_mod_cast Nat.succ_le_of_lt h
    exact (Nat.lt_floor_add_one _).le.trans h'
  let A := fun j N => crtLine T s (d / g) (e / g) j N
  let F := fun j => (g : ℝ) ^ (-s) * (A j M - A j L)
  have heq : residueError T s J X d e - residueError T s J ⌊T * H⌋₊ d e =
      ∑ j ∈ Finset.Icc 1 (2 * J), F j := by
    unfold residueError
    dsimp only
    rw [reduced_density hd he, Finset.sum_comm,
      Finset.sum_comm (s := Finset.Icc 1 (⌊T * H⌋₊ / Nat.gcd d e)), ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    rfl
  have hshort : |∑ j ∈ Finset.Icc 1 H, F j| ≤
      6 * T ^ (-s) * (H : ℝ) ^ (1 - s) := by
    trans ∑ _ ∈ Finset.Icc 1 H, 6 * (T * H) ^ (-s)
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j h
      unfold F
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (g : ℝ) ^ (-s))]
      have hl' : |A j M - A j L| ≤ 6 * (T * H / (g : ℝ)) ^ (-s) :=
        crtLine_late hD hE hc (by unfold s; linarith) ht (by positivity)
          (Finset.mem_Icc.mp h).1 hl hm
      apply (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (g : ℝ) ^ (-s))).trans_eq
      rw [mul_left_comm, ← Real.mul_rpow hg0.le (by positivity), mul_div_cancel₀ _ hg0.ne']
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Real.mul_rpow ht.le hh.le, sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
    exact le_of_eq (by ring)
  have hlong : |∑ j ∈ Finset.Ioc H (2 * J), F j| ≤
      48 * T ^ (-s) * rowPowerTail s H := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rowPower_segment (by unfold s; linarith : 1 < s) hj) (by positivity : 0 ≤ 48 * T ^ (-s)))
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj'
    have hpos : 0 < j := lt_trans (show 0 < H from hH) (Finset.mem_Ioc.mp hj').1
    have hu (N : ℕ) : |A j N| ≤ 24 * T ^ (-s) * (j : ℝ) ^ (-s) :=
      weighted_kernel_discrepancy hD hE hc (by unfold s; linarith) (by unfold s; linarith)
        ht hpos N
    unfold F
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (g : ℝ) ^ (-s))]
    apply (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr hg) (by unfold s; linarith : -s ≤ 0))).trans
    apply (abs_sub _ _).trans
    linarith only [hu M, hu L]
  have hsplit := Finset.sum_Ioc_consecutive F (Nat.zero_le H) hj
  have hi (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by ext; simp; omega
  rw [hi, hi] at hsplit
  rw [heq, ← hsplit]
  apply (abs_add_le _ _).trans
  have hz : 1 ≤ poleZeta σ := le_trans ((one_le_div (by linarith : 0 < 2 * σ - 1)).mpr
    (by linarith)) (weightZeta_power_bounds hs).1
  unfold s at *
  linarith only [hshort, hlong, mul_le_mul_of_nonneg_left (later_shifts hs hs' hH)
    (by positivity : 0 ≤ T ^ (-(2 * σ))), mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ T ^ (-(2 * σ)) * (H : ℝ) ^ (1 - 2 * σ))]

theorem residueRows_late {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) {H J X : ℕ} (hH : 1 ≤ H) (hj : H ≤ 2 * J)
    (hx : ⌊T * H⌋₊ ≤ X) :
    |residueRows T σ y N J X - residueRows T σ y N J ⌊T * H⌋₊| ≤
      26112 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) * (H : ℝ) ^ (1 - 2 * σ) := by
  let A := ∑ d ∈ Finset.Icc 1 N, |mellinRealCoeff σ y d|
  let Z := poleZeta σ
  have hz : 0 < Z := poleZeta_pos hs
  have h0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : A * Z ≤ 16 * y := mellinRealCoeff_l1 hs hy hw N
  have hi : 1 ≤ (2 * σ - 1) * Z := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 2 * σ - 1)).mp (weightZeta_power_bounds hs).1
  have hb : A ≤ 16 * y * (2 * σ - 1) := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha, mul_le_mul_of_nonneg_left hi hy.le]
  trans A * A * (102 * T ^ (-(2 * σ)) * (H : ℝ) ^ (1 - 2 * σ) * Z)
  · unfold residueRows A
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    rw [← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (residueError_late ht hs hs' (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 hH hj hx)
      (by positivity)
  · have h := mul_le_mul ha hb h0 (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ T ^ (-(2 * σ)) * (H : ℝ) ^ (1 - 2 * σ))]

end RiemannResearch.Analysis.ConreyBaluyot
