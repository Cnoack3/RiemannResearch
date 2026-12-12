/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotResiduePrimitive
import RiemannResearch.Analysis.HaarLogWindow

/-!
# Progression discrepancy for the compact paired kernel

Each tent in K(T j/r) increases with r and vanishes below T j/2.
The decreasing factor r^(-s) may be capped at (T j/2)^(-s).
The resulting progression estimate is uniform in the two divisors,
the terminal point and the offset.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open TentFourierIntegral HaarLogWindow RiemannResearch.NumberTheory.DivisorIncidence

theorem weighted_tent_discrepancy {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {s x b : ℝ} (hs : 0 < s) (hx : 0 < x) (hb : 0 ≤ b) (hb' : b ≤ 2) (j M : ℕ) :
    |∑ r ∈ Finset.Icc 1 M, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
      ((r : ℝ) ^ (-s) * tent b (x / r))| ≤ (x / 2) ^ (-s) * b := by
  let R (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ)
  let u := progressionPhase (D * E) (Nat.chineseRemainder hc 0 j).val
  let f := fun i => (max (x / 2) (R i)) ^ (-s)
  let w := fun i => tent b (x / R i)
  have hR (i : ℕ) : 0 < R i := by unfold R; positivity
  have hR' (i : ℕ) : R i ≤ R (i + 1) := Nat.cast_le.mpr (by omega)
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ (x / 2) ^ (-s) := by
    unfold f
    exact ⟨by positivity,
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_left _ _) (by linarith)⟩
  have hdec (i : ℕ) : f (i + 1) ≤ f i :=
    Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right (hR i)) (max_le_max le_rfl (hR' i))
      (neg_nonpos.mpr hs.le)
  have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ b := by
    unfold w tent
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) hb⟩
  have hinc (i : ℕ) : w i ≤ w (i + 1) := by
    unfold w tent
    rw [abs_of_nonneg (div_nonneg hx.le (hR i).le),
      abs_of_nonneg (div_nonneg hx.le (hR (i + 1)).le)]
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left hx.le (hR i) (hR' i)) b) le_rfl
  have he (i : ℕ) : (R i) ^ (-s) * w i = f i * w i := by
    rcases le_total (x / 2) (R i) with hr | hr
    · rw [show f i = (R i) ^ (-s) by unfold f; rw [max_eq_right hr]]
    have hw0 : w i = 0 := by
      apply tent_eq_zero_of_le_abs
      exact hb'.trans (le_trans ((le_div_iff₀ (hR i)).mpr (by linarith)) (le_abs_self _))
    rw [hw0, mul_zero, mul_zero]
  rw [sum_Icc_one]
  apply le_trans _ (bounded_phase_product (u := u)
    (fun _ => progressionPhase_bounds (Nat.mul_pos hD hE) _ _) hf hdec hw hinc M)
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [classMark_difference hD hE hc j i]
  exact congrArg (fun z => (u i - u (i + 1)) * z) (he i)

theorem weighted_kernel_discrepancy {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    {s T : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2) (ht : 0 < T) {j : ℕ} (hj : 0 < j) (M : ℕ) :
    |∑ r ∈ Finset.Icc 1 M, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
      classWeight T s r j| ≤ 24 * T ^ (-s) * (j : ℝ) ^ (-s) := by
  let x := T * j
  have hx : 0 < x := by unfold x; positivity
  let A (b : ℝ) := ∑ r ∈ Finset.Icc 1 M, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
    ((r : ℝ) ^ (-s) * tent b (x / r))
  have ha (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 2) : |A b| ≤ (x / 2) ^ (-s) * b :=
    weighted_tent_discrepancy hD hE hc (by linarith) hx hb hb' j M
  have he : (∑ r ∈ Finset.Icc 1 M, (classMark D E j r - 1 / ((D * E : ℕ) : ℝ)) *
      classWeight T s r j) = 4 * A 1 - A 2 := by
    unfold A
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold classWeight shiftWeight kernel x
    ring
  rw [he]
  have h2 : (2 : ℝ) ^ s ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs2).trans_eq
    norm_num
  have hx' : (x / 2) ^ (-s) ≤ (T ^ (-s) * (j : ℝ) ^ (-s)) * 4 := by
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
    unfold x
    rw [Real.mul_rpow ht.le (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 := ha 1 (by norm_num) (by norm_num)
  have h2' := ha 2 (by norm_num) le_rfl
  rw [abs_le] at h1 h2' ⊢
  constructor <;> linarith only [h1.1, h1.2, h2'.1, h2'.2, hx']

def reciprocalMass (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)

theorem reciprocalMass_nonneg (N : ℕ) : 0 ≤ reciprocalMass N := by
  unfold reciprocalMass
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem reciprocalMass_le (N : ℕ) : reciprocalMass N ≤ 1 + Real.log N := by
  rw [reciprocalMass, sum_Icc_one]
  apply le_trans _ (harmonic_le_one_add_log N)
  simp [harmonic, one_div]

theorem residueError_le {T s : ℝ} (ht : 0 < T) (hs : 1 ≤ s) (hs2 : s ≤ 2)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (J X : ℕ) :
    |residueError T s J X d e| ≤
      24 * T ^ (-s) * rowPowerHead s (2 * J) * (Nat.gcd d e : ℝ) ^ (-s) := by
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hD := Nat.div_pos (Nat.gcd_le_left e hd) hg
  have hE := Nat.div_pos (Nat.gcd_le_right d he) hg
  have hc := Nat.coprime_div_gcd_div_gcd hg
  unfold residueError
  dsimp only
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (g : ℝ) ^ (-s)), reduced_density hd he,
    Finset.sum_comm, mul_comm _ ((Nat.gcd d e : ℝ) ^ (-s))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rowPowerHead
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j hj => weighted_kernel_discrepancy hD hE hc hs hs2 ht
    (Finset.mem_Icc.mp hj).1 _

end RiemannResearch.Analysis.ConreyBaluyot
