/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EulerCellCancellation
import RiemannResearch.Analysis.EulerCorrectedZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A sharp Dirichlet approximation at a fixed multiple of the height

Source: the moving energy problem. Abel summation of the cell ratios
controls the corrected remainder by a constant times the first omitted
scale. The original Euler estimate is used only at a remote endpoint.
-/
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.EulerCellCancellation
open EulerCorrectedZeta

def corrected (s : ℂ) (n : ℕ) : ℂ :=
  leftApprox s n + node s n * ratio s (n : ℝ)⁻¹

theorem norm_node {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖node s n‖ = (n : ℝ) ^ (-s.re) := by
  rw [node, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), neg_re]

private theorem short_step {s : ℂ} {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (h : 2 * ‖s + 1‖ ≤ n) : ‖s + 1‖ * (m : ℝ)⁻¹ ≤ 1 / 2 := by
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (hn.trans hm)
  rw [← div_eq_mul_inv, div_le_iff₀ hm0]
  linarith only [h, show (n : ℝ) ≤ m by exact_mod_cast hm]

theorem corrected_variation {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (h : 2 * ‖s + 1‖ ≤ n) {m : ℕ} (hm : n ≤ m) :
    ‖corrected s m - corrected s n‖ ≤
      (n : ℝ) ^ (-s.re) * (6 * ‖s + 1‖ * ((n : ℝ)⁻¹ - (m : ℝ)⁻¹)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : 1 ≤ m := hn.trans hm
    have hm2 : 1 ≤ m+1 := by omega
    have hinc := cell_step hs hs1 hm1 (short_step hn hm h)
    have he : corrected s (m+1) - corrected s m =
        node s (m+1) * (ratio s (↑(m+1 : ℕ) : ℝ)⁻¹ - ratio s (m : ℝ)⁻¹) := by
      unfold corrected
      linear_combination hinc
    have hip : (↑(m+1 : ℕ) : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hm1) (by norm_num)
    have hr := ratio_diff hs (inv_pos.mpr (Nat.cast_pos.mpr hm2))
      (inv_pos.mpr (Nat.cast_pos.mpr hm1)) (short_step hn (hm.trans (Nat.le_succ m)) h)
      (short_step hn hm h)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hip)] at hr
    have hb : ‖node s (m+1)‖ ≤ (n : ℝ) ^ (-s.re) := by
      rw [norm_node hm2]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn)
        (by exact_mod_cast hm.trans (Nat.le_succ m)) (by linarith)
    have hd := norm_sub_le (corrected s (m+1) - corrected s m)
      (corrected s n - corrected s m)
    rw [sub_sub_sub_cancel_right, he, norm_mul,
      norm_sub_rev (corrected s n) (corrected s m)] at hd
    refine hd.trans ((add_le_add (mul_le_mul hb hr (norm_nonneg _) (by positivity)) ih).trans_eq ?_)
    ring

private theorem corrected_error {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (h : 2 * ‖s + 1‖ ≤ n) :
    ‖riemannZeta s - corrected s n‖ ≤ (4 + 2 * ‖s‖) * (n : ℝ) ^ (-s.re) := by
  have h0 : 0 < s.re := by linarith
  have hr := ratio_le h0 (inv_pos.mpr (Nat.cast_pos.mpr hn)) (short_step hn le_rfl h)
  have he : riemannZeta s - corrected s n =
      riemannZeta s - zetaApprox n s + node s n * (1 - ratio s (n : ℝ)⁻¹) := by
    unfold corrected leftApprox
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_node hn]
  have hu : ‖1 - ratio s (n : ℝ)⁻¹‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith only [hr]
  refine (add_le_add (value_error hn hs hs1)
    (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
  ring

/-- Uniform corrected Euler truncation, with no loss proportional to the height. -/
theorem height_truncation {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (h : 2 * ‖s + 1‖ ≤ n) :
    ‖riemannZeta s - zetaApprox n s‖ ≤ 6 * (n : ℝ) ^ (-s.re) := by
  have hs0 : 0 < s.re := by linarith
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : Tendsto (fun m : ℕ => (4 + 2 * ‖s‖) * (m : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs0).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4 + 2 * ‖s‖)
  have hc : ‖riemannZeta s - corrected s n‖ ≤ 3 * (n : ℝ) ^ (-s.re) := by
    have hl : Tendsto (fun m : ℕ => (4 + 2 * ‖s‖) * (m : ℝ) ^ (-s.re) +
        3 * (n : ℝ) ^ (-s.re)) atTop (𝓝 (3 * (n : ℝ) ^ (-s.re))) := by
      simpa using ht.add_const (3 * (n : ℝ) ^ (-s.re))
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop n] with m hm
    have hg : 2 * ‖s + 1‖ ≤ (m : ℝ) := h.trans (by exact_mod_cast hm)
    have hd := corrected_variation hs0 hs1 hn h hm
    have hp : 6 * ‖s + 1‖ * ((n : ℝ)⁻¹ - (m : ℝ)⁻¹) ≤ 3 := by
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]
      linarith only [h]
    have hb : ‖corrected s m - corrected s n‖ ≤ 3 * (n : ℝ) ^ (-s.re) :=
      hd.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_comm _ _))
    rw [show riemannZeta s - corrected s n =
      riemannZeta s - corrected s m + (corrected s m - corrected s n) by ring]
    exact (norm_add_le _ _).trans (add_le_add (corrected_error hs hs1 (hn.trans hm) hg) hb)
  have hr := ratio_le hs0 (inv_pos.mpr hn0) (short_step hn le_rfl h)
  have he : riemannZeta s - zetaApprox n s = riemannZeta s - corrected s n +
      node s n * (ratio s (n : ℝ)⁻¹ - 1) := by
    unfold corrected leftApprox
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_node hn]
  have hu : ‖ratio s (n : ℝ)⁻¹ - 1‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith only [hr]
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
  ring

/--
info: 'RiemannResearch.Analysis.EulerCellCancellation.height_truncation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms height_truncation

end RiemannResearch.Analysis.EulerCellCancellation
