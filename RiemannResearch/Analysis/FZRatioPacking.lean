import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Counting near resonances by product height

A uniform version of the rational spacing step from RH/FZPhaseSelberg.md §3.
-/

noncomputable section
open Set
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval

/-- Packing a closed interval allows equality at both endpoints. -/
theorem separated_card {ι : Type*} (J : Finset ι) (x : ι → ℝ) {r L U : ℝ}
    (hr : 0 < r) (h : L ≤ U) (hx : ∀ i ∈ J, x i ∈ Icc L U)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → r ≤ |x i - x j|) :
    (J.card : ℝ) ≤ 1 + (U - L) / r := by
  classical
  suffices he : (J.card : ℝ) * r ≤ r + (U - L) by
    rw [← sub_le_iff_le_add', le_div_iff₀ hr]
    linarith
  by_cases he : J.Nonempty
  · induction J using Finset.strongInductionOn generalizing L with
    | _ J ih =>
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J x he
      let K := J.erase i
      have hc : (K.card : ℝ) + 1 = J.card := by
        exact_mod_cast Finset.card_erase_add_one hi
      have hi' := hx _ hi
      rcases K.eq_empty_or_nonempty with hk | hk
      · rw [hk, Finset.card_empty, Nat.cast_zero] at hc
        rw [← hc]
        linarith [hi'.1, hi'.2]
      have hsub : K ⊆ J := Finset.erase_subset _ _
      have hlo : ∀ j ∈ K, x j ∈ Icc (x i + r) U := by
        intro j hj
        have hs := hsep j (hsub hj) i hi (Finset.mem_erase.mp hj).1
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ (hsub hj)))] at hs
        exact ⟨by linarith, (hx _ (hsub hj)).2⟩
      have hr' : x i + r ≤ U := by
        obtain ⟨k, hmem⟩ := hk
        exact (hlo _ hmem).1.trans (hlo _ hmem).2
      have hrec := ih K (Finset.erase_ssubset hi) hr' hlo
        (fun j hj k hk' => hsep j (hsub hj) k (hsub hk')) hk
      rw [← hc, add_mul]
      linarith [hi'.1]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    linarith

def logRatio (x : ℕ × ℕ) := Real.log x.1 - Real.log x.2

def ratioSize (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) * x.2

/-- Ordering the two cross products bounds the smaller by the geometric mean.
This avoids losing a power of the height at large or small ratios. -/
theorem ratio_gap_pos {x y : ℕ × ℕ} {D : ℝ}
    (hx : 0 < x.1) (hx' : 0 < x.2) (hy : 0 < y.1) (hy' : 0 < y.2)
    (hs : ratioSize x ≤ 4 * D ^ 2) (ht : ratioSize y ≤ 4 * D ^ 2)
    (hne : y.1 * x.2 < x.1 * y.2) :
    1 / (4 * D ^ 2 + 1) ≤ logRatio x - logRatio y := by
  let a := (x.1 : ℝ) * y.2
  let b := (y.1 : ℝ) * x.2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : b + 1 ≤ a := by unfold a b; exact_mod_cast (Nat.succ_le_of_lt hne)
  have hb' : b ≤ 4 * D ^ 2 := by
    have he : a * b = ratioSize x * ratioSize y := by unfold a b ratioSize; ring
    have h := mul_le_mul hs ht (by unfold ratioSize; positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show b ≤ a by linarith) hb.le]
  have he : logRatio x - logRatio y = Real.log (a / b) := by
    rw [Real.log_div ha.ne' hb.ne']
    unfold logRatio a b
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  rw [he]
  refine le_trans (b := 1 / (b + 1)) (one_div_le_one_div_of_le (by positivity) (by linarith)) ?_
  refine le_trans (b := Real.log ((b + 1) / b)) ?_
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hab hb.le))
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < b / (b + 1))
  rw [Real.log_div hb.ne' (by positivity)] at h
  rw [Real.log_div (by positivity) hb.ne']
  linarith only [h, show 1 / (b + 1) + b / (b + 1) = 1 by field_simp; ring]

structure RatioBlock (J : Finset (ℕ × ℕ)) (D : ℝ) : Prop where
  pos : ∀ x ∈ J, 0 < x.1 ∧ 0 < x.2
  size : ∀ x ∈ J, ratioSize x ≤ 4 * D ^ 2
  unique : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x.1 * y.2 ≠ y.1 * x.2

theorem ratio_block_card {J : Finset (ℕ × ℕ)} {D δ v : ℝ} (h : RatioBlock J D)
    (hd : 0 ≤ δ) (hw : ∀ x ∈ J, |logRatio x - v| ≤ δ) :
    (J.card : ℝ) ≤ 1 + 2 * δ * (4 * D ^ 2 + 1) := by
  have hs : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 / (4 * D ^ 2 + 1) ≤ |logRatio x - logRatio y| := by
    intro x hx y hy hne
    obtain ⟨hx1, hx2⟩ := h.pos x hx
    obtain ⟨hy1, hy2⟩ := h.pos y hy
    rcases lt_or_gt_of_ne (h.unique x hx y hy hne) with hlt | hgt
    · rw [abs_sub_comm]
      exact (ratio_gap_pos hy1 hy2 hx1 hx2 (h.size _ hy) (h.size _ hx) hlt).trans (le_abs_self _)
    · exact (ratio_gap_pos hx1 hx2 hy1 hy2 (h.size _ hx) (h.size _ hy) hgt).trans (le_abs_self _)
  refine (separated_card J logRatio (by positivity)
    (show v - δ ≤ v + δ by linarith) ?_ hs).trans_eq ?_
  · intro x hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hw _ hx)
    constructor <;> linarith
  · rw [one_div, div_inv_eq_mul]
    ring

#print axioms ratio_block_card

end RiemannResearch.Analysis.FZInterval
