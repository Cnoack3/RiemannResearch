import RiemannResearch.Analysis.FZCommonShift
import Mathlib.Tactic

/-!
# Squared levels with an arbitrarily small loss of exponent

Keep the squared local maxima when integrating the circles. This allows
any rate strictly below the square decay rate of the common translates.
See RH / FZPhaseSelberg.md, Sections 4 and 5.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def levelFactor (C b d H : ℝ) :=
  diskFactor 1 * Real.exp (14 * (4 + 2 * C)) +
  diskFactor (4 * b - d) * Real.exp ((4 + 2 * C) * (2 * (H + 1)) + d)

theorem undo_square {x a A : ℝ} (h : (x * Real.exp a) ^ 2 ≤ A) :
    x ^ 2 ≤ A * Real.exp (-(2 * a)) := by
  rw [mul_pow, sq (Real.exp a), ← Real.exp_add, ← two_mul] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

def SquareLevel (L C d H A : ℝ) (f : ℂ → ℂ) : Prop :=
  1 ≤ A ∧
  (∀ r : ℝ, 1 ≤ r → 256 * r ≤ L → ∀ w : ℂ, ‖w‖ ≤ 7 * r →
    ‖f w‖ ^ 2 + 1 ≤ A * Real.exp (2 * circleCost C * r)) ∧
  ∀ w : ℂ, |w.im| ≤ H → 0 ≤ w.re → 256 * w.re ≤ L →
    ‖f w‖ ^ 2 ≤ A * Real.exp (-d * w.re)

theorem squared_levels {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L C b H M d : ℝ}
    (hc : 0 ≤ C) (hb : 0 < b) (hb' : b ≤ 1) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hd0 : 0 ≤ d) (hd' : d < 4 * b)
    (hl : 256 * (H + 1) ≤ L) (hs : CommonShift J f L C b M) :
    ∃ A : ℤ → ℝ, (∀ j ∈ J, SquareLevel L C d H (A j) (f j)) ∧
      ∑ j ∈ J, A j ≤ 2 * (J.card : ℝ) + levelFactor C b d H * M := by
  let N := ⌊L / 256⌋₊ + 1
  have hL : 256 ≤ L := by linarith
  have hn (n : ℕ) (hn : n < N) : (n : ℝ) ≤ L / 256 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hn)).trans (Nat.floor_le (by linarith))
  have hmem {x : ℝ} (hx : 256 * x ≤ L) : ⌊x⌋₊ < N :=
    Nat.lt_succ_of_le (Nat.floor_mono (by linarith))
  let D := circleCost C
  have hd : 1 ≤ D := by unfold D circleCost; linarith
  have hleft (n : ℕ) (h : n < N) : 2 * (7 * ((n : ℝ) + 1)) ≤ L / 4 := by linarith [hn n h]
  have right (n : ℕ) (h : n < N) (z : ℂ) (hz : ‖z - n‖ ≤ 2 * (H + 1)) : ‖z‖ ≤ L / 4 := by
    have he := norm_sub_norm_le z (n : ℂ)
    rw [Complex.norm_natCast] at he
    linarith [hn n h]
  obtain ⟨U, hu, hu'⟩ := squared_disk_family J f (fun _ => 0) (fun n => 7 * ((n : ℝ) + 1))
    (fun n => -D * n) N (g := 1) (B := M * Real.exp (14 * (4 + 2 * C))) zero_lt_one (by positivity)
    (fun _ => by positivity)
    (fun n h j hj => (hs.1 j hj).mono (closedBall_subset_closedBall (hleft n h)))
    (by
      intro n h z hz
      have he : ‖z‖ = 2 * (7 * ((n : ℝ) + 1)) := by simpa using mem_sphere_iff_norm.mp hz
      refine (hs.2 z (he.le.trans (hleft n h))).trans ?_
      rw [mul_assoc M, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hm
      apply Real.exp_le_exp.mpr
      have hx := growth_shift hc hb hb' 0 (w := z) (R := 2 * (7 * ((n : ℝ) + 1)))
        (by simpa using he.le)
      simp only [Nat.cast_zero, mul_zero, zero_add] at hx
      dsimp [D, circleCost]
      nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)])
  obtain ⟨V, hv, hv'⟩ := squared_disk_family J f (fun n => (n : ℂ)) (fun _ => H + 1)
    (fun n => (d / 2) * ((n : ℝ) + 1)) N (g := 4 * b - d)
    (B := M * Real.exp ((4 + 2 * C) * (2 * (H + 1)) + d))
    (by linarith) (by positivity) (fun _ => by linarith)
    (by
      intro n h j hj
      apply (hs.1 j hj).mono
      intro z hz
      simpa using right n h z (mem_closedBall_iff_norm.mp hz))
    (by
      intro n h z hz
      have he := (mem_sphere_iff_norm.mp hz).le
      refine (hs.2 z (right n h z he)).trans ?_
      rw [mul_assoc M, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hm
      apply Real.exp_le_exp.mpr
      linarith only [growth_shift hc hb hb' n he])
  refine ⟨fun j => U j + V j, ?_, ?_⟩
  · intro j hj
    have hU := (hu j hj).1
    have hV := (hv j hj).1
    refine ⟨by linarith, ?_, ?_⟩
    · intro r hr hR w hw
      have ht := Nat.lt_floor_add_one r
      have hu0 := (hu j hj).2 ⌊r⌋₊ (hmem hR) w (by
        rw [mem_closedBall_iff_norm, sub_zero]; linarith)
      have hu1 : 1 ≤ V j * Real.exp (2 * D * r) :=
        one_le_mul_of_one_le_of_one_le hV (Real.one_le_exp_iff.mpr (by
          have hr' : 0 ≤ r := by linarith
          have hD : 0 ≤ D := by linarith
          positivity))
      rw [add_mul]
      refine add_le_add ((undo_square hu0).trans ?_) hu1
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      change -(2 * (-D*↑⌊r⌋₊)) ≤ 2 * D * r
      linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ r))
        (by linarith : 0 ≤ D)]
    · intro w him hx hy
      have hfl := Nat.floor_le hx
      have ht := Nat.lt_floor_add_one w.re
      have hw : w ∈ closedBall ((⌊w.re⌋₊ : ℕ) : ℂ) (H + 1) := by
        rw [mem_closedBall_iff_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero, abs_of_nonneg (sub_nonneg.mpr hfl)]
        linarith
      have hh' := (hv j hj).2 _ (hmem hy) w hw
      refine (undo_square hh').trans ?_
      refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left ht.le hd0]
  · rw [Finset.sum_add_distrib]
    exact (add_le_add hu' hv').trans_eq (by unfold levelFactor; ring)

#print axioms squared_levels

end RiemannResearch.Analysis.FZInterval
