/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualSelbergInghamSwitch
import RiemannResearch.Analysis.ActualSelbergCurvedFrontier
import RiemannResearch.Analysis.ActualInghamOneLogBand
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ConreyBaluyotDyadicGrid
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing the one-log estimate to dyadic rectangles

Source: the Compact Orbit Selberg transition question. The estimate at
slope one and the curved Ingham estimate are both proved in this project.
The comparison keeps the signed log cost of using either endpoint.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Logarithmic cost of replacing the better of slope one and the curved
Ingham bound by slope a. A negative value is a saving. -/
def selbergLogCost (a T d : ℝ) : ℝ :=
  (a - max 1 (inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d)) * (d * Real.log T)

/-- Exact signed comparison. A fixed tolerance M removes both edges.
At M = 0 the upper inequality is exactly the curved transition. -/
theorem selbergLogCost_gt_iff {T d a M : ℝ} (hT : 1 < T) (hd : 0 < d) :
    M < selbergLogCost a T d ↔
      M < (a - 1) * (d * Real.log T) ∧
      M < (a - inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d) *
        (d * Real.log T) := by
  have hx := mul_pos hd (Real.log_pos hT)
  simp only [selbergLogCost, ← div_lt_iff₀ hx, lt_sub_comm (a := M / (d * Real.log T)), max_lt_iff]

/-- Uniformly in the target slope, the full cost only enters exponentially. -/
theorem actual_count_selbergLogCost :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, ∀ d ∈ Icc (0 : ℝ) (1 / 2), ∀ a : ℝ,
      rightInclusiveCount T (1 / 2 + d) ≤
        K * Real.exp (selbergLogCost a T d) * (T ^ (1 - a * d) * Real.log T) := by
  obtain ⟨K, hK, h⟩ := uniformSelbergDensity_one.joint_ingham_one_log zero_lt_one
  obtain ⟨B, hB, hb⟩ := uniformSelbergDensity_one.all_heights_ge_two zero_le_one (by norm_num)
  refine ⟨max K B, hK.trans_le (le_max_left _ _), ?_⟩
  intro T ht d hd a
  let b := max 1 (inghamOneLogSlope (Real.log (Real.log T) / Real.log T) d)
  have ht₀ : 0 < T := by linarith
  have hL := Real.log_pos (show 1 < T by linarith)
  have hp : Real.exp (selbergLogCost a T d) * T ^ (1 - a * d) = T ^ (1 - b * d) := by
    rw [Real.rpow_def_of_pos ht₀, Real.rpow_def_of_pos ht₀, ← Real.exp_add]
    congr 1
    dsimp [selbergLogCost, b]
    ring
  rw [mul_assoc (max K B), ← mul_assoc (Real.exp _), hp]
  rcases hd.1.eq_or_lt with he | hd'
  · subst d
    have h0 := hb T ht (1 / 2) le_rfl
    simp only [sub_self, mul_zero, sub_zero, Real.rpow_one] at h0
    simp only [add_zero, mul_zero, sub_zero, Real.rpow_one]
    rw [mul_assoc] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have ht' := h T ht d ⟨hd', hd.2⟩
    rw [mul_assoc] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Only the region where both known estimates lose more than a factor
exp M has to be supplied. This holds at every target slope. -/
theorem uniformSelbergDensity_iff_logCost (a M : ℝ) :
    UniformSelbergDensity a ↔ ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧
      ∀ T ≥ H, ∀ d ∈ Icc (0 : ℝ) (1 / 2), M < selbergLogCost a T d →
        rightInclusiveCount T (1 / 2 + d) ≤ C * T ^ (1 - a * d) * Real.log T := by
  constructor
  · rintro ⟨C, H, hc, hh, h⟩
    refine ⟨C, H, hc, hh, ?_⟩
    intro T ht d hd _
    have hs : 1 / 2 + d ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    simpa only [add_sub_cancel_left] using h T ht _ hs
  · rintro ⟨C, H, hc, hh, h⟩
    obtain ⟨K, hk, hknown⟩ := actual_count_selbergLogCost
    refine ⟨max C (K * Real.exp M), max H 2, hc.trans (le_max_left _ _),
      hh.trans_le (le_max_left _ _), ?_⟩
    intro T ht σ hσ
    obtain ⟨hH, hT⟩ := max_le_iff.mp ht
    let d := σ - 1 / 2
    have hd : d ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨sub_nonneg.mpr hσ.1, by dsimp [d]; linarith [hσ.2]⟩
    have hp : 0 ≤ T ^ (1 - a * d) * Real.log T :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
    rw [mul_assoc, ← show 1 / 2 + d = σ by dsimp [d]; ring]
    rw [add_sub_cancel_left]
    rcases lt_or_ge M (selbergLogCost a T d) with hi | hi
    · have hr := h T hH d hd hi
      rw [mul_assoc] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    · exact (hknown T hT d hd a).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) hk.le).trans
          (le_max_right _ _)) hp)

/-- A bound on a single increment suffices wherever a bound on the
whole tail is missing. The geometric price is explicit. -/
private theorem restore_rectangles {u : ℕ → ℝ} {a h C K L : ℝ}
    (hL : 0 ≤ L) (hk : 0 ≤ K) (hc : C ≤ K * (1 - Real.exp (-a * h)))
    (hend : ∀ᶠ k : ℕ in atTop, u k = 0)
    (hstep : ∀ k : ℕ, u k ≤ K * L * Real.exp (-a * (k * h)) ∨
      u k - u (k + 1) ≤ C * L * Real.exp (-a * (k * h))) (k : ℕ) :
    u k ≤ K * L * Real.exp (-a * (k * h)) := by
  by_contra! hbad
  have hfail (n : ℕ) : K * L * Real.exp (-a * ((↑(k + n) : ℝ) * h)) < u (k + n) := by
    induction n with
    | zero => exact hbad
    | succ n ih =>
      have hs := (hstep (k + n)).resolve_left (not_le.mpr ih)
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hL)
        (Real.exp_pos (-a * (((k + n : ℕ) : ℝ) * h))).le
      rw [← Nat.add_assoc k n 1, Nat.cast_add (k + n) 1, Nat.cast_one,
        show -a * ((((k + n : ℕ) : ℝ) + 1) * h) = -a * (((k + n : ℕ) : ℝ) * h) + -a * h by ring,
        Real.exp_add]
      linarith only [hs, ih, hp]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hend
  have hn := hfail N
  rw [hN _ (Nat.le_add_left N k)] at hn
  exact hn.not_ge (by positivity)

/-- The horizontal edge is closed on the left and open on the right.
The time interval is open at T/2 and closed at T. -/
def selbergRectangle (T h : ℝ) (k : ℕ) : ℝ :=
  rightInclusiveWindow (T / 2) T (1 / 2 + k * h / Real.log T) -
  rightInclusiveWindow (T / 2) T (1 / 2 + ((k + 1 : ℕ) : ℝ) * h / Real.log T)

/-- Exact bin count with analytic multiplicity at each zero. -/
theorem selbergRectangle_eq (T h : ℝ) (k : ℕ) (ht : 1 < T) (hh : 0 < h) :
    selbergRectangle T h k =
      realSum T (fun ρ => if T / 2 < ρ.im ∧ 1 / 2 + k * h / Real.log T ≤ ρ.re ∧
        ρ.re < 1 / 2 + ((k + 1 : ℕ) : ℝ) * h / Real.log T then 1 else 0) := by
  have hL := Real.log_pos ht
  have hinc : 1 / 2 + k * h / Real.log T ≤ 1 / 2 + ((k + 1 : ℕ) : ℝ) * h / Real.log T :=
    add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hh.le) hL.le)
  unfold selbergRectangle rightInclusiveWindow realSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h₁ : T / 2 < ρ.im
  · by_cases h₂ : 1 / 2 + ((k + 1 : ℕ) : ℝ) * h / Real.log T ≤ ρ.re
    · simp only [h₁, h₂, hinc.trans h₂, not_lt.mpr h₂, and_true, true_and, if_true,
        if_false, sub_self, mul_zero]
    · simp only [h₁, h₂, lt_of_not_ge h₂, and_true, true_and, if_false, mul_zero, sub_zero]
  · simp [h₁]

private theorem window_le_count {T : ℝ} (ht : 0 < T) (σ : ℝ) :
    rightInclusiveWindow (T / 2) T σ ≤ rightInclusiveCount T σ := by
  rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith)]
  exact sub_le_self _ (rightInclusiveCount_nonneg _ _)

private theorem selberg_at_grid {T : ℝ} (ht : 1 < T) (a x : ℝ) :
    T ^ (1 - a * (x / Real.log T)) * Real.log T =
      T * Real.log T * Real.exp (-a * x) := by
  have hl := Real.log_pos ht
  have he := selberg_power_kernel_eq_exp T a (1 / 2 + x / Real.log T) (zero_lt_one.trans ht)
  rw [add_sub_cancel_left, show -(a * Real.log T) * (x / Real.log T) = -a * x by field_simp] at he
  exact he

/-- Only dyadic heights and one horizontal cell per test are required.
The horizontal mesh h is any fixed positive real. The two unconditional
margins can absorb an arbitrarily large fixed logarithmic loss M. -/
theorem uniformSelbergDensity_iff_dyadic_rectangles {a h : ℝ} (ha : 0 < a) (ha' : a < 2)
    (hh : 0 < h) (M : ℝ) :
    UniformSelbergDensity a ↔ ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧
      ∀ T : ℝ, 2 * H ≤ T → (∃ n : ℕ, T = (2 : ℝ) ^ n) →
      ∀ k : ℕ, k * h ≤ Real.log T / 2 → M < selbergLogCost a T (k * h / Real.log T) →
        selbergRectangle T h k ≤ C * (T * Real.log T) * Real.exp (-a * (k * h)) := by
  constructor
  · rintro ⟨C, H, hc, hH, hs⟩
    refine ⟨C, H, hc, hH, ?_⟩
    intro T ht _ k hk _
    have ht₁ : 1 < T := by linarith
    have hl := Real.log_pos ht₁
    have hσ : 1 / 2 + k * h / Real.log T ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨le_add_of_nonneg_right (by positivity), by
        have hu := (div_le_iff₀ hl).mpr (show k * h ≤ (1 / 2) * Real.log T by linarith)
        linarith⟩
    have hd := hs T (by linarith) _ hσ
    rw [add_sub_cancel_left, mul_assoc, selberg_at_grid ht₁, ← mul_assoc C] at hd
    exact (sub_le_self _ (rightInclusiveWindow_nonneg _ _ _)).trans
      ((window_le_count (zero_lt_one.trans ht₁) _).trans hd)
  · rintro ⟨C, H, hc, hH, hw⟩
    obtain ⟨D, hd, hknown⟩ := actual_count_selbergLogCost
    let K := max (D * Real.exp M) (C / (1 - Real.exp (-a * h)))
    have hk : 0 ≤ K := (mul_pos hd (Real.exp_pos M)).le.trans (le_max_left _ _)
    have hden : 0 < 1 - Real.exp (-a * h) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hh))
    have hck : C ≤ K * (1 - Real.exp (-a * h)) :=
      (div_le_iff₀ hden).mp (le_max_right _ _)
    apply ConreyBaluyot.uniformSelbergDensity_of_powerTwoBlocks ha.le ha'
    refine ⟨K * Real.exp (a * h), H, by positivity, hH, ?_⟩
    intro T ht hdy σ hσ
    have ht₂ : 2 ≤ T := by linarith
    have ht₁ : 1 < T := by linarith
    have ht₀ := zero_lt_one.trans ht₁
    have hl := Real.log_pos ht₁
    let u := fun k : ℕ => rightInclusiveWindow (T / 2) T (1 / 2 + k * h / Real.log T)
    have hend (k : ℕ) (hx : Real.log T / 2 < k * h) : u k = 0 := by
      have hu : 1 < 1 / 2 + k * h / Real.log T := by
        have hu := (lt_div_iff₀ hl).mpr (show (1 / 2) * Real.log T < k * h by linarith)
        linarith
      unfold u rightInclusiveWindow realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hno : ¬ (T / 2 < ρ.im ∧ 1 / 2 + k * h / Real.log T ≤ ρ.re) :=
        fun hy => (not_le_of_gt (((mem_cutoff.mp hρ).1.2.2).trans hu)) hy.2
      simp only [if_neg hno, mul_zero]
    have hev : ∀ᶠ k : ℕ in atTop, u k = 0 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.log T / 2 / h)]
        with k hkt
      exact hend k ((div_lt_iff₀ hh).mp hkt)
    have hstep (k : ℕ) : u k ≤ K * (T * Real.log T) * Real.exp (-a * (k * h)) ∨
        u k - u (k + 1) ≤ C * (T * Real.log T) * Real.exp (-a * (k * h)) := by
      rcases le_or_gt (k * h) (Real.log T / 2) with hlk | hlk
      · rcases lt_or_ge M (selbergLogCost a T (k * h / Real.log T)) with hm | hm
        · exact Or.inr (hw T ht hdy k hlk hm)
        have hdk : k * h / Real.log T ∈ Icc (0 : ℝ) (1 / 2) :=
          ⟨by positivity, (div_le_iff₀ hl).mpr (by linarith)⟩
        have hk' := hknown T ht₂ _ hdk a
        rw [selberg_at_grid ht₁, ← mul_assoc (D * _)] at hk'
        have hdk' : D * Real.exp (selbergLogCost a T (k * h / Real.log T)) ≤ K :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) hd.le).trans (le_max_left _ _)
        exact Or.inl (((window_le_count ht₀ _).trans hk').trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdk' (by positivity))
            (Real.exp_pos _).le))
      · left
        rw [hend k hlk]
        positivity
    let x := (σ - 1 / 2) * Real.log T
    let k := ⌊x / h⌋₊
    have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hσ.1) hl.le
    have hkx : (k : ℝ) * h ≤ x := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))
    have hxk : x < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    have hs : 1 / 2 + k * h / Real.log T ≤ σ := by
      have hh' := (div_le_iff₀ hl).mpr hkx
      linarith
    have hu := restore_rectangles (mul_pos ht₀ hl).le hk hck hev hstep k
    have he : Real.exp (-a * (k * h)) ≤ Real.exp (a * h) *
        Real.exp (-(a * Real.log T) * (σ - 1 / 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold x at hxk
      linarith only [mul_le_mul_of_nonneg_left hxk.le ha.le]
    apply ((rightInclusiveWindow_antitone _ _ hs).trans hu).trans
    rw [mul_assoc (K * Real.exp _), selberg_power_kernel_eq_exp T a σ ht₀]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K * (T * Real.log T))).trans_eq
      (by ring)

/-- The exact upper endpoint for positive displacement is evaluated at
the discounted slope a - M / (d log T). The test interval is empty unless
that slope exceeds one. -/
theorem selbergLogCost_gt_iff_transition {T d a M : ℝ} (hT : 1 < Real.log T)
    (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) :
    let b := a - M / (d * Real.log T)
    M < selbergLogCost a T d ↔ 1 < b ∧ d < selbergTransitionDisplacement b T := by
  intro b
  have hp := mul_pos hd.1 (zero_lt_one.trans hT)
  rw [selbergLogCost, ← div_lt_iff₀ hp, lt_sub_comm, max_lt_iff]
  constructor
  · rintro ⟨hb, hi⟩
    exact ⟨hb, (inghamOneLogSlope_compare_transition (zero_lt_one.trans hb) hT hd).1.mp hi⟩
  · rintro ⟨hb, hi⟩
    exact ⟨hb, (inghamOneLogSlope_compare_transition (zero_lt_one.trans hb) hT hd).1.mpr hi⟩

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergLogCost_gt_iff_transition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selbergLogCost_gt_iff_transition

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.actual_count_selbergLogCost'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_count_selbergLogCost

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_iff_logCost'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_iff_logCost

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergRectangle_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selbergRectangle_eq

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_iff_dyadic_rectangles'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_iff_dyadic_rectangles

end RiemannResearch.Analysis.ActualZeroOrdinate
