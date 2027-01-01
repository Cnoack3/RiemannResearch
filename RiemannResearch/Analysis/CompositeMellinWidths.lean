import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import RiemannResearch.Analysis.CompositeMellinTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic scales for the composite Mellin transfer

Source: the GRH paper in the private research notebook, Notes 458 and 493
and the wider band in the extension, for the choices of parameters.
The arithmetic comparisons are kept as separate inputs.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def buffer (X : ℕ) := Real.exp (small X ^ 2)
def wide (Y : ℕ → ℝ) (X : ℕ) :=
  (X : ℝ) / (Y X * smallDivisor X * buffer X) ^ 2

theorem small_atTop : Tendsto small atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem log_atTop_nat : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem rapid_by_exp {f : ℕ → ℝ}
    (h : ∀ a : ℕ, ∀ᶠ X in atTop,
      |f X| ≤ Real.exp (-((a : ℝ) + 1) * small X)) : Rapid f := by
  intro a
  have h0 : Tendsto (fun X => Real.exp (-small X)) atTop (𝓝 0) := by
    simp only [Real.exp_neg]
    exact (Real.tendsto_exp_atTop.comp small_atTop).inv_tendsto_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
  filter_upwards [h a, log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hx hx'
  change 0 < Real.log X at hx'
  rw [abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_of_pos hx']
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg hx'.le a)).trans ?_
  have hX : Real.log X = Real.exp (small X) := (Real.exp_log hx').symm
  rw [hX, ← Real.exp_nat_mul, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

theorem rapid_buffer : Rapid fun X => 1 / buffer X := by
  apply rapid_by_exp
  intro a
  filter_upwards [small_atTop.eventually (eventually_ge_atTop ((a : ℝ) + 1))] with X hx
  have hs : 0 ≤ small X := by linarith
  unfold buffer
  rw [abs_of_pos (by positivity), one_div, ← Real.exp_neg, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hx hs]

theorem exp_dom_four {s : ℝ} (hs : 6250 ≤ s) : 2 * s ^ 4 ≤ Real.exp s := by
  have h : s / 5 ≤ Real.exp (s / 5) := by linarith [Real.add_one_le_exp (s/5)]
  calc
    _ ≤ (s / 5) ^ 5 := by
      nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ s ^ 4 by positivity)]
    _ ≤ Real.exp (s/5) ^ 5 := pow_le_pow_left₀ (by linarith) h _
    _ = Real.exp s := by rw [← Real.exp_nat_mul]; norm_num; ring_nf

/-- Bounds on the log of the sieve cutoff B. In particular B ≥ K². -/
theorem cut_bounds : ∀ᶠ X : ℕ in atTop,
    2 * small X ^ 2 ≤ Real.log X / (small X * Real.sqrt (Real.log (small X))) ∧
    Real.log X / (small X * Real.sqrt (Real.log (small X))) ≤
      Real.log X / small X / 2 ∧
    Real.log X / small X ≤ Real.log X / 32 := by
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 6250),
    (Real.tendsto_log_atTop.comp small_atTop).eventually (eventually_ge_atTop 4),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hs hlog hx
  change 4 ≤ Real.log (small X) at hlog
  change 0 < Real.log X at hx
  have hs' : 0 < small X := by linarith
  have hr : 2 ≤ Real.sqrt (Real.log (small X)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hr' : Real.sqrt (Real.log (small X)) ≤ small X :=
    Real.sqrt_le_iff.mpr ⟨hs'.le, by nlinarith [Real.log_le_sub_one_of_pos hs']⟩
  refine ⟨?_, ?_, div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith)⟩
  · rw [le_div_iff₀ (mul_pos hs' (by linarith))]
    calc
      _ ≤ 2 * small X ^ 2 * (small X * small X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' hs'.le) (by positivity)
      _ = 2 * small X ^ 4 := by ring
      _ ≤ Real.log X := (exp_dom_four hs).trans_eq (Real.exp_log hx)
  · rw [show Real.log X / small X / 2 = Real.log X / (small X * 2) by ring]
    exact div_le_div_of_nonneg_left hx.le (by positivity)
      (mul_le_mul_of_nonneg_left hr hs'.le)


theorem buffer_one (X : ℕ) : 1 ≤ buffer X :=
  Real.one_le_exp_iff.mpr (sq_nonneg _)

theorem buffer_sq_le : ∀ᶠ X : ℕ in atTop, buffer X ^ 2 ≤ smallDivisor X := by
  filter_upwards [cut_bounds] with X h
  unfold buffer smallDivisor
  rw [sq, ← Real.exp_add, Real.exp_le_exp]
  linarith [h.1]

theorem buffer_le : ∀ᶠ X : ℕ in atTop, buffer X ≤ smallDivisor X := by
  filter_upwards [buffer_sq_le] with X h
  exact le_trans (by nlinarith [buffer_one X]) h

theorem rapid_sieve : Rapid fun X => 1 / smallDivisor X := by
  intro a
  refine squeeze_zero' ?_ ?_ (rapid_buffer a)
  · exact Eventually.of_forall fun X => by unfold smallDivisor; positivity
  · filter_upwards [buffer_le] with X h
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.exp_pos _) h) (by positivity)

/-- The complete exponential majorant from the small-divisor Rankin bound. -/
theorem rapid_rankin (C : ℝ) (hc : 0 ≤ C) :
    Rapid fun X =>
      let s := small X
      Real.exp (-s * Real.sqrt (Real.log s) / 2 +
        C * (s + Real.sqrt s * Real.log s)) := by
  apply rapid_by_exp
  intro a
  let D := 2 * (3 * C + a + 1)
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp small_atTop).eventually
      (eventually_ge_atTop (D^2))] with X hs hD
  change D^2 ≤ Real.log (small X) at hD
  have hs0 : 0 < small X := by linarith
  have hroot : D ≤ Real.sqrt (Real.log (small X)) := by
    exact (Real.le_sqrt (by unfold D; positivity) (by nlinarith)).mpr hD
  have hr := Real.sqrt_pos.mpr hs0
  have hl := Real.log_le_sub_one_of_pos hr
  rw [Real.log_sqrt hs0.le] at hl
  have hmul : Real.sqrt (small X) * Real.log (small X) ≤ 2 * small X := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show Real.log (small X) ≤ 2 * Real.sqrt (small X) by linarith) hr.le,
      Real.sq_sqrt hs0.le]
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  unfold D at hroot
  nlinarith [mul_le_mul_of_nonneg_left hmul hc, mul_le_mul_of_nonneg_left hroot hs0.le]


theorem large_pos : ∀ᶠ X : ℕ in atTop, 0 < (X : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X h
  exact_mod_cast h

def Admissible (Y T : ℕ → ℝ) : Prop :=
  ∀ᶠ X in atTop, 0 < Y X ∧ 1 ≤ T X ∧ T X ≤ wide Y X

theorem strict_gain {Y : ℕ → ℝ} (hy : ∀ᶠ X in atTop, 0 < Y X) :
    ∀ᶠ X in atTop, enlarged Y X * buffer X ^ 2 ≤ wide Y X := by
  filter_upwards [hy, buffer_sq_le] with X h hK
  have hb : 0 < smallDivisor X := Real.exp_pos _
  have hk : 0 < buffer X := Real.exp_pos _
  have he : 0 ≤ enlarged Y X := by unfold enlarged width; positivity
  rw [wide, le_div_iff₀ (by positivity)]
  calc
    _ = enlarged Y X * (Y X * smallDivisor X * buffer X ^ 2) ^ 2 := by ring
    _ ≤ enlarged Y X * (Y X * smallDivisor X * smallDivisor X) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hK (by positivity)) _) he
    _ = X := width_identity X h

theorem buffer_atTop : Tendsto buffer atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_exp_atTop.comp small_atTop)
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 1)] with X h
  exact Real.exp_le_exp.mpr (by nlinarith : small X ≤ small X ^ 2)

theorem original_fits : ∀ᶠ X in atTop, 0 < original X ∧
    1 ≤ radius X ∧ radius X ≤ enlarged original X := by
  filter_upwards [large_pos, cut_bounds] with X hx hc
  have hr : 0 < radius X := Real.exp_pos _
  have h : 0 < original X := by unfold original; positivity
  have hb : 0 < smallDivisor X := Real.exp_pos _
  have hb' : smallDivisor X ^ 2 ≤ radius X := by
    unfold smallDivisor radius
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith [hc.2.1]
  have h1 : 1 ≤ radius X := Real.one_le_exp_iff.mpr (by
    linarith [hc.1, hc.2.1, sq_nonneg (small X)])
  refine ⟨h, h1, ?_⟩
  rw [enlarged, width, le_div_iff₀ (by positivity)]
  calc
    _ = radius X * (original X * smallDivisor X ^ 2) ^ 2 := by ring
    _ ≤ radius X ^ 2 * (original X * radius X) ^ 2 :=
      mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hb' h.le) _) (sq_nonneg _) (sq_nonneg _)
    _ = X := by
      have e : radius X * (original X * radius X) = Real.sqrt X := by
        unfold original
        field_simp
      rw [← mul_pow, e, Real.sq_sqrt hx.le]

theorem alternate_fits : ∀ᶠ X in atTop, 0 < alternate X ∧
    1 ≤ eighth X ∧ eighth X ≤ enlarged alternate X := by
  filter_upwards [large_pos, cut_bounds, log_atTop_nat.eventually
    (eventually_ge_atTop 0)] with X hx hc hl
  change 0 ≤ Real.log X at hl
  have h : 0 < alternate X := Real.exp_pos _
  have hb : 0 < smallDivisor X := Real.exp_pos _
  refine ⟨h, (show 1 ≤ eighth X by unfold eighth; rw [Real.one_le_exp_iff]; positivity), ?_⟩
  rw [enlarged, width, le_div_iff₀ (by positivity)]
  apply le_trans _ (Real.exp_log hx).le
  unfold eighth alternate smallDivisor
  rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring]
  simp only [sq, ← Real.exp_add, Real.exp_le_exp]
  linarith [hc.2.1, hc.2.2]

theorem nested {Y T : ℕ → ℝ}
    (h : ∀ᶠ X in atTop, 0 < Y X ∧ 1 ≤ T X ∧ T X ≤ enlarged Y X) :
    Admissible Y T ∧ Admissible Y (enlarged Y) ∧ Admissible Y (wide Y) := by
  have chain : ∀ᶠ X in atTop, 0 < Y X ∧ 1 ≤ T X ∧ T X ≤ enlarged Y X ∧
      enlarged Y X ≤ wide Y X := by
    filter_upwards [h, strict_gain (h.mono fun _ hx => hx.1)] with X hX hx
    refine ⟨hX.1, hX.2.1, hX.2.2, le_trans ?_ hx⟩
    exact le_mul_of_one_le_right (by linarith [hX.2.1, hX.2.2]) (by
      nlinarith [buffer_one X])
  exact ⟨chain.mono fun _ ⟨a,b,c,d⟩ => ⟨a,b,c.trans d⟩,
    chain.mono fun _ ⟨a,b,c,d⟩ => ⟨a,b.trans c,d⟩,
    chain.mono fun _ ⟨a,b,c,d⟩ => ⟨a,(b.trans c).trans d,le_rfl⟩⟩

theorem band_comparisons {S C : ℝ} {Y T e : ℕ → ℝ}
    (a : Admissible Y T)
    (p : Progressions S C Y T (fun X => Y X * smallDivisor X) e)
    (he : Rapid e) : Comparisons S Y T := by
  refine from_progressions p he rapid_buffer ?_
  filter_upwards [a] with X h
  have hb : 0 < smallDivisor X := Real.exp_pos _
  have hk : 0 < buffer X := Real.exp_pos _
  have hy := h.1
  exact ⟨by positivity, h.2.1, buffer_one X,
    (le_div_iff₀ (by positivity)).mp h.2.2⟩


open Finset
open ArithmeticFunction hiding log

/-- The logarithmic prime sum, for any subfamily of the wheel. -/
theorem log_weight (P : Finset ℕ) {Z : ℝ} (hZ : 1 ≤ Z)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Z) :
    ∑ p ∈ P, Real.log p / p ≤ 8 * Z := by
  have sub : P ⊆ Ioc 0 ⌊Real.exp Z⌋₊ := by
    intro p h
    have h0 : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
    exact mem_Ioc.mpr ⟨(hp p h).pos, Nat.le_floor
      ((Real.log_le_iff_le_exp h0).mp (hz p h))⟩
  have m := (abs_le.mp (Zeta23.Cheb.mertensFirst
    (x := Real.exp Z) (Real.one_le_exp_iff.mpr (by linarith)))).2
  rw [Real.log_exp] at m
  calc
    _ = ∑ p ∈ P, vonMangoldt p / p := by
      refine sum_congr rfl fun p h => ?_
      rw [vonMangoldt_apply_prime (hp p h)]
    _ ≤ ∑ p ∈ Ioc 0 ⌊Real.exp Z⌋₊, vonMangoldt p / p :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity)
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

theorem harmonic_weight (j : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Real.exp j) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ 24 * (j + 1 : ℝ) := by
  induction j generalizing P with
  | zero =>
    simp only [Nat.cast_zero, Real.exp_zero] at hz
    have h : ∑ p ∈ P, (1 : ℝ) / p ≤ 2 * ∑ p ∈ P, Real.log p / p := by
      rw [mul_sum]
      refine sum_le_sum fun p h => ?_
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at hh
      linarith [Real.log_le_log (by norm_num) h2]
    push_cast
    linarith [log_weight P le_rfl hp hz]
  | succ j ih =>
    let A := P.filter fun p : ℕ => Real.log p ≤ Real.exp j
    let B := P.filter fun p : ℕ => ¬ Real.log p ≤ Real.exp j
    have a := ih A (fun p h => hp p (mem_filter.mp h).1)
      (fun p h => (mem_filter.mp h).2)
    have hz' : ∀ p ∈ B, Real.log p ≤ Real.exp ((j : ℝ) + 1) := by
      intro p h
      simpa only [Nat.cast_succ] using hz p (mem_filter.mp h).1
    have b := log_weight B (Real.one_le_exp_iff.mpr (by positivity))
      (fun p h => hp p (mem_filter.mp h).1) hz'
    have b' : ∑ p ∈ B, (1 : ℝ) / p ≤ 24 := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (j : ℝ))
      calc
        _ ≤ ∑ p ∈ B, Real.log p / p := by
          rw [mul_sum]
          refine sum_le_sum fun p h => ?_
          rw [← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (le_of_not_ge (mem_filter.mp h).2) (by positivity)
        _ ≤ _ := by
          rw [Real.exp_add] at b
          nlinarith [mul_le_mul_of_nonneg_left (show Real.exp 1 ≤ 3 by
            linarith [Real.exp_one_lt_d9]) (Real.exp_pos (j : ℝ)).le]
    rw [← sum_filter_add_sum_filter_not P (fun p : ℕ => Real.log p ≤ Real.exp j), Nat.cast_succ]
    change (∑ p ∈ A, (1 : ℝ) / p) + (∑ p ∈ B, (1 : ℝ) / p) ≤ _
    linarith

/-- The squarefree divisor tail, indexed by subsets of the primes of W.
Each subset contributes τ(b)/b = ∏ (2/p) for b the product of the subset. -/
def tail (P : Finset ℕ) (b : ℝ) :=
  ∑ A ∈ P.powerset.filter (fun A : Finset ℕ => b < ∑ p ∈ A, Real.log p),
    ∏ p ∈ A, (2 : ℝ) / p

theorem rankin (P : Finset ℕ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tail P b ≤ Real.exp (-t * b +
      ∑ p ∈ P, 2 / (p : ℝ) * Real.exp (t * Real.log p)) := by
  let f := fun p : ℕ => 2 / (p : ℝ) * Real.exp (t * Real.log p)
  let F := P.powerset.filter (fun A : Finset ℕ => b < ∑ p ∈ A, Real.log p)
  rw [Real.exp_add]
  calc
    _ ≤ Real.exp (-t * b) * ∑ A ∈ F, ∏ p ∈ A, f p := by
      rw [mul_sum]
      refine sum_le_sum fun A h => ?_
      simp only [f, prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
      rw [mul_left_comm, ← Real.exp_add]
      apply le_mul_of_one_le_right (prod_nonneg fun p _ => by positivity)
      rw [Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left (mem_filter.mp h).2.le ht]
    _ ≤ Real.exp (-t * b) * ∑ A ∈ P.powerset, ∏ p ∈ A, f p := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun p _ => by unfold f; positivity
    _ ≤ _ := by
      rw [← prod_one_add, Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact prod_le_prod (fun _ _ => by unfold f; positivity) fun p _ => by
        rw [add_comm]
        exact Real.add_one_le_exp (f p)


theorem tilt_weight (P : Finset ℕ) {s Z : ℝ}
    (hs : 1 ≤ s) (hZ : 1 ≤ Z) (hZ' : Z ≤ Real.exp s)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Z) :
    ∑ p ∈ P, 2 / (p : ℝ) * Real.exp (Real.log s / (2*Z) * Real.log p) ≤
      144 * (s + Real.sqrt s * Real.log s) := by
  have hs0 : 0 < s := by linarith
  have hZ0 : 0 < Z := by linarith
  have hlog := Real.log_nonneg hs
  let t := Real.log s / (2 * Z)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := harmonic_weight ⌈s⌉₊ P hp
    (fun p h => (hz p h).trans (hZ'.trans (Real.exp_le_exp.mpr (Nat.le_ceil s))))
  have h2 := log_weight P hZ hp hz
  have h3 : t * Z = Real.log s / 2 := by unfold t; field_simp
  calc
    _ ≤ ∑ p ∈ P, (2 * (1 / (p : ℝ)) +
        (2 * Real.sqrt s * t) * (Real.log p / p)) := by
      refine sum_le_sum fun p h => ?_
      have hpl : 0 ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast (hp p h).one_le)
      let x := t * Real.log p
      have hx : 0 ≤ x := mul_nonneg ht hpl
      have hu : Real.exp x ≤ Real.sqrt s := by
        rw [← Real.exp_log (Real.sqrt_pos.mpr hs0), Real.log_sqrt hs0.le, Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_left (hz p h) ht).trans_eq h3
      have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hl
      have hx' : Real.exp x ≤ 1 + Real.sqrt s * x := by
        nlinarith [mul_le_mul_of_nonneg_right hu hx]
      calc
        _ ≤ 2 / (p : ℝ) * (1 + Real.sqrt s * x) :=
          mul_le_mul_of_nonneg_left hx' (by positivity)
        _ = _ := by unfold x; ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.sqrt s * t by positivity)
      have h5 : 2 * Real.sqrt s * t * (8 * Z) = 8 * (Real.sqrt s * Real.log s) := by
        rw [show 2 * Real.sqrt s * t * (8 * Z) = 16 * Real.sqrt s * (t * Z) by ring, h3]
        ring
      linarith [Nat.ceil_lt_add_one hs0.le, mul_nonneg (Real.sqrt_nonneg s) hlog]

def wheelPrimes (X : ℕ) := (range (X+1)).filter
  (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ zetaCut X)

def discarded (X : ℕ) := tail (wheelPrimes X) (Real.log (smallDivisor X))

theorem discarded_rapid : Rapid discarded := by
  intro a
  refine squeeze_zero' ?_ ?_ (rapid_rankin 144 (by norm_num) a)
  · exact Eventually.of_forall fun X => mul_nonneg (by positivity)
      (by unfold discarded tail; exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 6250),
    (Real.tendsto_log_atTop.comp small_atTop).eventually (eventually_ge_atTop 4),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hs hl hX
  let s := small X
  let Z := Real.log X / s ^ 2
  have he : Real.exp s = Real.log X := Real.exp_log hX
  change 6250 ≤ s at hs
  change 4 ≤ Real.log s at hl
  change 0 < Real.log X at hX
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < Real.log s := by linarith
  have hz : 1 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity)]
    have hsq : 1 ≤ s^2 := by nlinarith
    rw [← he]
    nlinarith [exp_dom_four hs]
  have hz' : Z ≤ Real.exp s := by
    rw [he]
    exact div_le_self hX.le (by nlinarith)
  have htilt := tilt_weight (wheelPrimes X) (show 1 ≤ s by linarith) hz hz'
    (fun p h => (mem_filter.mp h).2.1)
    (fun p h => (Real.log_le_iff_le_exp (by
      exact_mod_cast (mem_filter.mp h).2.1.pos : 0 < (p : ℝ))).mpr (mem_filter.mp h).2.2)
  have hmain : -(Real.log s / (2 * Z)) * Real.log (smallDivisor X) =
      -s * Real.sqrt (Real.log s) / 2 := by
    unfold smallDivisor
    rw [Real.log_exp]
    change -(Real.log s / (2 * (Real.log X / s ^ 2))) *
      (Real.log X / (s * Real.sqrt (Real.log s))) = _
    have hr := Real.sqrt_pos.mpr hl0
    field_simp
    nlinarith [Real.sq_sqrt hl0.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hZpos : 0 < Z := by linarith
  unfold discarded
  refine (rankin _ _ (show 0 ≤ Real.log s / (2 * Z) by positivity)).trans ?_
  rw [hmain, Real.exp_le_exp]
  exact add_le_add le_rfl htilt


end RiemannResearch.Analysis.CompositeMellinTransfer
