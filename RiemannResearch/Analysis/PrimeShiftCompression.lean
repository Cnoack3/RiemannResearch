import RiemannResearch.Analysis.PrimeShiftBlaschke
import RiemannResearch.NumberTheory.DivisorEscapePrimeTail
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-!
# Uniform absolute approximation of the dyadic probe

Source: user-provided inverse Mellin–Fourier rigidity program at zero
log-frequency. The order chosen below cancels both the linear and
quadratic errors per factor. Prime sparsity then makes the sum of the
absolute errors vanish. No lower bound for the probe is assumed here.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.PrimeShift

/-- A single factor in the variable m = j+1. -/
def stepRatio (p m : ℕ) : ℝ := ((p:ℝ)+1-m) / (p+1+m:ℝ)

theorem step_defect (p m : ℕ) :
    ratio p * stepRatio p m - stepRatio p (m+1) =
    2*(m:ℝ)*(m+1)/(((p:ℝ)+2)*(p+1+m:ℝ)*(p+2+m:ℝ)) := by
  unfold stepRatio ratio
  push_cast
  field_simp
  ring

theorem step_error {p : ℕ} (hp : 0 < p) (m : ℕ) :
    0 ≤ ratio p ^ m - stepRatio p m ∧
    ratio p ^ m - stepRatio p m ≤ 2*(m:ℝ)^3/(p:ℝ)^3 := by
  induction m with
  | zero => simp [stepRatio, div_self (by positivity : (p:ℝ)+1 ≠ 0)]
  | succ m ih =>
    have he : ratio p ^ (m+1) - stepRatio p (m+1) =
        ratio p * (ratio p ^ m - stepRatio p m) +
        2*(m:ℝ)*(m+1)/(((p:ℝ)+2)*(p+1+m:ℝ)*(p+2+m:ℝ)) := by
      rw [← step_defect, pow_succ]
      ring
    obtain ⟨a,b⟩ := ratio_mem hp
    have h : (p:ℝ)^3 ≤ ((p:ℝ)+2)*(p+1+m:ℝ)*(p+2+m:ℝ) := by
      rw [pow_succ, sq]
      have a1 : (p:ℝ) ≤ p+2 := by linarith
      have a2 : (p:ℝ) ≤ p+1+m := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have a3 : (p:ℝ) ≤ p+2+m := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3
        (by positivity) (by positivity)
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg a.le ih.1) (by positivity)
    · refine (add_le_add ((mul_le_of_le_one_left ih.1 b.le).trans ih.2)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h)).trans ?_
      rw [← add_div]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem step_relative {p m : ℕ} (hp : 0 < p) (hm : m ≤ p + 1) :
    ratio p ^ m - stepRatio p m ≤ 64 * (m:ℝ)^3 / (p:ℝ)^3 * ratio p ^ m := by
  have hp' : 0 < (p:ℝ) := by positivity
  have h := step_error hp m
  rcases le_or_gt (4*(m:ℝ)) p with hl | hl
  · have he : 1 / 2 ≤ stepRatio p m := by
      rw [stepRatio, le_div_iff₀ (by positivity)]
      linarith
    have g := mul_le_mul_of_nonneg_left (he.trans (sub_nonneg.mp h.1))
      (show 0 ≤ 64*(m:ℝ)^3 / (p:ℝ)^3 by positivity)
    refine h.2.trans (le_trans ?_ g)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [show 0 ≤ (m:ℝ)^3 by positivity]
  · have e : 0 ≤ stepRatio p m := by
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (by positivity)
    have g : 1 ≤ 64*(m:ℝ)^3 / (p:ℝ)^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ hp'.le hl.le 3]
    exact (sub_le_self _ e).trans (le_mul_of_one_le_left (by unfold ratio; positivity) g)

/-- Total Mellin exponent of the linear terms of the first N factors. -/
def order : ℕ → ℕ
  | 0 => 0
  | n+1 => order n + (n+2)

theorem order_eq (n : ℕ) : 2 * order n = n * (n+3) := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    rw [order]
    nlinarith

theorem blade_approx {p : ℕ} (hp : 0 < p) (n : ℕ) :
    0 ≤ ratio p ^ order n - blade n (ratio p) ∧
    ratio p ^ order n - blade n (ratio p) ≤
      128 * (order n:ℝ)^2 / (p:ℝ)^3 * ratio p ^ order n := by
  induction n with
  | zero => simp [order, blade]
  | succ n ih =>
    have e : ratio p ^ order (n+1) - blade (n+1) (ratio p) =
        (ratio p ^ order n - blade n (ratio p)) * ratio p ^ (n+2) +
        blade n (ratio p) * (ratio p ^ (n+2) - stepRatio p (n+2)) := by
      rw [order, pow_add, blade_step, stepRatio]
      push_cast
      ring
    have hb := blade_nonneg hp n
    have hr := (ratio_mem hp).1
    have hg := step_error hp (n+2)
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg ih.1 (by positivity)) (mul_nonneg hb hg.1)
    have hu : blade n (ratio p) * (ratio p ^ (n+2) - stepRatio p (n+2)) ≤
        ratio p ^ order n * (64 * ((n+2:ℕ):ℝ)^3 / (p:ℝ)^3 * ratio p ^ (n+2)) := by
      rcases le_or_gt p n with hl | hl
      · rw [blade_kills hp hl, zero_mul]
        positivity
      · exact mul_le_mul (sub_nonneg.mp ih.1) (step_relative hp (by omega)) hg.1 (by positivity)
    refine (add_le_add (mul_le_mul_of_nonneg_right ih.2 (by positivity)) hu).trans ?_
    have he : 2 * (order n:ℝ) = (n:ℝ) * (n+3) := by exact_mod_cast order_eq n
    have hs : 128*(order n:ℝ)^2 + 64*((n+2:ℕ):ℝ)^3 ≤ 128*(order (n+1):ℝ)^2 := by
      rw [order]
      push_cast
      have hn : 0 ≤ (n:ℝ) := by positivity
      nlinarith only [show 0 ≤ (n:ℝ)^3 by positivity, sq_nonneg (n:ℝ), hn, he,
        congrArg (fun x : ℝ => x*n) he]
    have h := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hs (show 0 ≤ (p:ℝ)^3 by positivity))
      (show 0 ≤ ratio p ^ order (n+1) by positivity)
    rw [order, pow_add] at h ⊢
    convert h using 1 <;> ring

theorem fifth_bound {p : ℕ} (hp : 2 ≤ p) (X : ℕ) :
    ((X:ℝ)/p)^5 * ratio p ^ X ≤ 3125 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hr : ratio p ≤ Real.exp (-1/(p:ℝ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold ratio
    field_simp
    linarith
  have h : ratio p ^ X ≤ Real.exp (-((X:ℝ)/p)) := by
    have g := pow_le_pow_left₀ (by unfold ratio; positivity) hr X
    rw [← Real.exp_nat_mul] at g
    rw [show -((X:ℝ)/p) = (X:ℝ)*(-1/(p:ℝ)) by ring]
    exact g
  have ha : (X:ℝ)/p ≤ 5 * Real.exp ((X:ℝ)/p/5) := by
    linarith [Real.add_one_le_exp ((X:ℝ)/p/5)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 5) h
    (by unfold ratio; positivity) (by positivity)).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  norm_num [show (5:ℝ)*((X:ℝ)/p/5) + -((X:ℝ)/p) = 0 by ring]

def compressed (X n : ℕ) : ℝ := (X:ℝ)^2 * mode X n (X - order n)

theorem atom_error {X n p : ℕ} (hX : 0 < X) (hp : 2 ≤ p) (hn : order n ≤ X) :
    let v := (X:ℝ)^2 * (weight p * ratio p ^ (X - order n) * blade n (ratio p))
    0 ≤ atom X p - v ∧ atom X p - v ≤ 400000 / (X:ℝ) := by
  have hx : 0 < (X:ℝ) := by positivity
  have hp' : 0 < p := by omega
  have hpc : 0 < (p:ℝ) := by positivity
  have hr := (ratio_mem hp').1
  have hi := blade_approx hp' n
  have hpow : ratio p ^ (X - order n) * ratio p ^ order n = ratio p ^ X := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  dsimp only
  rw [atom, show (X:ℝ)^2 * (weight p * ratio p ^ X) -
      (X:ℝ)^2 * (weight p * ratio p ^ (X - order n) * blade n (ratio p)) =
      ((X:ℝ)^2 * weight p * ratio p ^ (X - order n)) *
        (ratio p ^ order n - blade n (ratio p)) by
          linear_combination -(X:ℝ)^2 * weight p * hpow]
  refine ⟨mul_nonneg (by unfold weight; positivity) hi.1, ?_⟩
  have hw : weight p ≤ 1 / (p:ℝ)^2 := by
    unfold weight
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hle : (order n:ℝ) ≤ X := by exact_mod_cast hn
  have hg := mul_le_mul_of_nonneg_left hi.2
    (show 0 ≤ (X:ℝ)^2 * weight p * ratio p ^ (X - order n) by unfold weight; positivity)
  refine hg.trans ?_
  calc
    _ = (X:ℝ)^2 * weight p * (128 * (order n:ℝ)^2 / (p:ℝ)^3) * ratio p ^ X := by
      linear_combination (X:ℝ)^2 * weight p * (128 * (order n:ℝ)^2 / (p:ℝ)^3) * hpow
    _ ≤ (X:ℝ)^2 * (1/(p:ℝ)^2) * (128 * (X:ℝ)^2 / (p:ℝ)^3) * ratio p ^ X := by
      gcongr
    _ = (128 / (X:ℝ)) * (((X:ℝ)/p)^5 * ratio p ^ X) := by field_simp
    _ ≤ (128 / (X:ℝ)) * 3125 :=
      mul_le_mul_of_nonneg_left (fifth_bound hp X) (by positivity)
    _ = _ := by ring

theorem compressed_error {X n : ℕ} (hX : 0 < X) (hn : order n ≤ X) :
    0 ≤ probe X - compressed X n ∧
      probe X - compressed X n ≤ (X.primeCounting:ℝ) * (400000 / X) := by
  rw [probe_eq, compressed, mode, mul_sum, ← sum_sub_distrib]
  have h (p : ℕ) (hp : p ∈ starts X) :=
    atom_error hX ((mem_starts X p).mp hp).1.1.two_le hn
  refine ⟨sum_nonneg fun p hp => (h p hp).1, ?_⟩
  have hcard : (starts X).card ≤ X.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨ht,hpX⟩ := (mem_starts X p).mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, ht.1⟩
  have he := sum_le_sum (s := starts X) fun p hp => (h p hp).2
  rw [sum_const, nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))

open Filter
open scoped Topology

theorem compressed_limit (n : ℕ → ℕ) (hn : ∀ X, order (n X) ≤ X) :
    Tendsto (fun X : ℕ => probe X - compressed X (n X)) atTop (𝓝 0) := by
  have h : Tendsto (fun X : ℕ => (2*Real.log 4+2)*400000 / Real.log X)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 1] with X hX
    exact (compressed_error (by omega : 0 < X) (hn X)).1
  · filter_upwards [eventually_gt_atTop 1] with X hX
    have hx : 0 < X := by omega
    have hb := RiemannResearch.NumberTheory.DivisorEscapeTail.primeCounting_le_explicit X hX
    refine (compressed_error hx (hn X)).2.trans ?_
    refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ 400000 / (X:ℝ) by positivity)).trans ?_
    apply le_of_eq
    have hx' : 1 < (X:ℝ) := by exact_mod_cast hX
    have hl := Real.log_pos hx'
    field_simp

theorem order_strict : StrictMono order := by
  apply strictMono_nat_of_lt_succ
  intro n
  change order n < order n + (n+2)
  omega

def level : ℕ → ℕ
  | 0 => 0
  | X+1 => if order (level X + 1) ≤ X+1 then level X + 1 else level X

theorem level_spec (X : ℕ) : order (level X) ≤ X ∧ X < order (level X + 1) := by
  induction X with
  | zero => simp [level, order]
  | succ X ih =>
    rw [level]
    split
    · have : order (level X + 1) < order (level X + 1 + 1) :=
        order_strict (Nat.lt_succ_self (level X + 1))
      omega
    · omega

theorem level_tendsto : Tendsto level atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (order n)] with X hX
  by_contra! h
  exact (not_le_of_gt (level_spec X).2)
    ((order_strict.monotone (show level X + 1 ≤ n from h)).trans hX)

theorem residual_order (X : ℕ) : X - order (level X) < level X + 2 := by
  have h := (level_spec X).2
  change X < order (level X) + (level X + 2) at h
  omega

theorem compressed_iff (X : ℕ) (hx : 0 < X) :
    compressed X (level X) ≠ 0 ↔ ∃ p ∈ starts X, level X < p := by
  rw [compressed, mul_ne_zero_iff, mode_iff, and_iff_right (by positivity)]

/-- In the finite case the compressed probe is eventually identically zero.
In the infinite case a fixed positive separation recurs. -/
theorem compressed_dyadic :
    (∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2^j)) ↔
    (∀ M : ℕ, ∃ j ≥ M, compressed (2^j) (level (2^j)) ≠ 0) := by
  constructor
  · intro h M
    have ht := compressed_limit level (fun X => (level_spec X).1)
    obtain ⟨B,hB⟩ := eventually_atTop.1
      (ht.eventually (gt_mem_nhds (Real.exp_pos (-8))))
    obtain ⟨j,hj,hq⟩ := h (max B M)
    refine ⟨j,(le_max_right B M).trans hj,?_⟩
    have hh : probe (2^j) - compressed (2^j) (level (2^j)) < Real.exp (-8) :=
      hB (2^j) (((le_max_left B M).trans hj).trans Nat.lt_two_pow_self.le)
    exact ne_of_gt (by linarith)
  · intro h
    rw [← dyadic_iff, unbounded_iff]
    intro N
    obtain ⟨B,hB⟩ := eventually_atTop.1 (level_tendsto.eventually (eventually_ge_atTop N))
    obtain ⟨j,hj,hv⟩ := h B
    obtain ⟨p,hp,hl⟩ := (compressed_iff (2^j) (by positivity)).mp hv
    exact ⟨p,lt_of_le_of_lt (hB (2^j) (hj.trans Nat.lt_two_pow_self.le)) hl,
      ((mem_starts _ _).mp hp).1⟩

end RiemannResearch.Analysis.PrimeShift
