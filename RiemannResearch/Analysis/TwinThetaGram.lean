/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Coeff.NonSquarefree
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Mixed Gram matrix for a prime and a shifted inert prime

Source for the progression, Legendre weight and partner permutation:
Compact Orbit, https://riemann-compact-orbit.dreamymeter1.chatgpt.site/rh-proofs.html#rh-theta
and M. Rubinstein, An outline of the shortened proof of the Riemann Hypothesis,
https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf
(2.1), (2.3), (9.7), (12.5). The ramp is x times the sum in (2.3).
The finite determinant comparison below is a separate reduction. No analytic
theta-lift bound for the shifted correlation is assumed to have been proved.
-/

noncomputable section

namespace RiemannResearch.Analysis.TwinThetaGram

open Finset ArithmeticFunction

/-- The numerator of the smoothed sum before division by the site index. -/
def weight (d : ℕ) [Fact d.Prime] (n : ℕ) : ℝ :=
  if n % 18480 = 1 then vonMangoldt n * (1 - (legendreSym d (n : ℤ) : ℝ)) else 0

/-- For positive integer x this is x S_d(x). The term at zero vanishes. -/
def ramp (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ range (x + 1), w n / (n : ℝ) * ((x : ℝ) - n)

theorem ramp_step (w : ℕ → ℝ) (x : ℕ) :
    ramp w (x + 1) = ramp w x + ∑ n ∈ range (x + 1), w n / (n : ℝ) := by
  unfold ramp
  rw [sum_range_succ, sub_self, mul_zero, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Read at the upper endpoint p+2. -/
def curvature (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((p + 2 : ℕ) : ℝ) *
    (ramp w (p + 3) - 2 * ramp w (p + 2) + ramp w (p + 1))

theorem curvature_eq (w : ℕ → ℝ) (p : ℕ) : curvature w p = w (p + 2) := by
  have h : ramp w (p + 3) - 2 * ramp w (p + 2) + ramp w (p + 1) =
      w (p + 2) / ((p + 2 : ℕ) : ℝ) := by
    rw [ramp_step w (p + 2), ramp_step w (p + 1),
      sum_range_succ (fun n => w n / (n : ℝ)) (p + 2)]
    ring
  have hn : ((p + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p + 2 ≠ 0)
  rw [curvature, h, mul_div_cancel₀ _ hn]

variable (d : ℕ) [Fact d.Prime]

/-- A strict half threshold after division by twice the logarithm.
This excludes proper powers, including the ramified case. -/
theorem weight_test {n : ℕ} (hn : 1 < n) :
    Real.log n < weight d n ↔
      n % 18480 = 1 ∧ n.Prime ∧ legendreSym d (n : ℤ) = -1 := by
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hm : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
  have he : Real.log n < 2 * vonMangoldt n ↔ n.Prime := by
    constructor
    · intro h
      by_contra hnp
      have hz : vonMangoldt n ≠ 0 := by intro hz; linarith
      linarith [(Zeta23.XiPrime.vonMangoldt_le_log_sub_of_not_prime hz hnp).1]
    · intro hp
      rw [vonMangoldt_apply_prime hp]
      linarith
  unfold weight
  by_cases hc : n % 18480 = 1
  · rw [if_pos hc, and_iff_right hc]
    by_cases hz : ((n : ℤ) : ZMod d) = 0
    · rw [(legendreSym.eq_zero_iff d _).mpr hz]
      norm_num
      linarith
    rcases legendreSym.eq_one_or_neg_one d hz with h | h
    · rw [h]
      norm_num
      linarith
    · rw [h]
      norm_num
      simpa only [mul_comm] using he
  · simp [hc, not_lt.mpr hl.le]

def leftRow (p : ℕ) : ℝ := if p.Prime then 1 else 0

open scoped Classical in
def rightRow (p : ℕ) : ℝ :=
  if Real.log (p + 2 : ℕ) < curvature (weight d) p then 1 else 0

def hit (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2) % 18480 = 1 ∧ (p + 2).Prime ∧ legendreSym d ((p + 2 : ℕ) : ℤ) = -1

def cross (s : Finset ℕ) (u v : ℕ → ℝ) : ℝ := ∑ p ∈ s, u p * v p

def gram (s : Finset ℕ) (u v : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cross s u u, cross s u v; cross s v u, cross s v v]

def budget (s : Finset ℕ) (u v : ℕ → ℝ) : ℝ := cross s u u * cross s v v

theorem deficit (s : Finset ℕ) (u v : ℕ → ℝ) :
    budget s u v - (gram s u v).det = cross s u v ^ 2 := by
  have h : cross s v u = cross s u v := sum_congr rfl fun _ _ => mul_comm _ _
  rw [gram, Matrix.det_fin_two_of, budget, h]
  ring

open scoped Classical in
theorem mixed_count (s : Finset ℕ) :
    cross s leftRow (rightRow d) = ((s.filter (hit d)).card : ℝ) := by
  have h (p : ℕ) : leftRow p * rightRow d p = if hit d p then (1 : ℝ) else 0 := by
    simp only [leftRow, rightRow, curvature_eq, weight_test d (show 1 < p + 2 by omega), hit]
    split <;> simp_all
  unfold cross
  simp_rw [h]
  simp

def gap (s : Finset ℕ) : ℝ :=
  budget s leftRow (rightRow d) - (gram s leftRow (rightRow d)).det

open scoped Classical in
theorem gap_exact (s : Finset ℕ) :
    gap d s = (((s.filter (hit d)).card : ℝ)) ^ 2 := by
  rw [gap, deficit, mixed_count]

theorem strict_iff (s : Finset ℕ) :
    0 < gap d s ↔ ∃ p ∈ s, hit d p := by
  classical
  rw [gap_exact, sq_pos_iff, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Finset.card_pos, Finset.filter_nonempty_iff]

/-- Conditional reduction. The strict deficit is the outstanding input. -/
theorem twins_of_gap
    (h : ∀ N : ℕ, ∃ X ≥ N, 0 < gap d (Ioc X (2 * X))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  intro N
  obtain ⟨X, hX, hg⟩ := h N
  obtain ⟨p, hp, hp₁, _, hp₂, _⟩ := (strict_iff d _).mp hg
  exact ⟨p, lt_of_le_of_lt hX (mem_Ioc.mp hp).1, hp₁, hp₂⟩

/-- The CM partner at the upper endpoint p+2, before summation over the source. -/
def partner {q : ℕ} (τ : (ZMod q)ˣ) (p : ℕ) : ZMod q :=
  -(((p + 2 : ℕ) : ZMod q) * (τ : ZMod q))

theorem partner_inj {q i j : ℕ} (τ : (ZMod q)ˣ) (hi : i + 2 < q)
    (hj : j + 2 < q) : partner τ i = partner τ j ↔ i = j := by
  constructor
  · intro e
    have h := congrArg (fun z : ZMod q => -z * (↑(τ⁻¹) : ZMod q)) e
    simp only [partner, neg_neg, mul_assoc, Units.mul_inv, mul_one] at h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'
    omega
  · rintro rfl
    rfl

/-- The full source sum of a function of the partner alone loses the permutation.
Here e is the bijection in the proof of (9.7), in coordinates on the two cosets. -/
theorem partner_average {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (a : ℝ) (k : κ → ℝ) :
    ∑ i, max (a - k (e i)) 0 = ∑ j, max (a - k j) 0 :=
  Equiv.sum_comp e (fun j => max (a - k j) 0)

/-- Weight of the off-diagonal pairs of partner images. For coordinate unit
vectors the summand uses their 2-by-2 Gram determinant (zero or one). -/
def separated {q : ℕ} (τ : (ZMod q)ˣ) (s : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if partner τ i = partner τ j then 0 else u i * v j

theorem separated_exact {q : ℕ} (τ : (ZMod q)ˣ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i + 2 < q) (u v : ℕ → ℝ) :
    separated τ s u v = (∑ i ∈ s, u i) * (∑ j ∈ s, v j) - cross s u v := by
  unfold separated cross
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  have h : (∑ j ∈ s, if i = j then u i * v j else 0) = u i * v i := by simp [hi]
  rw [← h, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, (partner_inj τ (hs i hi) (hs j hj)).not.mpr hij]

/-- An exact, signed balance. A common source is used for both labels. -/
theorem partner_balance {q : ℕ} (τ : (ZMod q)ˣ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i + 2 < q) :
    separated τ s leftRow (rightRow d) + cross s leftRow (rightRow d) =
      (∑ i ∈ s, leftRow i) * (∑ j ∈ s, rightRow d j) := by
  rw [separated_exact τ s hs, sub_add_cancel]

/-- Exact target for a mixed replacement of the theta-lift estimate. -/
theorem partner_strict_iff {q : ℕ} (τ : (ZMod q)ˣ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i + 2 < q) :
    separated τ s leftRow (rightRow d) <
        (∑ i ∈ s, leftRow i) * (∑ j ∈ s, rightRow d j) ↔ 0 < gap d s := by
  classical
  rw [separated_exact τ s hs, sub_lt_self_iff, mixed_count, strict_iff,
    Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff]

/-- An arbitrary signed approximation to the left prime row splits the exact
overlap into a computable main term and the correction on prime and composite sites. -/
theorem correction (s : Finset ℕ) (u : ℕ → ℝ) :
    cross s leftRow (rightRow d) = cross s u (rightRow d) -
      cross s (fun i => u i - leftRow i) (rightRow d) := by
  unfold cross
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem gap_of_correction (s : Finset ℕ) (u : ℕ → ℝ)
    (h : cross s (fun i => u i - leftRow i) (rightRow d) < cross s u (rightRow d)) :
    0 < gap d s := by
  rw [gap, deficit, correction d s u]
  exact pow_pos (sub_pos.mpr h) 2

/-- Normalized partner coincidences at resolution B, with ambient period q.
For B dividing q, this is the dot product after averaging within B-classes. -/
def coarse (q B : ℕ) (s : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  ((B : ℝ) / q) * ∑ i ∈ s, ∑ j ∈ s,
    if partner (1 : (ZMod B)ˣ) i = partner (1 : (ZMod B)ˣ) j then u i * v j else 0

theorem coarse_finest {q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i + 2 < q) (u v : ℕ → ℝ) :
    coarse q q s u v = cross s u v := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [coarse, div_self h, one_mul, cross]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = ∑ j ∈ s, if i = j then u i * v j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, (partner_inj (1 : (ZMod q)ˣ) (hs i hi) (hs j hj)).not.mpr hij]
    _ = u i * v i := by simp [hi]

/-- Signed gain on doubling the modulus. -/
def detail (q B : ℕ) (s : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  coarse q (B * 2) s u v - coarse q B s u v

theorem multiscale {q B J : ℕ} (hq : 0 < q) (hb : B * 2 ^ J = q)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i + 2 < q) (u v : ℕ → ℝ) :
    coarse q B s u v + ∑ k ∈ range J, detail q (B * 2 ^ k) s u v = cross s u v := by
  let F := fun k : ℕ => coarse q (B * 2 ^ k) s u v
  have h (k : ℕ) : detail q (B * 2 ^ k) s u v = F (k + 1) - F k := by
    simp only [detail, F, pow_succ, mul_assoc]
  simp_rw [h]
  rw [sum_range_sub F]
  simp only [F, hb, pow_zero, mul_one, coarse_finest hq s hs]
  ring

/-- The low-resolution contribution must survive all signed refinements. -/
theorem gap_of_details {q B J : ℕ} (hq : 0 < q) (hb : B * 2 ^ J = q)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i + 2 < q)
    (h : -coarse q B s leftRow (rightRow d) <
      ∑ k ∈ range J, detail q (B * 2 ^ k) s leftRow (rightRow d)) :
    0 < gap d s := by
  rw [gap, deficit, ← multiscale hq hb s hs]
  exact pow_pos (by linarith) 2

/-- Replacing a site of inverse coordinate z by inverse coordinates x,y
with the same barycenter leaves every ramp outside the interval unchanged.
Inside, it raises the ramp by at most the interval length. -/
theorem ramp_split {x y z a b : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hz : a * x + b * y = z) (t : ℝ) :
    let δ := a * max (x - t) 0 + b * max (y - t) 0 - max (z - t) 0
    0 ≤ δ ∧ δ ≤ y - x ∧ ((t ≤ x ∨ y ≤ t) → δ = 0) := by
  have hx : x ≤ z := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hxy), congrArg (· * x) hab]
  have hy : z ≤ y := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hxy), congrArg (· * y) hab]
  dsimp only
  rcases le_or_gt t x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr (h.trans hxy)),
      max_eq_left (sub_nonneg.mpr (h.trans hx))]
    have he : a * (x - t) + b * (y - t) - (z - t) = 0 := by
      nlinarith [congrArg (· * t) hab]
    rw [he]
    exact ⟨le_rfl, sub_nonneg.mpr hxy, fun _ => rfl⟩
  rcases le_or_gt y t with k | k
  · rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_right (sub_nonpos.mpr k),
      max_eq_right (sub_nonpos.mpr (hy.trans k))]
    simp [sub_nonneg.mpr hxy]
  rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr k.le),
    mul_zero, zero_add]
  refine ⟨sub_nonneg.mpr (max_le ?_ (mul_nonneg hb (sub_nonneg.mpr k.le))), ?_, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h.le), congrArg (· * t) hab]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr k.le), congrArg (· * (y - t)) hab,
      le_max_right (z - t) 0]
  · rintro (h' | h') <;> linarith

/-- Second difference of an arbitrary function at the upper site, scaled by that site. -/
def readout (F : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((p + 2 : ℕ) : ℝ) * (F (p + 3) - 2 * F (p + 2) + F (p + 1))

/-- F(t) = t times the normalized surplus in (9.6) plus t log(t) / φ(Q).
The linear centering term drops out. E retains the entire second-scale error. -/
theorem readout_surplus (F E : ℕ → ℝ) (c : ℝ) (p : ℕ)
    (hf : ∀ t : ℕ, p + 1 ≤ t → t ≤ p + 3 →
      F t = ramp (weight d) t - c * t + E t) :
    readout F p = weight d (p + 2) + readout E p := by
  rw [← curvature_eq (weight d) p]
  unfold curvature readout
  rw [hf (p + 3) (by omega) le_rfl, hf (p + 2) (by omega) (by omega),
    hf (p + 1) le_rfl (by omega)]
  push_cast
  ring

/-- A midpoint threshold tolerates a small second-scale error without
admitting proper powers, split primes or ramified primes. -/
theorem robust_test {n : ℕ} (hn : 1 < n) {e : ℝ} (he : |e| < Real.log n / 2) :
    3 * Real.log n / 2 < weight d n + e ↔ Real.log n < weight d n := by
  obtain ⟨he₁, he₂⟩ := abs_lt.mp he
  constructor
  · intro h
    linarith
  · intro h
    obtain ⟨hc, hp, hχ⟩ := (weight_test d hn).mp h
    rw [weight, if_pos hc, vonMangoldt_apply_prime hp, hχ]
    push_cast
    linarith

open scoped Classical in
def liftRow (F : ℕ → ℝ) (p : ℕ) : ℝ :=
  if 3 * Real.log (p + 2 : ℕ) / 2 < readout F p then 1 else 0

open scoped Classical in
/-- Transfer of the lifted row to the exact mixed count under explicit local
hypotheses. No estimate on how often the threshold is crossed is implicit. -/
theorem lift_gap_exact (F E : ℕ → ℝ) (c : ℝ) (s : Finset ℕ)
    (hf : ∀ p ∈ s, ∀ t : ℕ, p + 1 ≤ t → t ≤ p + 3 →
      F t = ramp (weight d) t - c * t + E t)
    (he : ∀ p ∈ s, |readout E p| < Real.log (p + 2 : ℕ) / 2) :
    budget s leftRow (liftRow F) - (gram s leftRow (liftRow F)).det =
      ((s.filter (hit d)).card : ℝ) ^ 2 := by
  have hr : cross s leftRow (liftRow F) = cross s leftRow (rightRow d) := by
    refine sum_congr rfl fun p hp => ?_
    simp only [liftRow, rightRow, curvature_eq, readout_surplus d F E c p (hf p hp),
      robust_test d (show 1 < p + 2 by omega) (he p hp)]
  rw [deficit, hr, mixed_count]

#print axioms lift_gap_exact
#print axioms ramp_split
#print axioms gap_exact
#print axioms partner_strict_iff
#print axioms gap_of_details
#print axioms twins_of_gap

end RiemannResearch.Analysis.TwinThetaGram
