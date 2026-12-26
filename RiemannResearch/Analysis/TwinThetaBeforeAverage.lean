/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinThetaGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Common-source prime phases before the theta average

The partner action and prime masks are those of TwinThetaGram. Compare
Rubinstein, https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf
(9.7), and the phase convention of PrimeOrdinatePhaseGram. We keep the
same source in both factors. The shifted label of the lower prime is i+2.
The angle uses the upper coordinates of both labels. The signed quadratic
filter removes the error from unequal labels up to less than one count.
Strict positivity on unbounded windows is an open arithmetic input.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.TwinThetaBeforeAverage

open TwinThetaGram

variable (d : ℕ) [Fact d.Prime] {B : ℕ}

open scoped Classical in
/-- Upper test on the right, ordinary prime on the left. -/
def fibre (τ : (ZMod B)ˣ) (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun z => z.1.Prime ∧ rightRow d z.2 = 1 ∧ partner τ z.1 = partner τ z.2

def others (τ : (ZMod B)ˣ) (s : Finset ℕ) :=
  (fibre d τ s).filter (fun z => z.1 ≠ z.2)

/-- Unnormalized signed mixed entry. -/
def mixed (τ : (ZMod B)ˣ) (s : Finset ℕ) (K : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ fibre d τ s, K z.1 z.2

open scoped Classical in
theorem diagonal (τ : (ZMod B)ˣ) (s : Finset ℕ) :
    (fibre d τ s).filter (fun z => z.1 = z.2) =
      (s.filter (hit d)).image (fun i => (i, i)) := by
  ext ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    simp [fibre, hit, rightRow, curvature_eq]
    intro _ _
    simpa using weight_test d (show 1 < i + 2 by omega)
  · simp [hij, Ne.symm hij, Finset.mem_image]

theorem split_mixed (τ : (ZMod B)ˣ) (s : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (D : ℝ) (hD : ∀ i, K i i = D) :
    mixed d τ s K = cross s leftRow (rightRow d) * D +
      ∑ z ∈ others d τ s, K z.1 z.2 := by
  classical
  unfold mixed others
  rw [← sum_filter_add_sum_filter_not (fibre d τ s) (fun z => z.1 = z.2)
    (fun z => K z.1 z.2), diagonal, sum_image, mixed_count]
  · simp [hD]
  · intro i _ j _ h
    exact congrArg Prod.fst h

/-- One-sided errors are counted only on the unequal labels. -/
theorem enclosure (τ : (ZMod B)ˣ) (s : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (D e : ℝ) (hD : ∀ i, K i i = D)
    (hk : ∀ z ∈ others d τ s, -e ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 0) :
    cross s leftRow (rightRow d) * D - (others d τ s).card * e ≤ mixed d τ s K ∧
      mixed d τ s K ≤ cross s leftRow (rightRow d) * D := by
  rw [split_mixed d τ s K D hD]
  have h₁ := sum_le_sum fun z hz => (hk z hz).1
  have h₂ := sum_nonpos fun z hz => (hk z hz).2
  simp only [sum_const, nsmul_eq_mul, mul_neg] at h₁
  constructor <;> linarith

theorem positive_iff (τ : (ZMod B)ˣ) (s : Finset ℕ) (K : ℕ → ℕ → ℝ)
    {D e : ℝ} (he : 0 ≤ e) (hD : ∀ i, K i i = D)
    (hk : ∀ z ∈ others d τ s, -e ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ 0)
    (hcost : (others d τ s).card * e < D) :
    0 < mixed d τ s K ↔ 0 < gap d s := by
  classical
  obtain ⟨hl, hu⟩ := enclosure d τ s K D e hD hk
  have hd : 0 < D := lt_of_le_of_lt (by positivity) hcost
  rw [mixed_count] at hl hu
  rw [strict_iff, ← Finset.filter_nonempty_iff, ← Finset.card_pos]
  constructor
  · intro h
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, zero_mul] at hu
    linarith
  · intro h
    have hc : (1 : ℝ) ≤ ((s.filter (hit d)).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (s.filter (hit d)).card from h)
    nlinarith

/-- The actual inequality from the dyadic partner decomposition, with all
signed terms retained. The sampling modulus B can be chosen independently. -/
theorem strict_details {q b J : ℕ} (hq : 0 < q) (hb : b * 2 ^ J = q)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i + 2 < q) :
    (-coarse q b s leftRow (rightRow d) <
      ∑ k ∈ range J, detail q (b * 2 ^ k) s leftRow (rightRow d)) ↔ 0 < gap d s := by
  classical
  constructor
  · exact gap_of_details d hq hb s hs
  · intro h
    have hc : 0 < cross s leftRow (rightRow d) := by
      rw [mixed_count, Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
      exact (strict_iff d s).mp h
    rw [← multiscale hq hb s hs] at hc
    linarith

theorem partner_step {X i j : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    (hi : i ∈ Ioc X (2 * X)) (hj : j ∈ Ioc X (2 * X))
    (hij : i < j) (h : partner τ i = partner τ j) : j = i + B := by
  have hh := congrArg (fun z : ZMod B => -z * (↑(τ⁻¹) : ZMod B)) h
  simp only [partner, neg_neg, mul_assoc, Units.mul_inv, mul_one] at hh
  have hd : B ∣ (j + 2) - (i + 2) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), hh, sub_self]
  obtain ⟨k,hk⟩ := hd
  rw [mem_Ioc] at hi hj
  have hk' : k < 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left B hn
    omega
  have hkk : k = 0 ∨ k = 1 := by omega
  rcases hkk with rfl | rfl <;> simp at hk <;> omega

theorem other_step {X : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    {z : ℕ × ℕ} (hz : z ∈ others d τ (Ioc X (2 * X))) :
    (X < z.1 ∧ z.1 ≤ 2 * X) ∧ (X < z.2 ∧ z.2 ≤ 2 * X) ∧
      (z.2 = z.1 + B ∨ z.1 = z.2 + B) := by
  obtain ⟨hz₁,hne⟩ := mem_filter.mp hz
  obtain ⟨hm,_,_,h⟩ := mem_filter.mp hz₁
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  refine ⟨mem_Ioc.mp hi, mem_Ioc.mp hj, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (partner_step τ hB hi hj hlt h)
  · exact Or.inr (partner_step τ hB hj hi hgt h.symm)

/-- The first coordinate determines the second and lies at one of the ends. -/
theorem other_card {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B) (hH : X ≤ B + H) :
    (others d τ (Ioc X (2 * X))).card ≤ 2 * H := by
  let ends := Ioc X (X + H) ∪ Ioc (X + B) (2 * X)
  have h : (others d τ (Ioc X (2 * X))).card ≤ ends.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
    · intro z hz
      have hh := other_step d τ hB hz
      change z.1 ∈ ends
      simp only [ends, mem_union, mem_Ioc]
      omega
    · intro z hz w hw heq
      have h₁ := other_step d τ hB hz
      have h₂ := other_step d τ hB hw
      change z.1 = w.1 at heq
      exact Prod.ext heq (by omega)
  apply h.trans
  exact (card_union_le _ _).trans (by rw [Nat.card_Ioc, Nat.card_Ioc]; omega)

/-- Difference of upper log coordinates, before any residue averaging. -/
def angle (i j : ℕ) : ℝ := Real.log (j + 2 : ℕ) - Real.log (i + 2 : ℕ)

/-- The real product of the two phase differences at physical frequency t. -/
def wave (t : ℝ) (i j : ℕ) : ℝ := Real.cos (t * angle i j)

def moment (τ : (ZMod B)ˣ) (s : Finset ℕ) (t : ℝ) : ℝ := mixed d τ s (wave t)

/-- A signed polynomial of degree two in the real phase. -/
def test (t c η : ℝ) (i j : ℕ) : ℝ := (wave t i j - c) ^ 2 - η^2

theorem three_moments (τ : (ZMod B)ˣ) (s : Finset ℕ) (t c η : ℝ) :
    mixed d τ s (test t c η) =
      (1/2 + c^2 - η^2) * moment d τ s 0 -
      2 * c * moment d τ s t + moment d τ s (2 * t) / 2 := by
  unfold moment mixed
  rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [test, wave, zero_mul, Real.cos_zero, mul_assoc, Real.cos_two_mul]
  ring

/-- A bound at one oriented end of the window. -/
theorem endpoint_log {X H i j : ℕ} (hX : 0 < X) (hH : X ≤ B + H)
    (hi : X < i) (hj : j ≤ 2 * X) (hij : j = i + B) :
    |angle i j - Real.log 2| ≤ (3 * (H : ℝ) + 2) / X := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hi' : (X : ℝ) < i := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2 * X := by exact_mod_cast hj
  have ha : 2 * (i : ℝ) ≤ j + 3 * (H : ℝ) := by
    exact_mod_cast (show 2 * i ≤ j + 3 * H by omega)
  have hji : (X : ℝ) < j := by exact_mod_cast (show X < j by omega)
  have h₁ : 0 < (i : ℝ) + 2 := by positivity
  have h₂ : 0 < (j : ℝ) + 2 := by positivity
  have h₃ : (j : ℝ) + 2 ≤ 2 * (i + 2 : ℝ) := by linarith
  have hlog : -(angle i j - Real.log 2) =
      Real.log (2 * ((i : ℝ) + 2) / ((j : ℝ) + 2)) := by
    unfold angle
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [← abs_neg, hlog, abs_of_nonneg (Real.log_nonneg ((one_le_div h₂).mpr h₃))]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one h₂.ne', div_le_div_iff₀ h₂ hx]
  nlinarith [mul_le_mul_of_nonneg_right
      (show 2 * ((i : ℝ) + 2) - (j + 2) ≤ 3 * H + 2 by linarith) hx.le,
    mul_le_mul_of_nonneg_left (show (X : ℝ) ≤ j + 2 by linarith)
      (show 0 ≤ 3 * (H : ℝ) + 2 by positivity)]

def radius (X H : ℕ) (t : ℝ) : ℝ := |t| * ((3 * (H : ℝ) + 2) / X)

theorem wave_close {X H : ℕ} (hX : 0 < X) (τ : (ZMod B)ˣ)
    (hB : X < 2 * B) (hH : X ≤ B + H) (t : ℝ)
    {z : ℕ × ℕ} (hz : z ∈ others d τ (Ioc X (2 * X))) :
    |wave t z.1 z.2 - Real.cos (t * Real.log 2)| ≤ radius X H t := by
  have key (i j : ℕ) (hi : X < i) (hj : j ≤ 2 * X) (hij : j = i + B) :
      |wave t i j - Real.cos (t * Real.log 2)| ≤ radius X H t := by
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (endpoint_log hX hH hi hj hij) (abs_nonneg _)
  obtain ⟨hi,hj,h|h⟩ := other_step d τ hB hz
  · exact key _ _ hi.1 hj.2 h
  · have heq : wave t z.1 z.2 = wave t z.2 z.1 := by
      unfold wave angle
      rw [← neg_sub ((Real.log (z.1 + 2 : ℕ))) (Real.log (z.2 + 2 : ℕ)), mul_neg, Real.cos_neg]
    rw [heq]
    exact key _ _ hj.1 hi.2 h

/-- Signed test at one physical gap. No separation hypothesis on zeros is
hidden here. A zero gap cannot satisfy the stated cost inequality. -/
theorem corner_iff {X H : ℕ} (hX : 0 < X) (τ : (ZMod B)ˣ)
    (hB : X < 2 * B) (hH : X ≤ B + H) (t : ℝ)
    (hcost : (2 * (H : ℝ) + 1) * radius X H t ^ 2 < (1 - Real.cos (t * Real.log 2)) ^ 2) :
    0 < mixed d τ (Ioc X (2 * X)) (test t (Real.cos (t * Real.log 2)) (radius X H t)) ↔
      0 < gap d (Ioc X (2 * X)) := by
  apply positive_iff d τ _ _ (D := (1 - Real.cos (t * Real.log 2)) ^ 2 - radius X H t ^ 2)
    (sq_nonneg (radius X H t))
  · intro i
    simp [test, wave, angle]
  · intro z hz
    have h := wave_close d hX τ hB hH t hz
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    unfold test
    constructor
    · linarith [sq_nonneg (wave t z.1 z.2 - Real.cos (t * Real.log 2))]
    · exact sub_nonpos.mpr hh
  · have hc : ((others d τ (Ioc X (2 * X))).card : ℝ) ≤ 2 * H := by
      exact_mod_cast other_card d τ hB hH
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (radius X H t))]

/-- Only the signed lower bound is missing once admissible input windows
and the elementary small-error inequality have been chosen. -/
theorem twins_of_corner (t : ℝ)
    (h : ∀ N : ℕ, ∃ X ≥ N, ∃ H B : ℕ, ∃ τ : (ZMod B)ˣ,
      0 < X ∧ X < 2 * B ∧ X ≤ B + H ∧
      (2 * (H : ℝ) + 1) * radius X H t ^ 2 < (1 - Real.cos (t * Real.log 2)) ^ 2 ∧
      0 < mixed d τ (Ioc X (2 * X)) (test t (Real.cos (t * Real.log 2)) (radius X H t))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply twins_of_gap d
  intro N
  obtain ⟨X,hXN,H,B,τ,hX,hB,hH,hcost,hpos⟩ := h N
  exact ⟨X,hXN,(corner_iff d hX τ hB hH t hcost).mp hpos⟩

#print axioms strict_details
#print axioms three_moments
#print axioms corner_iff
#print axioms twins_of_corner

end RiemannResearch.Analysis.TwinThetaBeforeAverage
