import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian excess at time one, bounded by absolutely convergent prime sums

The positive ordinates are counted once, with the full ordered multiplicity
factor. The finite-height premise in the tail estimate is explicit. No finite
verification or asymptotic estimate is incorporated as an axiom.
-/

noncomputable section
open Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.PrimeMultiplicity
open CompanionEndpoint

def charge (ρ : NontrivialZero) :=
  (zeroMult ρ.val : ℝ) * ((zeroMult ρ.val : ℝ) - 1) * Real.exp (-(ρ.val.im ^ 2))

def energy := ∑' ρ, CompanionEndpoint.posPart charge ρ

def SimpleThrough (H : ℝ) : Prop :=
  ∀ ρ : NontrivialZero, 0 < ρ.val.im → ρ.val.im ≤ H → zeroMult ρ.val = 1

theorem charge_nonneg (ρ : NontrivialZero) : 0 ≤ CompanionEndpoint.posPart charge ρ := by
  have h : (1 : ℝ) ≤ zeroMult ρ.val := by
    exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property
  unfold CompanionEndpoint.posPart charge
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) (Real.exp_pos _).le
  · exact le_rfl

private theorem kernel_lower {a d : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d) :
    Real.exp (-(2 * d)) ≤ kernel a (-d) := by
  have hp : 0 < a := by linarith
  rw [Real.exp_neg, kernel, neg_sq, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 1 + d ^ 2 ≤ Real.exp (2 * d) := by
    rw [two_mul, Real.exp_add]
    have hx := Real.add_one_le_exp d
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ d + 1) hx]
  have hsq : 1 ≤ a ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg d)]

private theorem window_lower (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-(2 * d)) ^ n ≤ window n (-d) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [pow_succ, window]
    exact mul_le_mul ih (kernel_lower (width_bounds _).1.le hd) (Real.exp_pos _).le
      ((show 0 ≤ Real.exp (-(2 * d)) ^ n by positivity).trans ih)

private theorem gaussian_lower_row (n : ℕ) (H b x : ℝ) (hx : H ≤ x)
    (hb : 2 * ((n : ℝ) + 1) ≤ H + b) :
    Real.exp (-(x ^ 2)) ≤ Real.exp (b ^ 2 - H ^ 2) *
      (window n (H - x) * kernel 1 (H - x)) ^ 2 := by
  have hd := sub_nonneg.mpr hx
  have hk : Real.exp (-(2 * (x - H))) ^ (n + 1) ≤ window n (H - x) * kernel 1 (H - x) := by
    rw [pow_succ, ← neg_sub x H]
    exact mul_le_mul (window_lower n hd) (kernel_lower le_rfl hd) (Real.exp_pos _).le
      ((show 0 ≤ Real.exp (-(2 * (x - H))) ^ n by positivity).trans (window_lower n hd))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2)
    (Real.exp_pos _).le)
  rw [pow_two (Real.exp _ ^ (n + 1)), ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [sq_nonneg (x - H - b), mul_le_mul_of_nonneg_right hb hd]

private theorem majorant (rh : RiemannHypothesis) (n : ℕ) (H b : ℝ)
    (hb : 2 * ((n : ℝ) + 1) ≤ H + b) (hH : SimpleThrough H) :
    ∃ g : NontrivialZero → ℝ, HasSum g (Real.exp (b ^ 2 - H ^ 2) * row n 1 H ^ 2) ∧
      ∀ ρ, CompanionEndpoint.posPart charge ρ ≤ g ρ := by
  have hs := row_sum rh n (by norm_num : (1 : ℝ)/2 < 1) (width_bounds n).1 H
  have hn : 0 ≤ row n 1 H := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (term_nonneg _ _ _)
  rw [pow_two (row n 1 H), ← mul_assoc]
  refine ⟨_, hs.mul_left (Real.exp (b ^ 2 - H ^ 2) * row n 1 H), ?_⟩
  intro ρ
  have hterm := term_nonneg n 1 H ρ
  have hpos := mul_nonneg (mul_nonneg (Real.exp_pos (b ^ 2 - H ^ 2)).le hn) hterm
  rw [CompanionEndpoint.posPart]
  split
  next hx =>
    by_cases h : ρ.val.im ≤ H
    · rw [charge, hH ρ hx h, Nat.cast_one, sub_self, mul_zero, zero_mul]
      exact hpos
    have ht : term n 1 H ρ ≤ row n 1 H := by
      rw [← hs.tsum_eq]
      exact hs.summable.le_tsum ρ (fun σ _ => term_nonneg _ _ _ _)
    have hm := Nat.cast_nonneg (α:=ℝ) (zeroMult ρ.val)
    calc
      charge ρ ≤ (zeroMult ρ.val : ℝ) ^ 2 * Real.exp (-(ρ.val.im ^ 2)) := by
        unfold charge
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (gaussian_lower_row n H b ρ.val.im (le_of_not_ge h) hb) (sq_nonneg _)
      _ = Real.exp (b ^ 2 - H ^ 2) * term n 1 H ρ * term n 1 H ρ := by unfold term; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) hterm
  next => exact hpos

theorem energy_summable (rh : RiemannHypothesis) :
    Summable (CompanionEndpoint.posPart charge) := by
  obtain ⟨_, hs, h⟩ := majorant rh 0 0 2 (by norm_num)
    (fun _ hp h => False.elim ((not_lt_of_ge h) hp))
  exact Summable.of_nonneg_of_le charge_nonneg h hs.summable

theorem prime_bound (rh : RiemannHypothesis) (n : ℕ) (H b : ℝ)
    (hb : 2 * ((n : ℝ) + 1) ≤ H + b) (hH : SimpleThrough H) :
    energy ≤ Real.exp (b ^ 2 - H ^ 2) * row n 1 H ^ 2 := by
  obtain ⟨_, hs, h⟩ := majorant rh n H b hb hH
  exact ((energy_summable rh).tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq

/-- All hypotheses use prime-side data. The centers can be taken from a finite mesh. -/
theorem cover_bound (rh : RiemannHypothesis) {H : ℝ} (hH : 2 ≤ H)
    (cover : ∀ x : ℝ, 0 < x → x ≤ H → ∃ (n : ℕ) (y : ℝ),
      ((n : ℝ) + 1) * (y - x) ^ 2 ≤ 1 / 4 ∧ row n 1 y < 3 / 2) :
    energy ≤ Real.exp (-(H ^ 2)) * prime 1 H ^ 2 := by
  have hs : SimpleThrough H := by
    intro ρ hp hl
    obtain ⟨n,y,hd,hu⟩ := cover ρ.val.im hp hl
    have hm : ¬ 2 ≤ zeroMult ρ.val := fun h => hu.not_ge (nearby_floor rh n y ρ hd h)
    have hm' := zetaSeam.one_le_mult ρ.val ρ.property
    omega
  simpa [row] using prime_bound rh 0 H 0 (by push_cast; linarith) hs

theorem energy_nonneg : 0 ≤ energy := tsum_nonneg charge_nonneg

private theorem simple_of_zero (ρ : NontrivialZero) (hp : 0 < ρ.val.im)
    (hz : CompanionEndpoint.posPart charge ρ = 0) : zeroMult ρ.val = 1 := by
  have hm := zetaSeam.one_le_mult ρ.val ρ.property
  have hpos : (0 : ℝ) < zeroMult ρ.val := by exact_mod_cast (show 0 < zeroMult ρ.val from hm)
  rw [CompanionEndpoint.posPart, if_pos hp, charge] at hz
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (Real.exp_pos _).ne')).resolve_left hpos.ne'
  exact_mod_cast sub_eq_zero.mp he

theorem energy_iff (rh : RiemannHypothesis) :
    energy ≤ 0 ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro he z hz
    have h (ρ : NontrivialZero) (hp : 0 < ρ.val.im) : zeroMult ρ.val = 1 :=
      simple_of_zero ρ hp (le_antisymm
        (((energy_summable rh).le_tsum ρ (fun σ _ => charge_nonneg σ)).trans he)
        (charge_nonneg ρ))
    let ρ : NontrivialZero := ⟨z,hz⟩
    rcases (im_ne ρ).lt_or_gt with hn|hp
    · have hb := h (bar ρ) (by rw [bar_im]; linarith)
      rw [bar_mult] at hb
      exact hb
    · exact h ρ hp
  intro h
  have hz : CompanionEndpoint.posPart charge = fun _ => 0 := by
    funext ρ
    simp [CompanionEndpoint.posPart, charge, h ρ.val ρ.property]
  simp [energy, hz]

theorem prime_iff_energy (rh : RiemannHypothesis) :
    (∀ y : ℝ, ∃ n : ℕ, row n 1 y < 2) ↔ energy ≤ 0 :=
  (below_two_iff rh).trans (energy_iff rh).symm

/-- info: 'RiemannResearch.Analysis.PrimeMultiplicity.prime_iff_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_iff_energy

/-- info: 'RiemannResearch.Analysis.PrimeMultiplicity.cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cover_bound

end RiemannResearch.Analysis.PrimeMultiplicity
