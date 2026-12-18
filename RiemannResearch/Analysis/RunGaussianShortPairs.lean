/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftAbsorption
import RiemannResearch.Analysis.GaussianPrimeCancellation
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.RunPrimeReading
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Short prime pairs from two Gaussian readings

A width - four Gaussian centered at h is compared with the one centered at
h + 4. Their ratio bounds the tail above exp(h + 5). We apply the resulting
count estimate to a block second moment, preserving the diagonal.
This concerns a sum over short shifts. It singles out no individual gap.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

/-- Count ordered distinct pairs at distance strictly less than H. -/
def closePairCount (s : Finset ℕ) (H : ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, if p ≠ q ∧ p < q + H ∧ q < p + H then (1 : ℝ) else 0

def binMass (s : Finset ℕ) (H b : ℕ) : ℝ :=
  ∑ p ∈ s, if p / H = b then (1 : ℝ) else 0

private theorem bin_sum {s : Finset ℕ} {B H : ℕ} (hh : 0 < H)
    (hb : ∀ p ∈ s, p < B * H) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.range B, binMass s H b * f b = ∑ p ∈ s, f (p / H) := by
  simp only [binMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr (hb p hp))
  simp [ite_mul, h]

theorem bin_second_moment {s : Finset ℕ} {B H : ℕ} (hh : 0 < H)
    (hb : ∀ p ∈ s, p < B * H) :
    (B : ℝ) * (∑ b ∈ Finset.range B, binMass s H b ^ 2) =
      (s.card : ℝ) ^ 2 + ∑ b ∈ Finset.range B, (binMass s H b - (s.card : ℝ) / B) ^ 2 * B := by
  have hs := bin_sum hh hb (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hs
  by_cases h : B = 0
  · subst B
    have h₀ : (s.card : ℝ) = 0 := by simpa using hs.symm
    simp [h₀]
  have hp : (B : ℝ) ≠ 0 := by positivity
  have he (b : ℕ) : (binMass s H b - (s.card : ℝ) / B) ^ 2 * B =
      (B : ℝ) * binMass s H b ^ 2 - 2 * (s.card : ℝ) * binMass s H b +
      (s.card : ℝ) ^ 2 / B := by field_simp; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (B : ℝ) (_/_), div_mul_cancel₀ _ hp]
  ring

theorem closePairCount_lower {s : Finset ℕ} {B H : ℕ} (hh : 0 < H)
    (hb : ∀ p ∈ s, p < B * H) :
    (s.card : ℝ) ^ 2 ≤ (B : ℝ) * (s.card + closePairCount s H) := by
  have h₁ : (s.card : ℝ) ^ 2 ≤ (B : ℝ) * ∑ b ∈ Finset.range B, binMass s H b ^ 2 := by
    rw [bin_second_moment hh hb]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [sq]
  rw [bin_sum hh hb (binMass s H)]
  have he : (s.card : ℝ) = ∑ _p ∈ s, (1 : ℝ) := by simp
  rw [he, closePairCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hd : (1 : ℝ) = ∑ q ∈ s, if p = q then (1 : ℝ) else 0 := by simp [hp]
  conv_rhs => lhs; rw [hd]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases heq : p = q
  · simp [heq]
  rw [if_neg heq, zero_add]
  by_cases hd' : q / H = p / H
  · have hp' := Nat.div_mul_le_self p H
    have hq' := Nat.div_mul_le_self q H
    have hp'' := Nat.lt_div_mul_add (a := p) hh
    have hq'' := Nat.lt_div_mul_add (a := q) hh
    rw [hd'] at hq' hq''
    rw [if_pos hd', if_pos ⟨heq, by omega, by omega⟩]
  · rw [if_neg hd']
    split <;> norm_num

/-- The counted primes are bounded by X = exp(h+5) and also by the heat cutoff. -/
def shortPrimeSet (h : ℝ) : Finset ℕ :=
  (heatPrimes h).filter (fun p => Real.log p ≤ h + 5)

theorem shortPrimeSet_spec {h : ℝ} {p : ℕ} (hp : p ∈ shortPrimeSet h) :
    p.Prime ∧ (p : ℝ) ≤ Real.exp (h + 5) := by
  have ⟨hs, hl⟩ := Finset.mem_filter.mp hp
  have hh := (Finset.mem_filter.mp hs).2
  have ht : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p from hh.pos)
  exact ⟨hh, (Real.log_le_iff_le_exp ht).mp hl⟩

private theorem heat_shift_bound {h x : ℝ} (hx : h + 5 < x) :
    heatWeight h 4 x ≤ Real.exp (-6) * heatWeight (h + 4) 4 x := by
  rw [heatWeight, heatWeight, ← mul_div_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hx]))
    (Real.sqrt_nonneg _)

private theorem heat_subset (h : ℝ) : heatPrimes h ⊆ heatPrimes (h + 4) := by
  intro p hp
  obtain ⟨hm, hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.floor_mono
    (Real.exp_le_exp.mpr (by linarith)))⟩, hp'⟩

/-- Deterministic localization. At width four the upper tail costs at most
exp(-6) times the next reading. -/
theorem localize_gaussian_count {h : ℝ} (hh : 0 ≤ h) :
    (∑ p ∈ heatPrimes h, Real.log p * heatWeight h 4 (Real.log p)) ≤
      (shortPrimeSet h).card * ((h + 5) / Real.sqrt (Real.pi * 4)) +
      Real.exp (-6) * (∑ p ∈ heatPrimes (h + 4), Real.log p * heatWeight (h + 4) 4 (Real.log p)) := by
  let f (p : ℕ) := Real.log p * heatWeight (h + 4) 4 (Real.log p)
  have hlog (p : ℕ) (hp : p ∈ heatPrimes (h + 4)) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have hf (p : ℕ) (hp : p ∈ heatPrimes (h + 4)) : 0 ≤ f p :=
    mul_nonneg (hlog p hp) (heatWeight_nonneg _ _ _)
  have hsmall : (∑ p ∈ heatPrimes h, f p) ≤ ∑ p ∈ heatPrimes (h + 4), f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (heat_subset _) (fun p hp _ => hf p hp)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le))
  rw [← nsmul_eq_mul, ← Finset.sum_const, shortPrimeSet, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := heat_subset h hp
  by_cases hle : Real.log p ≤ h + 5
  · rw [if_pos hle]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hf _ hp')))
    have hu : heatWeight h 4 (Real.log p) ≤ 1 / Real.sqrt (Real.pi * 4) :=
      div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
        (Real.sqrt_nonneg _)
    refine (mul_le_mul hle hu (heatWeight_nonneg _ _ _) (by linarith)).trans_eq ?_
    ring
  · rw [if_neg hle, zero_add]
    unfold f
    rw [mul_left_comm (Real.exp (-6))]
    exact mul_le_mul_of_nonneg_left (heat_shift_bound (lt_of_not_ge hle)) (hlog _ hp')

def fourError : ℝ := 1 / 2 + cancellationCost (2 / 5) * Real.exp (-(2 / 5) * 4)

theorem gaussian_four_absolute (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    {h : ℝ} (hh : h = 4 * (j : ℝ)) :
    |(∑ p ∈ heatPrimes h, Real.log p * heatWeight h 4 (Real.log p)) - Real.exp (h + 1)| ≤
      fourError * Real.exp (h / 2 + 1 / 4) := by
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : (0 : ℝ) < j := by linarith
  have hw : h / (j : ℝ) = 4 := (div_eq_iff hpos.ne').mpr hh
  have he := runReading_ordinate_rate hr hj hw.ge (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num) (by linarith)
  have hb : |runReading j h| ≤ fourError := by
    rw [hw] at he
    rw [fourError, abs_le]
    constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]
  rw [runReading, runMain, runPrimeSum] at hb
  simp_rw [hw, show (4 : ℝ) / 4 = 1 by norm_num, show (4 : ℝ) / 16 = 1 / 4 by norm_num] at hb
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), abs_sub_comm] at hb
  exact hb

def localCountFloor (h : ℝ) : ℝ :=
  ((Real.exp (h + 1) - fourError * Real.exp (h / 2 + 1 / 4)) -
    Real.exp (-6) * (Real.exp (h + 4 + 1) + fourError * Real.exp ((h + 4) / 2 + 1 / 4))) /
      ((h + 5) / Real.sqrt (Real.pi * 4))

theorem localCountFloor_le (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    {h : ℝ} (hh : h = 4 * (j : ℝ)) :
    localCountFloor h ≤ (shortPrimeSet h).card := by
  have hh' : 0 ≤ h := by rw [hh]; positivity
  have h₀ := (abs_le.mp (gaussian_four_absolute hr hj hh)).1
  have h₁ := (abs_le.mp (gaussian_four_absolute hr (j := j + 1) (by omega)
    (h := h + 4) (by rw [hh, Nat.cast_add, Nat.cast_one]; ring))).2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-6)).le
  rw [localCountFloor, div_le_iff₀ (by positivity : 0 < (h + 5) / Real.sqrt (Real.pi * 4))]
  linarith only [h₀, h₂, localize_gaussian_count hh']

/-- Short shifts of *actual primes*. If L is any lower bound at most the
observed count floor and L ≥ 2B, there are at least L ordered pairs. -/
theorem gaussian_short_pairs (hr : RiemannHypothesis) {j B H : ℕ} (hj : 4 ≤ j)
    {h L : ℝ} (hh : h = 4 * (j : ℝ)) (hH : 0 < H) (hB : 0 < B)
    (hspan : Real.exp (h + 5) < (B : ℝ) * H)
    (hl : L ≤ localCountFloor h) (hl' : 2 * (B : ℝ) ≤ L) :
    L ≤ closePairCount (shortPrimeSet h) H := by
  have hc := hl.trans (localCountFloor_le hr hj hh)
  have hs (p : ℕ) (hp : p ∈ shortPrimeSet h) : p < B * H := by
    exact_mod_cast (shortPrimeSet_spec hp).2.trans_lt hspan
  have hb := closePairCount_lower hH hs
  have hp : 0 < (B : ℝ) := by positivity
  have hn := mul_le_mul_of_nonneg_right (hl'.trans hc)
    (Nat.cast_nonneg (α := ℝ) (shortPrimeSet h).card)
  apply hc.trans
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb, hn]

private theorem exp_four_bound : Real.exp 4 ≤ 60 := by
  have h : Real.exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le h 4
  rw [show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
  linarith only [hp]

private theorem exp_two_lower : 5 ≤ Real.exp 2 := by
  have h : 5 / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem localCountFloor_lower {h : ℝ} (hh : 0 ≤ h)
    (hlarge : 20 * (fourError * Real.exp (1 / 4) + Real.exp (-6) *
      (fourError * Real.exp (2 + 1 / 4))) ≤ Real.exp (h / 2 + 1)) :
    Real.exp (h + 5) / (24 * (h + 5)) ≤ localCountFloor h := by
  let e := fourError * Real.exp (h / 2 + 1 / 4) +
    Real.exp (-6) * (fourError * Real.exp ((h + 4) / 2 + 1 / 4))
  have he : 20 * e ≤ Real.exp (h + 1) := by
    have h' := mul_le_mul_of_nonneg_right hlarge (Real.exp_pos (h / 2)).le
    rw [mul_assoc, add_mul, mul_assoc fourError, ← Real.exp_add, mul_assoc (Real.exp (-6)),
      mul_assoc fourError, ← Real.exp_add, ← Real.exp_add] at h'
    rw [show 1 / 4 + h / 2 = h / 2 + 1 / 4 by ring,
      show 2 + 1 / 4 + h / 2 = (h + 4) / 2 + 1 / 4 by ring,
      show h / 2 + 1 + h / 2 = h + 1 by ring] at h'
    exact h'
  have hx : 5 * (Real.exp (-6) * Real.exp (h + 4 + 1)) ≤ Real.exp (h + 1) := by
    have h' := mul_le_mul_of_nonneg_right exp_two_lower (Real.exp_pos (h - 1)).le
    rw [← Real.exp_add, show 2 + (h - 1) = h + 1 by ring] at h'
    rw [← Real.exp_add, show -6 + (h + 4 + 1) = h - 1 by ring]
    exact h'
  let y := Real.exp (h + 1) - fourError * Real.exp (h / 2 + 1 / 4) -
    Real.exp (-6) * (Real.exp (h + 4 + 1) + fourError * Real.exp ((h + 4) / 2 + 1 / 4))
  have hy : 3 / 4 * Real.exp (h + 1) ≤ y := by
    unfold y
    unfold e at he
    linarith only [he, hx]
  have hs : 10 / 3 ≤ Real.sqrt (Real.pi * 4) := by
    apply Real.le_sqrt_of_sq_le
    linarith [Real.pi_gt_three]
  have ht := mul_le_mul_of_nonneg_left exp_four_bound (Real.exp_pos (h + 1)).le
  rw [← Real.exp_add, show h + 1 + 4 = h + 5 by ring] at ht
  have hy' : 0 ≤ y := le_trans (by positivity) hy
  have hu := mul_le_mul hy hs (by norm_num) hy'
  change _ ≤ y / ((h + 5) / Real.sqrt (Real.pi * 4))
  have hp : 0 < h + 5 := by positivity
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right ht hp.le, mul_le_mul_of_nonneg_right hu hp.le]

/-- A concrete logarithmic range for an aggregate of distinct prime pairs. -/
theorem gaussian_pairs_log (hr : RiemannHypothesis) {j H : ℕ} (hj : 4 ≤ j)
    {h : ℝ} (hh : h = 4 * (j : ℝ)) (hH : 64 * (h + 5) ≤ H)
    (hlarge : 20 * (fourError * Real.exp (1 / 4) + Real.exp (-6) *
      (fourError * Real.exp (2 + 1 / 4))) ≤ Real.exp (h / 2 + 1))
    (hx : 192 * (h + 5) ≤ Real.exp (h + 5)) :
    Real.exp (h + 5) / (24 * (h + 5)) ≤ closePairCount (shortPrimeSet h) H := by
  have hn : 0 ≤ h := by rw [hh]; positivity
  have hp : 0 < (H : ℝ) := by linarith
  let B := ⌊Real.exp (h + 5) / (H : ℝ)⌋₊ + 1
  have hb : Real.exp (h + 5) / (H : ℝ) < (B : ℝ) := by
    unfold B
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine gaussian_short_pairs hr hj hh (by exact_mod_cast hp) (B := B)
    (by unfold B; omega) ((div_lt_iff₀ hp).mp hb) (localCountFloor_lower hn hlarge) ?_
  have hu : (B : ℝ) ≤ Real.exp (h + 5) / (64 * (h + 5)) + 1 := by
    unfold B
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hH)) le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)) ?_
  have hpos : 0 < h + 5 := by positivity
  field_simp
  linarith only [hx]


theorem gaussian_pairs_eventually (hr : RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop, ∀ H : ℕ, 64 * (4 * (j : ℝ) + 5) ≤ H →
      Real.exp (4 * (j : ℝ) + 5) / (24 * (4 * (j : ℝ) + 5)) ≤
        closePairCount (shortPrimeSet (4 * (j : ℝ))) H := by
  let C := 20 * (fourError * Real.exp (1 / 4) + Real.exp (-6) * (fourError * Real.exp (2 + 1 / 4)))
  filter_upwards [eventually_ge_atTop (200 : ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop C]
    with j hj hc
  intro H hH
  have hj' : (200 : ℝ) ≤ j := by exact_mod_cast hj
  let h := 4 * (j : ℝ)
  refine gaussian_pairs_log hr (by omega : 4 ≤ j) rfl hH ?_ ?_
  · change C ≤ Real.exp (h / 2 + 1)
    exact (show C ≤ h / 2 + 1 + 1 by unfold h; linarith).trans (Real.add_one_le_exp _)
  · have hl := Real.add_one_le_exp ((h + 5) / 2)
    have hh : 800 ≤ h := by unfold h; linarith
    have hs := pow_le_pow_left₀ (show 0 ≤ (h + 5) / 2 + 1 by linarith) hl 2
    rw [sq (Real.exp _), ← Real.exp_add, show (h + 5) / 2 + (h + 5) / 2 = h + 5 by ring] at hs
    change 192 * (h + 5) ≤ _
    exact le_trans (by nlinarith only [hh] : 192 * (h + 5) ≤ ((h + 5) / 2 + 1) ^ 2) hs

#print axioms gaussian_pairs_eventually
#print axioms bin_second_moment
#print axioms gaussian_short_pairs
#print axioms gaussian_pairs_log

end RiemannResearch.Analysis.PrimeRuns
