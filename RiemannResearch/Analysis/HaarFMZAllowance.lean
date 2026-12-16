/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZGaussian
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.GaussianPrimePowerTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A quantitative alternative for the total Haar–FMZ deficit

Source: user-provided Haar–FMZ prime energy note, section 2, for the modes.
Use the density exponent of GaussianPrimeDeficit to fit a long stride in
the first k orders. This upgrades a polynomial tolerance to an explicit
exponential tolerance. Each strip implication is one way.
-/
noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.HaarFMZEnergy
open GaussianPrimePowerTest MontgomeryFormFactor
open PrimePhasePassage PrimePhasePassage.SharedArray

def allowance (b η : ℝ) (k : ℕ) :=
  Real.exp (b/2 * ((2*(k:ℝ))^η * (k:ℝ)^4))

/-- Choose a stride filling the complementary power of the block length. -/
theorem stride_fit {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 ≤ η) :
    ∃ d : ℕ, 0 < d ∧ (2*(k:ℝ))^η ≤ 2*(d:ℝ) ∧
      d * sparseWidth (1-η) 0 k ≤ k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  let x : ℝ := 2*(k:ℝ)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hx' : 0 < x := by linarith
  have hl := Real.one_le_rpow hx hη
  let d := ⌊x^η⌋₊
  have hd : 1 ≤ d := Nat.le_floor (by simpa using hl)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d, hd, ?_, ?_⟩
  · change x^η ≤ 2*(d:ℝ)
    have hh : x^η < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · rw [sparseWidth,Real.rpow_zero,mul_one]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    change (d:ℝ) * (⌊x^(1-η)/2⌋₊:ℝ) ≤ k
    calc
      _ ≤ x^η * (x^(1-η)/2) := mul_le_mul (Nat.floor_le (by positivity))
        (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
      _ = k := by
        rw [← mul_div_assoc, ← Real.rpow_add hx', show η + (1-η) = 1 by ring, Real.rpow_one]
        dsimp [x]
        ring

/-- One cofinal upper estimate with a tunable exponent excludes an entire
strip. The observation scale may be selected independently for each k. -/
theorem strip_of_allowance {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hp : 3*(1/2-b)/(3/2-b) ≤ 1-η)
    (h : ∃ᶠ k : ℕ in atTop, ∃ Y : ℝ, limitY k k ≤ Y ∧
      totalDeficit k Y + 1 ≤ allowance b η k) :
    maximalDisplacement ≤ b := by
  apply (cofinal_sparse_deficit_iff_strip hb.le hp 0).mp
  refine (h.and_eventually (reading_close.and (eventually_gt_atTop (0:ℕ)))).mono ?_
  rintro k ⟨⟨Y,hY,ha⟩,hclose,hk⟩
  obtain ⟨d,hd,hlo,hfit⟩ := stride_fit hk hη
  refine ⟨d,hd,?_⟩
  intro j hj hj'
  have hm := Nat.mul_pos hd hj
  have hu := (Nat.mul_le_mul_left d hj').trans hfit
  have hx := (abs_le.mp (hclose (d*j) hm Y ((limitY_mono k hu).trans hY))).1
  have hs : reading Y k (d*j) ≤ totalDeficit k Y := by
    refine le_trans (le_max_left _ 0) ?_
    apply Finset.single_le_sum (f := fun r => max (reading Y k r) 0)
      (fun i _ => le_max_right _ _)
    exact Finset.mem_Icc.mpr ⟨hm,hu⟩
  refine le_trans (show primeReading k (d*j) ≤ totalDeficit k Y + 1 by linarith only [hx,hs])
    (ha.trans ?_)
  have hdm : (d:ℝ) ≤ ↑(d*j) := by
    exact_mod_cast (Nat.le_mul_of_pos_right d hj)
  unfold allowance heatScale
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right
    (show (2*(k:ℝ))^η ≤ 2*(↑(d*j):ℝ) by linarith only [hlo,hdm])
    (show 0 ≤ b*(k:ℝ)^4 by positivity)
  linarith only [hmul]

/-- A zero outside the strip forces excess at every sufficiently large
scale, simultaneously over all admissible observation heights. -/
theorem eventual_excess {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hp : 3*(1/2-b)/(3/2-b) ≤ 1-η) (hd : b < maximalDisplacement) :
    ∀ᶠ k : ℕ in atTop, ∀ Y : ℝ, limitY k k ≤ Y →
      allowance b η k < totalDeficit k Y + 1 := by
  by_contra hh
  apply hd.not_ge
  apply strip_of_allowance hb hη hp
  change ¬ ∀ᶠ k : ℕ in atTop, ¬ (∃ Y : ℝ, limitY k k ≤ Y ∧
      totalDeficit k Y + 1 ≤ allowance b η k)
  intro he
  apply hh
  filter_upwards [he] with k hn Y hY
  exact lt_of_not_ge fun hle => hn ⟨Y,hY,hle⟩

def gain (b : ℝ) := 2*b/(3/2-b)

/-- The cofinal scales and the common ordinate height may depend on b. -/
theorem allowance_iff_RH :
    (∀ b : ℝ, 0 < b → b < 1/2 → ∃ᶠ k : ℕ in atTop,
      ∃ Y : ℝ, limitY k k ≤ Y ∧ totalDeficit k Y + 1 ≤ allowance b (gain b) k) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    rw [← maximalDisplacement_eq_zero_iff_RH]
    refine le_antisymm ?_ maximalDisplacement_nonneg
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
    obtain ⟨hbd,hhalf⟩ := lt_min_iff.mp hb'
    have hg : 0 ≤ gain b := div_nonneg (by positivity) (by linarith)
    have hp : 3*(1/2-b)/(3/2-b) ≤ 1-gain b := by
      unfold gain
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by linarith)]
      linarith
    exact hbd.not_ge (strip_of_allowance hb hg hp (h b hb hhalf))
  · intro hr b hb hh
    have hg : 0 ≤ gain b := div_nonneg (by positivity) (by linarith)
    refine ((totalDeficit_iff_RH.mpr hr).and_eventually
      ((heat_room (show 0 < b/2 by positivity)).and (eventually_ge_atTop (1:ℕ)))).mono ?_
    rintro k ⟨hd,hu,hk⟩
    refine ⟨limitY k k,le_rfl,(add_le_add hd le_rfl).trans ((hu 1 (by decide)).trans ?_)⟩
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have ht := Real.one_le_rpow (show (1:ℝ) ≤ 2*(k:ℝ) by linarith) hg
    unfold allowance heatScale
    rw [Nat.cast_one]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)

open Lean in
run_cmd do
  for decl in [``strip_of_allowance, ``eventual_excess, ``allowance_iff_RH] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HaarFMZEnergy
