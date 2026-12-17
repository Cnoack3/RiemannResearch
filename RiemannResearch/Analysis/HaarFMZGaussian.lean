/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZActualEnergy
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Gaussian tests of actual Haar–FMZ prime energies

Source: user-provided Haar–FMZ prime energy note, section 2. We replace
the spline test by the project's Gaussian prime test. A single height
can serve an entire block. A large positive shortfall at even one reading
is visible in the aggregate. No comparison for tensors is imported.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.HaarFMZEnergy
open ActualZeroOrdinate GaussianPrimePowerTest MontgomeryFormFactor
open PrimePhasePassage PrimePhasePassage.SharedArray

def center (k m : ℕ) := (m:ℝ)*(k:ℝ)^4
def varianceScale (k m : ℕ) := (m:ℝ)*(k:ℝ)^2
def limitY (k m : ℕ) := Real.exp (2 * center k m)
def bell (k m p : ℕ) :=
  Real.exp (-((Real.log p - center k m)^2) / varianceScale k m)

/-- Actual normalized one-sided reading. Y sets the common sampling height.
The underlying prime support is truncated at exp(2 m k^4). -/
def reading (Y : ℝ) (k m : ℕ) :=
  let n := center k m
  let a := varianceScale k m
  (Real.exp (n+a/4) - energy (height Y) (limitY k m) (bell k m) /
    Real.sqrt (Real.pi * a)) / Real.exp (n/2+a/16)

theorem limitY_mono (k : ℕ) {m r : ℕ} (h : m ≤ r) : limitY k m ≤ limitY k r := by
  unfold limitY center
  gcongr

theorem bell_mem (k m p : ℕ) : 0 ≤ bell k m p ∧ bell k m p ≤ 1 := by
  have ha : 0 ≤ varianceScale k m := by unfold varianceScale; positivity
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha)⟩

theorem limitY_large : Tendsto (fun k => limitY k 1) atTop atTop := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa [limitY, center, Function.comp_def] using Real.tendsto_exp_atTop.comp
    (h.const_mul_atTop (by norm_num : (0:ℝ) < 2))

/-- Unit energy transfer suffices at any common sampling argument. -/
theorem reading_close_of_energy {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {Y : ℝ}
    (hu : |energy (height Y) (limitY k m) (bell k m) -
      ∑ p ∈ primes (limitY k m), bell k m p * Real.log p| ≤ 1) :
    |reading Y k m - primeReading k m| ≤ 1 := by
  have ha : 1 ≤ varianceScale k m := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
    exact one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hk')
  have hs : 1 ≤ Real.sqrt (Real.pi * varianceScale k m) := by
    apply Real.one_le_sqrt.mpr
    exact (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) ha)
  have hd : 1 ≤ Real.exp (center k m/2+varianceScale k m/16) := by
    apply Real.one_le_exp_iff.mpr
    unfold center varianceScale
    positivity
  let G := ∑ p ∈ primes (limitY k m), bell k m p * Real.log p
  have hdef : primeReading k m =
      (Real.exp (center k m + varianceScale k m/4) - G /
        Real.sqrt (Real.pi * varianceScale k m)) / Real.exp (center k m/2+varianceScale k m/16) := by
    simp only [primeReading,G,primes,bell,center,varianceScale,limitY]
    simp only [mul_comm (Real.log _)]
  rw [hdef]
  simp only [reading]
  rw [← sub_div,sub_sub_sub_cancel_left,← sub_div,abs_div,abs_div,
    abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
  exact div_le_one_of_le₀ ((div_le_one_of_le₀ (hu.trans hs)
    (zero_le_one.trans hs)).trans hd) (zero_le_one.trans hd)

/-- Uniform over every order and every permissible observation scale.
The ordinate sum includes analytic multiplicities. -/
theorem reading_close :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ Y : ℝ, limitY k m ≤ Y →
    |reading Y k m - primeReading k m| ≤ 1 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp energy_uniform
  filter_upwards [eventually_gt_atTop (0:ℕ),limitY_large.eventually_ge_atTop B,
    limitY_large.eventually_ge_atTop (3*weightCap),
    limitY_large.eventually_ge_atTop 1] with k hk h1 h2 h3 m hm Y hY
  have hf := (limitY_mono k (show 1 ≤ m from hm)).trans hY
  have hy : 1 ≤ Y := h3.trans hf
  have hu : |energy (height Y) (limitY k m) (bell k m) -
      ∑ p ∈ primes (limitY k m), bell k m p * Real.log p| ≤ 1 := by
    have hi := hB Y (h1.trans hf) (limitY k m) (h3.trans (limitY_mono k hm)) hY
      (bell k m) (fun p _ => bell_mem k m p)
    refine hi.trans (div_le_one_of_le₀ ?_ (sq_nonneg Y))
    exact (h2.trans hf).trans (le_self_pow₀ hy (by decide : 2 ≠ 0))
  exact reading_close_of_energy hk hm hu

/-- Allow an error growing as k², even at a height chosen after seeing all modes.
One common height and one arbitrary positive stride serve all the readings. -/
def Success (A : ℝ) (k : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ Y : ℝ, limitY k (d*sparseWidth 1 A k) ≤ Y ∧
    ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k → reading Y k (d*j) ≤ (k:ℝ)^2

theorem heat_room {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → (k:ℝ)^2 + 1 ≤ heatScale b k m := by
  have hh : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(hh.const_mul_atTop hb).eventually_ge_atTop 1] with k hk m hm
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have h : 1 ≤ b * (k:ℝ)^2 := hk
  have h' := one_le_mul_of_one_le_of_one_le h hm'
  unfold heatScale
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (k:ℝ))]

/-- Actual finite-height positive energies suffice for the critical line.
The arithmetic existence of cofinal successes is the remaining question. -/
theorem success_iff_RH (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, Success A k) ↔ RiemannHypothesis := by
  constructor
  · intro h
    rw [← maximalDisplacement_eq_zero_iff_RH]
    refine le_antisymm ?_ maximalDisplacement_nonneg
    by_contra! hpos
    obtain ⟨b,hb,hbd⟩ := exists_between hpos
    have hd : maximalDisplacement ≤ 1/2 := by
      apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
      rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
      · norm_num
      · obtain ⟨_,h₀,h₁⟩ := (mem_cutoff.mp hρ).1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hp : 3*(1/2-b)/(3/2-b) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    apply hbd.not_ge
    apply (cofinal_sparse_deficit_iff_strip hb.le hp A).mp
    refine (h.and_eventually (reading_close.and (heat_room hb))).mono ?_
    rintro k ⟨⟨d,hD,Y,hY,hread⟩,hc,hr⟩
    refine ⟨d,hD,?_⟩
    intro j hj hj'
    have hx := (limitY_mono k (Nat.mul_le_mul_left d hj')).trans hY
    have hh := (abs_le.mp (hc (d*j) (Nat.mul_pos hD hj) Y hx)).1
    exact le_trans (by linarith only [hh,hread j hj hj']) (hr _ (Nat.mul_pos hD hj))
  · intro h
    have hf := (cofinal_sparse_deficit_iff_RH A).mpr h
    refine (hf.and_eventually (reading_close.and (eventually_ge_atTop (2:ℕ)))).mono ?_
    rintro k ⟨⟨d,hD,hprime⟩,hc,hk⟩
    let Y := limitY k (d*sparseWidth 1 A k)
    refine ⟨d,hD,Y,le_rfl,?_⟩
    intro j hj hj'
    have hx := limitY_mono k (Nat.mul_le_mul_left d hj')
    have hh := (abs_le.mp (hc (d*j) (Nat.mul_pos hD hj) Y hx)).2
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hh,hprime j hj hj',hk']

/-- Count every positive deficit, without any cancellation between orders. -/
def totalDeficit (k : ℕ) (Y : ℝ) :=
  ∑ j ∈ Finset.Icc 1 k, max (reading Y k j) 0

theorem totalDeficit_iff_RH :
    (∃ᶠ k : ℕ in atTop, totalDeficit k (limitY k k) ≤ (k:ℝ)^2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (success_iff_RH 0).mp
    refine h.mono ?_
    intro k hk
    unfold Success
    rw [sparseWidth_one, Real.rpow_zero, div_one, Nat.floor_natCast]
    refine ⟨1,by decide, limitY k k, by simp, ?_⟩
    intro j hj hk'
    rw [one_mul]
    have hmem := Finset.mem_Icc.mpr (show 1 ≤ j ∧ j ≤ k from ⟨hj,hk'⟩)
    refine le_trans (le_max_left _ 0) (le_trans ?_ hk)
    exact Finset.single_le_sum (f := fun r => max (reading (limitY k k) k r) 0)
      (fun i _ => le_max_right _ _) hmem
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks (maximalDisplacement_eq_zero_iff_RH.mpr h).le,
      reading_close, eventually_ge_atTop (2:ℕ)] with k ha hc hk
    have hr : ∀ j ∈ Finset.Icc 1 k, max (reading (limitY k k) k j) 0 ≤ 2 := by
      intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have he := (abs_le.mp (hc j hl _ (limitY_mono k hu))).2
      have hp := (abs_le.mp (ha j 1 1 hl (by decide) 0 (by decide))).2
      simp only [Nat.add_zero,one_mul,heatScale,zero_mul,Real.exp_zero] at hp
      exact max_le (by linarith only [he,hp]) (by norm_num)
    refine (Finset.sum_le_sum hr).trans ?_
    rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hk']

open Lean in
run_cmd do
  for decl in [``energy_split, ``prime_energy_identity, ``energy_uniform, ``reading_close,
      ``success_iff_RH, ``totalDeficit_iff_RH] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HaarFMZEnergy
