/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZSampling
import RiemannResearch.Analysis.HaarFMZGaussian
import RiemannResearch.Analysis.HaarFMZAllowance
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.HaarFMZDyadicEnergy
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.ActualRationalLandauLogPowers
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Smaller common heights for the Gaussian deficit and dyadic energy

The unconditional transfer operates on a short initial segment in the
necessity argument. Only the converse uses RH on the full block.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HaarFMZEnergy
open ActualZeroOrdinate FMZQuantitativeEndpoint GaussianPrimePowerTest MontgomeryFormFactor
open PrimePhasePassage PrimePhasePassage.SharedArray

/-- The former scale argument giving exactly the new height. -/
def sampleScale (a Y : ℝ) := Y ^ (a / 10)

theorem height_sampleScale {Y : ℝ} (hY : 0 ≤ Y) (a : ℝ) :
    height (sampleScale a Y) = powerHeight a Y := by
  unfold height sampleScale powerHeight
  rw [← Real.rpow_mul_natCast hY]
  rw [show a / 10 * ↑(10:ℕ) = a by push_cast; ring]

/-- This is the conditional part. All orders up to the original cutoff
can be read under RH with any fixed positive height exponent. -/
theorem mode_power_of_RH {a : ℝ} (ha : 0 < a) (hRH : RiemannHypothesis) :
    ∀ᶠ Y : ℝ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Y →
      ‖mode (powerHeight a Y) p + (rationalLandauMain p 1 : ℂ)‖ ≤ 1 / Y^5 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (6 / a)
  obtain ⟨K,hK,h⟩ := eventually_rational_landau_error_le_inv_log_pow q
  filter_upwards [(powerHeight_tendsto ha).eventually h,
    log_power_small ha (by norm_num : (0:ℝ) < 1/8) 1,
    eventually_gt_atTop (1:ℝ), eventually_ge_atTop K] with Y ht hl hy hk p hp hpy
  have hy0 := zero_lt_one.trans hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hlog : Real.log p ≤ Real.log (powerHeight a Y) / 8 := by
    rw [powerHeight,Real.log_exp]
    rw [Real.rpow_one] at hl
    linarith only [Real.log_le_log hp0 hpy,hl]
  have hh := ht p 1 le_rfl hp.one_lt hlog
  have hn : (powerHeight a Y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [Nat.cast_one,div_one,landau_eq_ordinate_of_cutoff _ _ (fun ρ hρ =>
    RH_implies_on_line hRH (mem_cutoff.mp hρ).1),Complex.ofReal_mul,add_div,
    mul_div_cancel_left₀ _ hn] at hh
  refine hh.trans ?_
  rw [powerHeight,Real.log_exp,← Real.rpow_mul_natCast hy0.le]
  have hm : (6:ℝ) ≤ a * q := by linarith [(div_lt_iff₀ ha).mp hq]
  calc
    _ ≤ Y / Y^(a * (q:ℝ)) := div_le_div_of_nonneg_right hk (by positivity)
    _ ≤ Y / Y^(6:ℝ) := div_le_div_of_nonneg_left hy0.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hy.le hm)
    _ = _ := by rw [show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.rpow_natCast]; field_simp

/-- Unconditional comparison on the entire original support for a > 1. -/
theorem reading_power_close {a : ℝ} (ha : 1 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ Y : ℝ, limitY k m ≤ Y →
      |reading (sampleScale a Y) k m - primeReading k m| ≤ 1 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (energy_power_vanish ha zero_lt_one)
  filter_upwards [eventually_gt_atTop (0:ℕ),limitY_large.eventually_ge_atTop B,
    limitY_large.eventually_ge_atTop 1] with k hk h1 h2 m hm Y hy
  have hx := limitY_mono k (show 1 ≤ m from hm)
  have hX := h2.trans hx
  apply reading_close_of_energy hk hm
  rw [height_sampleScale (zero_le_one.trans (hX.trans hy))]
  exact hB Y ((h1.trans hx).trans hy) _ hX hy _ (fun p _ => bell_mem k m p)

/-- Only the converse of the criterion below needs full-support control for
arbitrary a > 0. -/
theorem reading_power_of_RH {a : ℝ} (ha : 0 < a) (hRH : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ Y : ℝ, limitY k m ≤ Y →
      |reading (sampleScale a Y) k m - primeReading k m| ≤ 1 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (mode_power_of_RH ha hRH)
  filter_upwards [eventually_gt_atTop (0:ℕ),limitY_large.eventually_ge_atTop B,
    limitY_large.eventually_ge_atTop (3*weightCap),
    limitY_large.eventually_ge_atTop 1] with k hk h1 h2 h3 m hm Y hy
  have hx := limitY_mono k (show 1 ≤ m from hm)
  have hX := h3.trans hx
  have hY := hX.trans hy
  apply reading_close_of_energy hk hm
  rw [height_sampleScale (zero_le_one.trans hY)]
  refine (energy_of_mode hY (hB Y ((h1.trans hx).trans hy)) _ hX hy _
    (fun p _ => bell_mem k m p)).trans (div_le_one_of_le₀ ?_ (sq_nonneg _))
  exact ((h2.trans hx).trans hy).trans (le_self_pow₀ hY (by decide : 2 ≠ 0))

/-- Losing a logarithm in the width makes the old height admissible on a
prefix, even when the stride and the common cutoff vary arbitrarily. -/
theorem prefix_fit {a : ℝ} (ha : 0 < a) (p A : ℝ) :
    ∀ᶠ k : ℕ in atTop, sparseWidth p (A+1) k ≤ sparseWidth p A k ∧
      ∀ d : ℕ, ∀ Y : ℝ, limitY k (d*sparseWidth p A k) ≤ Y →
        limitY k (d*sparseWidth p (A+1) k) ≤ sampleScale a Y := by
  have ht : Tendsto (fun k : ℕ => Real.log (2*(k:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (20/a)]
    with k h1 h2
  let l := Real.log (2*(k:ℝ))
  let x := (2*(k:ℝ))^p/(2*l^A)
  have hl : 1 ≤ l := h1
  have hl0 := zero_lt_one.trans_le hl
  have hx : 0 ≤ x := by unfold x; positivity
  have hf : (2*(k:ℝ))^p / (2*l^(A+1)) = x/l := by
    rw [Real.rpow_add hl0,Real.rpow_one]
    unfold x
    field_simp <;> ring
  unfold sparseWidth
  rw [hf]
  change ⌊x/l⌋₊ ≤ ⌊x⌋₊ ∧ ∀ d : ℕ, ∀ Y : ℝ, limitY k (d*⌊x⌋₊) ≤ Y →
    limitY k (d*⌊x/l⌋₊) ≤ sampleScale a Y
  have hw : ⌊x/l⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx hl)
  have hsmall : (⌊x/l⌋₊:ℝ) ≤ (a/10) * (⌊x⌋₊:ℝ) := by
    by_cases hz : ⌊x⌋₊ = 0
    · simp [Nat.eq_zero_of_le_zero (hw.trans (le_of_eq hz)),hz]
    have hnat : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hle : x ≤ 2 * (⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hxl := (le_div_iff₀ hl0).mp (Nat.floor_le (div_nonneg hx hl0.le))
    have hla : 20 ≤ l * a := (div_le_iff₀ ha).mp h2
    linarith only [mul_le_mul_of_nonneg_right (hxl.trans hle) ha.le,
      mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) ⌊x/l⌋₊)]
  refine ⟨hw,?_⟩
  intro d Y hY
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hY (by positivity : 0 ≤ a/10))
  unfold limitY center
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (d:ℝ) * (k:ℝ)^4 by positivity)]

def PowerSuccess (a A : ℝ) (k : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ Y : ℝ, limitY k (d*sparseWidth 1 A k) ≤ Y ∧
    ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      reading (sampleScale a Y) k (d*j) ≤ (k:ℝ)^2

theorem powerSuccess_iff_RH {a : ℝ} (ha : 0 < a) (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, PowerSuccess a A k) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (success_iff_RH (A+1)).mp
    refine (h.and_eventually (prefix_fit ha 1 A)).mono ?_
    rintro k ⟨⟨d,hd,Y,hY,hj⟩,hw,hfit⟩
    exact ⟨d,hd,sampleScale a Y,hfit d Y hY,fun j hj0 hjk => hj j hj0 (hjk.trans hw)⟩
  · intro h
    have hf := (cofinal_sparse_deficit_iff_RH A).mpr h
    refine (hf.and_eventually ((reading_power_of_RH ha h).and
      (eventually_ge_atTop (2:ℕ)))).mono ?_
    rintro k ⟨⟨d,hD,hprime⟩,hc,hk⟩
    let Y := limitY k (d*sparseWidth 1 A k)
    refine ⟨d,hD,Y,le_rfl,?_⟩
    intro j hj hj'
    have hx := limitY_mono k (Nat.mul_le_mul_left d hj')
    have hh := (abs_le.mp (hc (d*j) (Nat.mul_pos hD hj) Y hx)).2
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hh,hprime j hj hj',hk']

/-- The total positive deficit permits any fixed a > 0. The short-prefix
implication uses no RH assumption. -/
theorem totalDeficit_power_iff_RH {a : ℝ} (ha : 0 < a) :
    (∃ᶠ k : ℕ in atTop, totalDeficit k (sampleScale a (limitY k k)) ≤ (k:ℝ)^2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (powerSuccess_iff_RH ha 0).mp
    refine h.mono ?_
    intro k hk
    unfold PowerSuccess
    rw [sparseWidth_one, Real.rpow_zero, div_one, Nat.floor_natCast]
    refine ⟨1,by decide, limitY k k, by simp, ?_⟩
    intro j hj hk'
    rw [one_mul]
    have hmem := Finset.mem_Icc.mpr (show 1 ≤ j ∧ j ≤ k from ⟨hj,hk'⟩)
    refine le_trans (le_max_left _ 0) (le_trans ?_ hk)
    exact Finset.single_le_sum (f := fun r => max (reading (sampleScale a (limitY k k)) k r) 0)
      (fun i _ => le_max_right _ _) hmem
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks (maximalDisplacement_eq_zero_iff_RH.mpr h).le,
      reading_power_of_RH ha h, eventually_ge_atTop (2:ℕ)] with k ha' hc hk
    have hr : ∀ j ∈ Finset.Icc 1 k, max (reading (sampleScale a (limitY k k)) k j) 0 ≤ 2 := by
      intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have he := (abs_le.mp (hc j hl _ (limitY_mono k hu))).2
      have hp := (abs_le.mp (ha' j 1 1 hl (by decide) 0 (by decide))).2
      simp only [Nat.add_zero,one_mul,heatScale,zero_mul,Real.exp_zero] at hp
      exact max_le (by linarith only [he,hp]) (by norm_num)
    refine (Finset.sum_le_sum hr).trans ?_
    rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hk']

/-- Transfer the exponential allowance using the same prefix argument. -/
theorem strip_of_power_allowance {a : ℝ} (ha₀ : 0 < a) {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hp : 3*(1/2-b)/(3/2-b) ≤ 1-η)
    (h : ∃ᶠ k : ℕ in atTop, ∃ Y : ℝ, limitY k k ≤ Y ∧
      totalDeficit k (sampleScale a Y) + 1 ≤ allowance b η k) :
    maximalDisplacement ≤ b := by
  apply (cofinal_sparse_deficit_iff_strip hb.le hp 1).mp
  refine (h.and_eventually (reading_close.and ((eventually_gt_atTop (0:ℕ)).and
    (prefix_fit ha₀ (1-η) 0)))).mono ?_
  rintro k ⟨⟨Y,hY,ha⟩,hclose,hk,hw,hy⟩
  obtain ⟨d,hd,hlo,hfit⟩ := stride_fit hk hη
  simp only [zero_add] at hw hy
  have hsc := hy d Y ((limitY_mono k hfit).trans hY)
  refine ⟨d,hd,?_⟩
  intro j hj hj'
  have hm := Nat.mul_pos hd hj
  have hu := (Nat.mul_le_mul_left d (hj'.trans hw)).trans hfit
  have hx := (abs_le.mp (hclose (d*j) hm _
    ((limitY_mono k (Nat.mul_le_mul_left d hj')).trans hsc))).1
  have hs : reading (sampleScale a Y) k (d*j) ≤ totalDeficit k (sampleScale a Y) := by
    refine le_trans (le_max_left _ 0) ?_
    apply Finset.single_le_sum (f := fun r => max (reading (sampleScale a Y) k r) 0)
      (fun i _ => le_max_right _ _)
    exact Finset.mem_Icc.mpr ⟨hm,hu⟩
  refine le_trans (show primeReading k (d*j) ≤ totalDeficit k (sampleScale a Y) + 1 by
    linarith only [hx,hs])
    (ha.trans ?_)
  have hdm : (d:ℝ) ≤ ↑(d*j) := by
    exact_mod_cast (Nat.le_mul_of_pos_right d hj)
  unfold allowance heatScale
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right
    (show (2*(k:ℝ))^η ≤ 2*(↑(d*j):ℝ) by linarith only [hlo,hdm])
    (show 0 ≤ b*(k:ℝ)^4 by positivity)
  linarith only [hmul]

/-- Permit exponential loss and an observation height depending on the strip. -/
theorem allowance_power_iff_RH {a : ℝ} (ha : 0 < a) :
    (∀ b : ℝ, 0 < b → b < 1/2 → ∃ᶠ k : ℕ in atTop,
      ∃ Y : ℝ, limitY k k ≤ Y ∧ totalDeficit k (sampleScale a Y) + 1 ≤ allowance b (gain b) k) ↔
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
    exact hbd.not_ge (strip_of_power_allowance ha hb hg hp (h b hb hhalf))
  · intro hr b hb hh
    have hg : 0 ≤ gain b := div_nonneg (by positivity) (by linarith)
    refine (((totalDeficit_power_iff_RH ha).mpr hr).and_eventually
      ((heat_room (show 0 < b/2 by positivity)).and (eventually_ge_atTop (1:ℕ)))).mono ?_
    rintro k ⟨hd,hu,hk⟩
    refine ⟨limitY k k,le_rfl,(add_le_add hd le_rfl).trans ((hu 1 (by decide)).trans ?_)⟩
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have ht := Real.one_le_rpow (show (1:ℝ) ≤ 2*(k:ℝ) by linarith) hg
    unfold allowance heatScale
    rw [Nat.cast_one]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)

def blockAt (a : ℝ) (M : ℕ) :=
  energy (powerHeight a (4*(M:ℝ))) (4*(M:ℝ)) (blockWeight M)

/-- The endpoint count and parity loss are unchanged. -/
theorem blockEnergy_power {a s ε : ℝ} (ha : 1 / 2 < a) (hs : 1 + s < a) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, |blockAt a M - blockSum M| ≤ ε / (4*(M:ℝ)) ^ s := by
  have h : Tendsto (fun M : ℕ => 4*(M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  filter_upwards [h.eventually (energy_power ha hs hε), h.eventually_ge_atTop 1] with M he hm
  rw [blockSum_eq]
  exact he _ le_rfl _ hm le_rfl _ (fun p hp => blockWeight_mem M p (prime_bounds hm hp).2.1)

theorem blockEnergy_sqrt {a ε : ℝ} (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, |blockAt a M - blockSum M| ≤ ε * Real.sqrt M := by
  filter_upwards [blockEnergy_power (s := -(1/2)) ha (by linarith) (half_pos hε)]
    with M hm
  refine hm.trans_eq ?_
  rw [Real.rpow_neg (by positivity),div_inv_eq_mul,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  ring

/-- Transport the dyadic sign criterion with its two distinct analytic
obligations exposed. Neither hypothesis is supplied by transfer. -/
theorem blockSign_iff_of_margins {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c)
    (hupper : RiemannHypothesis → ∀ᶠ M : ℕ in atTop,
      blockSum M ≤ M * Real.log 2 - c * Real.sqrt M)
    (hdetect : (∀ᶠ M : ℕ in atTop, blockSum M ≤ M * Real.log 2 + c * Real.sqrt M) →
      RiemannHypothesis) :
    (∀ᶠ M : ℕ in atTop, blockAt a M ≤ M * Real.log 2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply hdetect
    filter_upwards [h,blockEnergy_sqrt ha hc] with M hm he
    linarith only [hm,(abs_le.mp he).1]
  · intro h
    filter_upwards [hupper h,blockEnergy_sqrt ha hc] with M hm he
    linarith only [hm,(abs_le.mp he).2]

open Lean in
run_cmd do
  for decl in [``prime_mode_rate, ``weight_mul_main, ``primeGramRows, ``primeModeMass,
      ``energy_bessel, ``energy_power, ``energy_power_vanish, ``energy_power_inverse_sq,
      ``reading_power_close, ``powerSuccess_iff_RH, ``totalDeficit_power_iff_RH,
      ``strip_of_power_allowance, ``allowance_power_iff_RH,
      ``blockEnergy_power, ``blockEnergy_sqrt, ``blockSign_iff_of_margins] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HaarFMZEnergy
