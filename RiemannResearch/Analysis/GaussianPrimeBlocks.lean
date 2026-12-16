/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiskPowerBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Gaussian prime readings in arbitrarily late strided blocks

Source: user-provided binomial propagation argument and the project's
uniform half correction. The complex sum is doubled by conjugation before
passing to a real reading. Both signs of the centered reading are tested.
Each block uses orders d M, ..., d (M + L - 1) with no upper cutoff on
the positive integers M and d. No arbitrary additive offset modulo d is
asserted. A block on this heat schedule differs from a row of first
differences at fixed valuation.

For a fixed strip, an intermediate abscissa strictly between the test
and an offending zero permits an arbitrary fixed logarithmic saving in
the width at the Ingham exponent. The count comes from the internal
ActualInghamLittlewoodDensity theorem, with all multiplicities retained.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray
open DiskPowerDetection

/-- The actual signed discrepancy after the prime-square correction. -/
def blockRemainder (k m : ℕ) : ℝ := residual k m - 1/2

theorem centered_block_identity (k m : ℕ) :
    primeReading k m - 1/2 = 2 * trace k m + blockRemainder k m := by
  unfold blockRemainder residual
  ring

/-- Retain precisely the copies at or to the right of the fixed abscissa. -/
def retained (k : ℕ) (σ : ℝ) : Finset (Copies (2*(k:ℝ))) :=
  Finset.univ.filter (fun i => σ ≤ i.1.1.re)

theorem retained_count (k : ℕ) (σ : ℝ) :
    ((retained k σ).card : ℝ) = rightInclusiveCount (2*(k:ℝ)) σ := by
  rw [rightInclusiveCount, realSum_eq_copies]
  simp [retained, ← Finset.sum_filter]

theorem retained_le (k : ℕ) (σ : ℝ) : (retained k σ).card ≤ heatCount k := by
  have h := Finset.card_le_univ (retained k σ)
  rw [card_copies] at h
  exact h

def retainedTrace (k : ℕ) (σ : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ retained k σ, (heatAtom k i.1.1 ^ m).re

def omittedTrace (k : ℕ) (σ : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Copies (2*(k:ℝ)))).filter (fun i => ¬ σ ≤ i.1.1.re),
    (heatAtom k i.1.1 ^ m).re

theorem retained_block_identity (k : ℕ) (σ : ℝ) (m : ℕ) :
    primeReading k m - 1/2 =
      2 * retainedTrace k σ m + 2 * omittedTrace k σ m + blockRemainder k m := by
  have he : retainedTrace k σ m + omittedTrace k σ m = trace k m :=
    Finset.sum_filter_add_sum_filter_not _ (fun i : Copies (2*(k:ℝ)) => σ ≤ i.1.1.re)
      (fun i => (heatAtom k i.1.1 ^ m).re)
  rw [centered_block_identity, ← he, mul_add]

/-- The modulus of each omitted term has the ordinate damping even
if there is no uniform horizontal saving below the cutoff. -/
theorem omitted_trace_bound {k : ℕ} (hn : 256 * heatCount k ≤ k^2)
    (a : ℝ) {m : ℕ} (hm : 0 < m) :
    |omittedTrace k (1/2+a) m| ≤ 1 / 16 * heatScale a k m := by
  let D := Real.exp (-((k:ℝ)^2/16))
  have hD : D ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hd : (heatCount k : ℝ) * D ≤ 1/16 := by
    have hn' : 256 * (heatCount k : ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hn
    unfold D
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hn', Real.add_one_le_exp ((k:ℝ)^2/16)]
  let S := (Finset.univ : Finset (Copies (2*(k:ℝ)))).filter
    (fun i => ¬ 1/2 + a ≤ i.1.1.re)
  have hS : (S.card : ℝ) ≤ heatCount k := by
    have h := Finset.card_le_univ S
    rw [card_copies] at h
    exact Nat.cast_le.mpr h
  have hu (i : Copies (2*(k:ℝ))) (hi : i ∈ S) :
      |(heatAtom k i.1.1 ^ m).re| ≤ D * heatScale a k m := by
    have hr : i.1.1.re - 1/2 ≤ a := by
      linarith only [lt_of_not_ge (Finset.mem_filter.mp hi).2]
    have hz := i.1.2
    have hγ := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
    obtain ⟨_,h₀,h₁⟩ := (mem_cutoff.mp hz).1
    have hh : i.1.1.re^2 ≤ i.1.1.im^2 := by nlinarith only [h₀,h₁,hγ]
    have ha : ‖heatAtom k i.1.1‖ ≤ D * Real.exp (a*(k:ℝ)^4) := by
      unfold D
      rw [heatAtom_norm, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (k:ℝ)^4 by positivity),
        mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ))]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ha m).trans ?_
    rw [mul_pow, ← heatScale_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hD0 (pow_le_one₀ hD0 hD)
  unfold omittedTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hu).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hS hD0).trans hd)
    (Real.exp_pos _).le

/-- Every retained zero forces a signed reading on every prescribed
block. The discarded trace and the half correction keep their signs. -/
theorem gaussian_block_peak {k : ℕ} (d M : ℕ) {ρ : ℂ} {σ : ℝ}
    (hρ : ρ ∈ cutoff (2*(k:ℝ))) (hs : σ ≤ ρ.re) :
    ∃ j < 2 * (retained k σ).card, ‖heatAtom k ρ‖^(d*(M+j)) / 4 <
      blockLoss (2 * (retained k σ).card) M *
        |primeReading k (d*(M+j)) - 1/2 - blockRemainder k (d*(M+j)) -
          2 * omittedTrace k σ (d*(M+j))| := by
  classical
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩
  let u : ↥(retained k σ) := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  let z := fun i : ↥(retained k σ) => heatAtom k i.val.1.1 ^ d
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖)
    ⟨u,Finset.mem_univ _⟩
  have ha : ‖heatAtom k ρ‖^d ≤ ‖z i‖ := by
    rw [← norm_pow]
    exact hi u (Finset.mem_univ _)
  have hr : 0 < ‖z i‖ := lt_of_lt_of_le (by rw [heatAtom_norm]; positivity) ha
  obtain ⟨j,hj,h⟩ := real_block_peak z hr (fun l => hi l (Finset.mem_univ _)) i rfl M
  rw [Fintype.card_coe] at hj h
  refine ⟨j,hj,?_⟩
  rw [retained_block_identity k σ, add_sub_cancel_right, add_sub_cancel_right, pow_mul]
  have he : (∑ a, (z a ^ (M+j)).re) = retainedTrace k σ (d*(M+j)) := by
    simp only [z, ← pow_mul]
    exact Finset.sum_attach (retained k σ) (fun i => (heatAtom k i.1.1 ^ (d*(M+j))).re)
  rw [he] at h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ha (M+j)) (by norm_num : (0:ℝ) ≤ 4)) h

/-- A width computed entirely from the heat scale. With p = 1 this is
the integer part of k / log(2k)^A. -/
def sparseWidth (p A : ℝ) (k : ℕ) : ℕ :=
  ⌊(2*(k:ℝ))^p / (2 * (Real.log (2*(k:ℝ)))^A)⌋₊

theorem sparseWidth_one (A : ℝ) (k : ℕ) :
    sparseWidth 1 A k = ⌊(k:ℝ) / (Real.log (2*(k:ℝ)))^A⌋₊ := by
  unfold sparseWidth
  rw [Real.rpow_one, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- A strict gap in the height exponent absorbs any fixed log power. -/
theorem retained_fit {σ p : ℝ} (hσ : 1/2 ≤ σ) (hs : σ ≤ 1)
    (hp : 3 * (1-σ)/(2-σ) < p) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, 2 * (retained k σ).card ≤ sparseWidth p A k := by
  obtain ⟨C,hC,h⟩ := exists_ingham_littlewood_density_all_heights
  let q := 3 * (1-σ)/(2-σ)
  have hT : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hlog := (isLittleO_log_rpow_rpow_atTop (2+q+A)
    (show 0 < p-q from sub_pos.mpr hp)).bound (show 0 < 1/(4*C) by positivity)
  filter_upwards [hT.eventually_ge_atTop 2, hT.eventually hlog] with k hk hL
  let T := 2*(k:ℝ)
  have hT2 : 2 ≤ T := hk
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  change ‖(Real.log T) ^ (2+q+A)‖ ≤ 1/(4*C) * ‖T ^ (p-q)‖ at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hl _), abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.rpow_add hl, Real.rpow_sub ht] at hL
  have hd : rightInclusiveCount T σ ≤ C * (T^q * (Real.log T)^(2+q)) :=
    (h T hT2 σ ⟨hσ,hs⟩).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat, retained_count]
  change 2 * rightInclusiveCount T σ ≤ T^p / (2 * (Real.log T)^A)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  have hq := Real.rpow_pos_of_pos ht q
  field_simp at hL
  linarith only [hL]

/-- A fixed right-hand zero beats a uniform upper bound on the loss.
The count is charged once per starting order, never once per skipped
reading. This estimate is deliberately coarse compared with the finite peak. -/
private theorem eventually_large_atom {T b : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T)
    (hρ : b < ρ.re - 1/2) :
    ∀ᶠ k : ℕ in atTop, ρ ∈ cutoff (2*(k:ℝ)) ∧
      8 * 3^(8*(2*(retained k (1/2+b)).card)) * Real.exp (b*(k:ℝ)^4) ≤ ‖heatAtom k ρ‖ := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let a := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop a (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [linear_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 1, hh.eventually_ge_atTop 10] with k hn hk h1 h2
  refine ⟨ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz,?_⟩
  have hn' : (256:ℝ) * (retained k (1/2+b)).card ≤ (k:ℝ)^2 := by
    have h : 256 * (retained k (1/2+b)).card ≤ k^2 :=
      (Nat.mul_le_mul_left 256 (retained_le k _)).trans hn
    exact_mod_cast h
  have h8 : (8:ℝ) ≤ Real.exp 7 := by linarith only [Real.add_one_le_exp 7]
  have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h8
    (pow_le_pow_left₀ (by norm_num) h3 (8*(2*(retained k (1/2+b)).card))) (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, heatAtom_norm, Real.exp_le_exp]
  push_cast
  dsimp only [a] at h2
  linarith only [hn',h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg (k:ℝ)),
    Nat.cast_nonneg (α := ℝ) (retained k (1/2+b)).card]

private theorem absorb_block_loss {n M m : ℕ} (hM : 0 < M) (hm : M ≤ m)
    {s R : ℝ} (hs : 0 < s) (hR : 8 * 3^(8*n) * s ≤ R) :
    blockLoss n M * (2 * s^m) ≤ R^m / 4 := by
  have h8 : (8:ℝ) ≤ 8^m := le_self_pow₀ (by norm_num) (hM.trans_le hm).ne'
  have h3 := (blockLoss_le_pow n M).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)) hm)
  have h := pow_le_pow_left₀ (by positivity) hR m
  rw [mul_pow, mul_pow] at h
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul h8 h3 (blockLoss_nonneg n M) (by positivity)) (pow_pos hs m).le
  linarith only [h,h']

/-- A prime-only test. Every order on a successful progression must
satisfy a two-sided bound about the half correction. -/
def GaussianBlock (b : ℝ) (k M d L : ℕ) : Prop :=
  ∀ j < L, |primeReading k (d*(M+j)) - 1/2| ≤ heatScale b k (d*(M+j)) / 2

/-- A zero past the candidate strip rules out every choice of start
and stride, simultaneously, once k is sufficiently large. -/
theorem no_gaussian_block_of_zero {T b p : ℝ} {ρ : ℂ} (hb : 0 ≤ b)
    (hp : 3*(1/2-b)/(3/2-b) ≤ p) (A : ℝ) (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ M d : ℕ, 0 < M → 0 < d →
      ¬ GaussianBlock b k M d (sparseWidth p A k) := by
  obtain ⟨a,hba,ha⟩ := exists_between hρ
  have hr : ρ.re < 1 := (mem_cutoff.mp hz).1.2.2
  have hq : 3 * (1-(1/2+a))/(2-(1/2+a)) < p := by
    refine lt_of_lt_of_le ?_ hp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith only [hba]
  filter_upwards [eventually_large_atom hz ha, linear_count,
    retained_fit (by linarith) (by linarith) hq A,
    centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/4)] with k h₁ hn hfit he M d hM hd h
  obtain ⟨j,hj,hpeak⟩ := gaussian_block_peak d M h₁.1 (show 1/2+a ≤ ρ.re by linarith)
  let m := d*(M+j)
  have hm : M ≤ m := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hd)
  have hm' := hM.trans_le hm
  have hB : |primeReading k m - 1/2 - blockRemainder k m -
      2 * omittedTrace k (1/2+a) m| ≤ 2 * heatScale a k m := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |blockRemainder k m| ≤ 1/4 from he m hm')
    obtain ⟨h₃,h₄⟩ := abs_le.mp (show |primeReading k m - 1/2| ≤ heatScale b k m / 2 from
      h j (hj.trans_le hfit))
    obtain ⟨h₅,h₆⟩ := abs_le.mp (omitted_trace_bound hn a hm')
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,heatScale_mono hba.le k m,
      heatScale_one_le hb k m]
  have hu := absorb_block_loss hM hm (Real.exp_pos _) h₁.2
  rw [← heatScale_pow] at hu
  exact hpeak.not_ge ((mul_le_mul_of_nonneg_left hB (blockLoss_nonneg _ _)).trans hu)

/-- On the closed strip side, the comparison holds simultaneously
for all positive starting orders, strides and lengths. -/
theorem all_gaussian_blocks {b : ℝ} (hd : maximalDisplacement ≤ b) :
    ∀ᶠ k : ℕ in atTop, ∀ M d L : ℕ, 0 < M → 0 < d → GaussianBlock b k M d L := by
  filter_upwards [trace_scale_upper,
    centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/4)] with k ht he M d L hM hD j _
  let m := d*(M+j)
  have hm : 0 < m := Nat.mul_pos hD (by omega)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ht m hm)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he m hm)
  change |primeReading k m - 1/2| ≤ heatScale b k m / 2
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄, heatScale_mono hd k m,
    heatScale_one_le (maximalDisplacement_nonneg.trans hd) k m]

/-- The successful start and stride can depend arbitrarily on the scale.
No uniformity assumption on unsuccessful scales is needed. -/
theorem cofinal_gaussian_blocks_iff_strip {b p : ℝ} (hb : 0 ≤ b)
    (hp : 3*(1/2-b)/(3/2-b) ≤ p) (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∃ M d : ℕ, 0 < M ∧ 0 < d ∧
      GaussianBlock b k M d (sparseWidth p A k)) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    have hright {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) : ρ.re - 1/2 ≤ b := by
      by_contra! hd
      obtain ⟨k,⟨M,d,hM,hD,hg⟩,hbad⟩ :=
        (h.and_eventually (no_gaussian_block_of_zero hb hp A hz hd)).exists
      exact hbad M d hM hD hg
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · exact hb
    · have hr := hright (reflect_mem hρ)
      rw [Zeta23.reflect_re] at hr
      exact abs_le.mpr ⟨by linarith only [hr],hright hρ⟩
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks h] with k hk
    exact ⟨1,1,by decide,by decide,hk 1 1 _ (by decide) (by decide)⟩

theorem cofinal_gaussian_blocks_iff_RH (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∃ M d : ℕ, 0 < M ∧ 0 < d ∧
      GaussianBlock 0 k M d (sparseWidth 1 A k)) ↔ RiemannHypothesis := by
  rw [cofinal_gaussian_blocks_iff_strip (b := 0) (p := 1) le_rfl (by norm_num) A, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

/-- Any width eventually dominating each fixed lower power suffices.
The start and stride can be chosen in advance, with no growth restriction. -/
theorem prescribed_gaussian_blocks_iff_RH (L M d : ℕ → ℕ)
    (hL : ∀ q : ℝ, q < 1 → ∀ᶠ k : ℕ in atTop, sparseWidth q 0 k ≤ L k)
    (hM : ∀ᶠ k in atTop, 0 < M k) (hd : ∀ᶠ k in atTop, 0 < d k) :
    (∃ᶠ k : ℕ in atTop, GaussianBlock 0 k (M k) (d k) (L k)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro T z hz
    have hright (ρ : ℂ) (hw : ρ ∈ cutoff T) : ρ.re ≤ 1/2 := by
      by_contra! hr
      obtain ⟨b,hb,hb'⟩ := exists_between (show 0 < ρ.re - 1/2 by linarith)
      let q := 3*(1/2-b)/(3/2-b)
      have hq : q < 1 := by
        have hu : ρ.re < 1 := (mem_cutoff.mp hw).1.2.2
        exact (div_lt_one (by linarith : 0 < 3/2-b)).mpr (by linarith)
      obtain ⟨k,hk,hm,hd',hl,hbad⟩ := (h.and_eventually
        (hM.and (hd.and ((hL q hq).and
          (no_gaussian_block_of_zero hb.le le_rfl 0 hw hb'))))).exists
      apply hbad (M k) (d k) hm hd'
      intro j hj
      exact (hk j (hj.trans_le hl)).trans
        (div_le_div_of_nonneg_right (heatScale_mono hb.le _ _) (by norm_num))
    have hr := hright _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hr
    linarith only [hr, hright _ hz]
  · intro h
    have hz := maximalDisplacement_eq_zero_iff_RH.mpr h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks hz.le, hM, hd] with k hk hm hn
    exact hk _ _ _ hm hn

#print axioms prescribed_gaussian_blocks_iff_RH
#print axioms retained_fit
#print axioms omitted_trace_bound
#print axioms gaussian_block_peak
#print axioms no_gaussian_block_of_zero
#print axioms cofinal_gaussian_blocks_iff_strip
#print axioms cofinal_gaussian_blocks_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
