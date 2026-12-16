/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MertensClassicalContour
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# An unconditional prime estimate with optimized height

Source: the user's one-sided Gaussian prime estimate. We use the internal
classical zero-free rectangle and the heat atom's ordinate damping.
Starting at height k/log k instead of 2k buys a log log k improvement
in the denominator of the saving. The saving still tends to zero.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate

open RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.MobiusContour
open MontgomeryFormFactor
/-- Exact lower bound at a variable displacement rate. -/
def PrimeLower (b : ℝ) (k m : ℕ) : Prop :=
  let x := (m:ℝ) * (k:ℝ)^4
  let w := (m:ℝ) * (k:ℝ)^2
  Real.exp (x+w/4) - Real.exp (x/2+w/16) * Real.exp (b*x) ≤ finiteGaussianPrimes k m

theorem primeLower_iff (b : ℝ) (k m : ℕ) :
    PrimeLower b k m ↔ primeReading k m ≤ heatScale b k m := by
  let x := (m:ℝ) * (k:ℝ)^4
  let w := (m:ℝ) * (k:ℝ)^2
  change Real.exp (x+w/4) - Real.exp (x/2+w/16) * Real.exp (b*x) ≤ finiteGaussianPrimes k m ↔
    (Real.exp (x+w/4) - finiteGaussianPrimes k m)/Real.exp (x/2+w/16) ≤ Real.exp (b*x)
  rw [div_le_iff₀ (Real.exp_pos _),sub_le_comm,mul_comm (Real.exp (b*x))]


def rectangleRate (k : ℕ) : ℝ :=
  1/2 - contourWidth / Real.log ((k:ℝ)/Real.log k)

/-- Deficit from increasing the contour height, paid for by the Gaussian. -/
private theorem log_trade {K h t : ℝ} (hK : 0 < K) (hL : 0 < Real.log K)
    (hh : h = K/Real.log K) (hlog : Real.log K ≤ 2 * Real.log h)
    (ht : h ≤ t) :
    (contourWidth / Real.log h - contourWidth / Real.log t) * K^2 ≤ t^2 / 8 := by
  have hp : 0 < h := by rw [hh]; positivity
  have htp := hp.trans_le ht
  have hy := Real.log_le_log hp ht
  have hx : 0 < Real.log h := by linarith
  have ht' : 0 < Real.log t := hx.trans_le hy
  have hu := Real.log_le_sub_one_of_pos (div_pos htp hp)
  rw [Real.log_div htp.ne' hp.ne'] at hu
  have h₁ : Real.log t - Real.log h ≤ (t/h)^2 := by
    nlinarith only [hu,sq_nonneg (t/h-1/2)]
  have h₂ : contourWidth * (Real.log t - Real.log h) * K^2 ≤
      contourWidth * (Real.log K)^2 * t^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      contourWidth_pos.le) (sq_nonneg K)).trans ?_
    rw [hh]
    apply le_of_eq
    field_simp <;> ring
  have h₃ : contourWidth * (Real.log K)^2 ≤ (Real.log h * Real.log t)/8 := by
    have hsq := pow_le_pow_left₀ hL.le hlog 2
    linarith only [hsq, mul_le_mul_of_nonneg_left hy hx.le,
      mul_le_mul_of_nonneg_right contourWidth_small.le (sq_nonneg (Real.log K)),
      sq_nonneg (Real.log h)]
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg t))
  field_simp
  linarith only [h₄]

private theorem atom_rectangle {k : ℕ} (hk : 0 < k) (hL : 0 < Real.log k)
    (hlog : Real.log k ≤ 2 * Real.log ((k:ℝ)/Real.log k))
    {T₀ : ℝ} (hT : T₀ ≤ (k:ℝ)/Real.log k)
    (hfree : ∀ T : ℝ, T₀ ≤ T → ∀ z : ℂ, IsNontrivialZero z → 0 < z.im → z.im ≤ T →
      z.re < 1 - contourWidth / Real.log T)
    {ρ : ℂ} (hz : ρ ∈ cutoff (2*(k:ℝ))) (hlarge : 3 ≤ (k:ℝ)/Real.log k) :
    ‖heatAtom k ρ‖ ≤ Real.exp (-((k:ℝ)^2/16)) * Real.exp (rectangleRate k * (k:ℝ)^4) := by
  have hk' : (0:ℝ) < k := by positivity
  let h := (k:ℝ)/Real.log k
  obtain ⟨hρ,hi,_⟩ := mem_cutoff.mp hz
  have hγ := one_lt_im_of_positive_zero hρ hi
  have hu : ρ.re^2 ≤ 1 := by nlinarith [hρ.2.1,hρ.2.2]
  rw [heatAtom_norm,← Real.exp_add,Real.exp_le_exp,rectangleRate]
  by_cases ht : ρ.im ≤ h
  · have hβ := hfree h hT ρ hρ hi ht
    have hsq : 1 ≤ ρ.im^2 := by nlinarith
    dsimp only [h] at hβ
    linarith only [mul_le_mul_of_nonneg_left hβ.le (show 0 ≤ (k:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left (hu.trans hsq) (sq_nonneg (k:ℝ))]
  · have ht' := (lt_of_not_ge ht).le
    have hβ := hfree ρ.im (hT.trans ht') ρ hρ hi le_rfl
    have hc := log_trade hk' hL (show h = _ from rfl) hlog ht'
    have hsq : ρ.re^2 ≤ ρ.im^2/2 := by
      change 3 ≤ h at hlarge
      nlinarith
    dsimp only [h] at hc
    linarith only [mul_le_mul_of_nonneg_left hβ.le (show 0 ≤ (k:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hc (sq_nonneg (k:ℝ))]

/-- Rate and atom estimate before summing over the actual zeros. -/
private theorem rectangle_control :
    ∀ᶠ k : ℕ in atTop, (0 ≤ rectangleRate k ∧ rectangleRate k < 1/2) ∧
      ∀ ρ ∈ cutoff (2*(k:ℝ)), ‖heatAtom k ρ‖ ≤ Real.exp (-((k:ℝ)^2/16)) *
        Real.exp (rectangleRate k * (k:ℝ)^4) := by
  obtain ⟨T₀,h₀,hfree⟩ := zeta_ne_zero_on_vinogradov_box
  have hz (T : ℝ) (hT : T₀ ≤ T) (z : ℂ) (hz : IsNontrivialZero z) (hi : 0 < z.im)
      (ht : z.im ≤ T) : z.re < 1 - contourWidth / Real.log T := by
    by_contra! h
    refine hfree T hT z ?_ hz.1
    exact ⟨Complex.mem_reProdIm.mpr ⟨⟨h,by linarith [hz.2.2]⟩,
      ⟨by linarith,ht⟩⟩,hz.not_trivial.2⟩
  have hlog : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ), hlog.eventually hll,
    hlog.eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * Real.log T₀)]
    with k hk h₁ h₂ h₃
  change 2 ≤ Real.log k at h₂
  change 2 * Real.log T₀ ≤ Real.log k at h₃
  have hl : 0 < Real.log k := by linarith
  change ‖(Real.log (Real.log k)) ^ (1:ℝ)‖ ≤ 1/2 * ‖(Real.log k) ^ (1:ℝ)‖ at h₁
  rw [Real.rpow_one,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl] at h₁
  have hs : Real.log k ≤ 2*Real.log ((k:ℝ)/Real.log k) := by
    rw [Real.log_div (by positivity) hl.ne']
    linarith only [h₁,le_abs_self (Real.log (Real.log k))]
  have ht : T₀ ≤ (k:ℝ)/Real.log k :=
    (Real.log_le_log_iff (by linarith) (by positivity)).mp (by linarith)
  refine ⟨?_,fun _ h => atom_rectangle hk hl hs ht hz h (h₀.trans ht)⟩
  have hp : 0 < Real.log ((k:ℝ)/Real.log k) := by linarith
  unfold rectangleRate
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [contourWidth_small]
  · exact sub_lt_self _ (div_pos contourWidth_pos hp)

private theorem rectangle_trace :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |trace k m| ≤ 1 / 16 * heatScale (rectangleRate k) k m := by
  filter_upwards [rectangle_control,linear_count] with k hb hn m hm
  let d := Real.exp (-((k:ℝ)^2 / 16))
  have hd : d ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hd0 : 0 ≤ d := (Real.exp_pos _).le
  have hp : d^m ≤ d := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hd0 (pow_le_one₀ hd0 hd)
  have ha (c : Copies (2*(k:ℝ))) :
      |(heatAtom k c.1.1 ^ m).re| ≤ d * heatScale (rectangleRate k) k m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb.2 _ c.1.2) m).trans ?_
    rw [mul_pow, ← heatScale_pow]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  have hcount : (heatCount k : ℝ) * d ≤ 1/16 := by
    change 256 * heatCount k ≤ k^2 at hn
    have hn' : 256 * (heatCount k : ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hn
    unfold d
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hn', Real.add_one_le_exp ((k:ℝ)^2/16)]
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le


/-- Unconditional for all positive orders, with the exact half correction. -/
theorem rectangle_prime_estimate :
    ∀ᶠ k : ℕ in atTop, (0 ≤ rectangleRate k ∧ rectangleRate k < 1/2) ∧
      ∀ m : ℕ, 0 < m →
        |primeReading k m - 1/2| ≤ 1/4 * heatScale (rectangleRate k) k m ∧
        PrimeLower (rectangleRate k) k m := by
  filter_upwards [rectangle_control,rectangle_trace,
    centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/8)] with k hb ht he
  refine ⟨hb.1,?_⟩
  intro m hm
  have hu := heatScale_one_le hb.1.1 k m
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp (ht m hm)
  obtain ⟨he₁,he₂⟩ := abs_le.mp (he m hm)
  rw [abs_le,primeLower_iff]
  constructor
  · constructor <;> linarith only [hu,hl₁,hl₂,he₁,he₂]
  · linarith only [hu,hl₂,he₂]

#print axioms rectangle_prime_estimate

end RiemannResearch.Analysis.GaussianPrimePowerTest
