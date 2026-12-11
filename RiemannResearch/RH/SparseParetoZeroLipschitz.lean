import RiemannResearch.RH.SparseParetoZeroCountRates
import RiemannResearch.RH.SparseParetoOneSidedMass
import RiemannResearch.RH.SparseParetoCoreLimits
import RiemannResearch.RH.SparseParetoCoreEvaluation
import RiemannResearch.RH.ParetoPrimeFeatureFiniteOrderRate
import RiemannResearch.RH.MellinCriticalPoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-uniform Lipschitz quadrature of the actual sparse Mellin Gram

The first Taylor coefficient of each arithmetic core has a common summable
square majorant on the window. The zeta envelope and its derivative are
bounded there. The mean value inequality and finite prefix summation supply
the Lipschitz hypothesis and finish the actual occurrence Gram rate. The
constants here are existential.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates

open MellinFrequency ArithmeticCore
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Analysis.SquareSummableSynthesis (columnPair mask_norm_le)
open RiemannResearch.Analysis.ActualZeroOrdinate

private def envComplex (z : ℂ) : ℂ :=
  actualMellinZetaQuotient ((1/2 : ℂ) + z*Complex.I)

private theorem env_analytic (t : ℝ) : AnalyticAt ℂ envComplex (t : ℂ) := by
  let g : ℂ → ℂ := fun z => (1/2 : ℂ) + z*Complex.I
  have hg : AnalyticAt ℂ g (t : ℂ) :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hf : AnalyticAt ℂ actualMellinZetaQuotient (g (t:ℂ)) := actualMellinZetaQuotient_analyticAt t
  change AnalyticAt ℂ (actualMellinZetaQuotient ∘ g) (t:ℂ)
  exact hf.comp hg

private def envPrime (t : ℝ) := deriv envComplex (t : ℂ)

private theorem env_hasDeriv (t : ℝ) : HasDerivAt zetaEnvelope (envPrime t) t :=
  (env_analytic t).differentiableAt.hasDerivAt.comp_ofReal

private theorem envPrime_continuous : Continuous envPrime :=
  continuous_iff_continuousAt.2 fun t =>
    (env_analytic t).deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt

private theorem core_hasDeriv (k : ℕ) (t : ℝ) :
    HasDerivAt (arithmeticCore k) (coreTaylorCoeff k t 1) t := by
  have h := (differentiable_coreEntire k (t : ℂ)).hasDerivAt.comp_ofReal
  simpa only [coreEntire_real, coreTaylorCoeff, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, iteratedDeriv_one] using h

/-- The majorant also bounds the coordinate Lipschitz constants squared. -/
theorem feature_lipschitz_square_majorant :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧
      ∀ k x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        ‖feature k x - feature k y‖^2 ≤ M k * |x-y|^2 := by
  obtain ⟨V,hV,hv⟩ := ArithmeticCore.compactSquare 1
  obtain ⟨U,hU,hu⟩ := compact_firstTaylor 1
  obtain ⟨e,he⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    continuous_envelope.norm.continuousOn
  obtain ⟨p,hp⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    envPrime_continuous.norm.continuousOn
  let M := fun k => 2*(p^2 * V k + e^2 * U k)
  have hbox {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : t ∈ box 1 := by
    change -((1 : ℕ) : ℝ) ≤ t ∧ t ≤ ((1 : ℕ) : ℝ)
    exact ⟨(by norm_num : -((1 : ℕ) : ℝ) ≤ 0).trans h.1,by simpa using h.2⟩
  have hv0 k := (sq_nonneg _).trans (hv k 0 (hbox ⟨le_rfl,zero_le_one⟩))
  have hu0 k := (sq_nonneg _).trans (hu k 0 (hbox ⟨le_rfl,zero_le_one⟩))
  have hM k : 0 ≤ M k := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (sq_nonneg p) (hv0 k)) (mul_nonneg (sq_nonneg e) (hu0 k)))
  refine ⟨M,((hV.mul_left (p^2)).add (hU.mul_left (e^2))).mul_left 2,hM,?_⟩
  intro k x y hx hy
  let G := fun t => envPrime t * arithmeticCore k t + zetaEnvelope t * coreTaylorCoeff k t 1
  have hD (t : ℝ) : HasDerivAt (feature k) (G t) t := by
    have h := (env_hasDeriv t).mul (core_hasDeriv k t)
    rw [show feature k = fun s => zetaEnvelope s * arithmeticCore k s from
      funext (feature_factorization k)]
    exact h
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖G t‖ ≤ Real.sqrt (M k) := by
    have h1 : ‖envPrime t‖^2 ≤ p^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hp (show ‖envPrime t‖ ∈ _ from ⟨t,ht,rfl⟩)) 2
    have h2 : ‖zetaEnvelope t‖^2 ≤ e^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (he (show ‖zetaEnvelope t‖ ∈ _ from ⟨t,ht,rfl⟩)) 2
    have hu' := mul_le_mul h2 (hu k t (hbox ht)) (sq_nonneg _) (sq_nonneg e)
    have hv' := mul_le_mul h1 (hv k t (hbox ht)) (sq_nonneg _) (sq_nonneg p)
    let a := ‖envPrime t‖ * ‖arithmeticCore k t‖
    let b := ‖zetaEnvelope t‖ * ‖coreTaylorCoeff k t 1‖
    have hg' : ‖G t‖ ≤ a+b := by
      simpa only [G,a,b,norm_mul] using norm_add_le
        (envPrime t * arithmeticCore k t) (zetaEnvelope t * coreTaylorCoeff k t 1)
    have ha : a^2 ≤ p^2 * V k := by simpa only [a,mul_pow] using hv'
    have hb : b^2 ≤ e^2 * U k := by simpa only [b,mul_pow] using hu'
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hg' 2).trans (by
      dsimp only [M]; nlinarith [sq_nonneg (a-b)])
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (hD t).hasDerivWithinAt) hG
    (convex_Icc (0 : ℝ) 1) hy hx
  have hs := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  simpa only [mul_pow, Real.sq_sqrt (hM k), Real.norm_eq_abs] using hs

/-- An actual rank-independent Lipschitz constant in the repository's
angular-frequency normalization. No numerical value is asserted. -/
theorem exists_prefixModulus : ∃ L : ℝ, 0 ≤ L ∧ PrefixModulus L := by
  obtain ⟨M,hM,hn,h⟩ := feature_lipschitz_square_majorant
  let m := ∑' k, M k
  have hm : 0 ≤ m := tsum_nonneg hn
  let L := Real.sqrt (m/(2*Real.pi))
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  have he : (2*Real.pi)*L^2 = m := by
    dsimp only [L]
    rw [Real.sq_sqrt (div_nonneg hm (by positivity))]
    field_simp [Real.pi_ne_zero]
  refine ⟨L,hl,?_⟩
  intro r x hx y hy
  calc
    _ ≤ ∑ k ∈ Finset.range r, M k * |x-y|^2 :=
      Finset.sum_le_sum fun k _ => h k x y hx hy
    _ = (∑ k ∈ Finset.range r, M k)*|x-y|^2 := (Finset.sum_mul ..).symm
    _ ≤ m * |x-y|^2 := mul_le_mul_of_nonneg_right
      (hM.sum_le_tsum _ (fun k _ => hn k)) (sq_nonneg _)
    _ = _ := by rw [← he, mul_pow]; ring

/-- At the same rank the bound has no omitted-mode term. -/
theorem actual_empirical_same_rank_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (hT : 0 < T) (hn : 0 < Ncount 0 T)
      (r : ℕ), traceNorm (empirical T hT hn r - columnPair (standard r) (standard r)) ≤
        ENNReal.ofReal (C/Real.log T) := by
  obtain ⟨_,basis,_⟩ := exists_hilbertBasis ℂ (WindowSpace unitBand)
  obtain ⟨L,hL,hm⟩ := exists_prefixModulus
  obtain ⟨K,hK,H⟩ := actual_discrepancy_rate
  let a := L*K
  have ha : 0 ≤ a := mul_nonneg hL hK.le
  let C := 1+(2*‖allColumns‖+a)*a
  refine ⟨C,show 0 < C by dsimp [C]; positivity,?_⟩
  filter_upwards [H,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T H hlog
  obtain ⟨E,hE,he⟩ := H
  intro hT hn r
  let q := Classical.choice (quantile_exists hT hn)
  have hp : 0 < Real.log T := zero_lt_one.trans_le hlog
  have hc := sampled_cost q r hL (div_nonneg hK.le hp.le) hm
    (fun t ht => (displacement q hT hn hE t ht).trans he)
  have hd : L*(K/Real.log T) = a/Real.log T := by dsimp [a]; ring
  rw [hd] at hc
  have hu : ‖standard r‖ ≤ ‖allColumns‖ := mask_norm_le _ _
  have hd' : a/Real.log T ≤ a := div_le_self ha hlog
  refine (sameRank_cost basis q r hc).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (2*‖allColumns‖+a)*(a/Real.log T) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ha hp.le)
    _ = ((2*‖allColumns‖+a)*a)/Real.log T := by ring
    _ ≤ C/Real.log T := div_le_div_of_nonneg_right (by dsimp [C]; linarith) hp.le

/-- Uniform in rank. The logarithmic term comes from macroscopic zero
quadrature, and the geometric term is the cost in padded mode coordinates. -/
theorem actual_empirical_gram_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (hT : 0 < T) (hn : 0 < Ncount 0 T)
      (r : ℕ), traceNorm (empirical T hT hn r - columnPair allColumns allColumns) ≤
        ENNReal.ofReal (C/Real.log T + 2*‖allColumns‖*Real.sqrt (tailMass r)) := by
  obtain ⟨_,basis,_⟩ := exists_hilbertBasis ℂ (WindowSpace unitBand)
  obtain ⟨L,hL,hm⟩ := exists_prefixModulus
  obtain ⟨K,hK,h⟩ := empirical_rate_of_modulus basis hL hm
  let a := L*K
  have ha : 0 ≤ a := mul_nonneg hL hK.le
  let C := 1+(2*‖allColumns‖+a)*a
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hlog
  intro hT hn r
  have hp : 0 < Real.log T := zero_lt_one.trans_le hlog
  have ha' : L * (K/Real.log T) = a/Real.log T := by dsimp [a]; ring
  have hd : a/Real.log T ≤ a := div_le_self ha hlog
  have hstd : ‖standard r‖ ≤ ‖allColumns‖ := mask_norm_le _ _
  have hpre := h hT hn r
  dsimp only at hpre
  rw [ha'] at hpre
  refine hpre.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl))
  calc
    (2*‖standard r‖+a/Real.log T) * (a/Real.log T)
        ≤ (2*‖allColumns‖+a)*(a/Real.log T) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ha hp.le)
    _ = ((2*‖allColumns‖+a)*a)/Real.log T := by ring
    _ ≤ C/Real.log T := div_le_div_of_nonneg_right (by dsimp [C]; linarith) hp.le

/-- A sufficient rank schedule expressed without a rounding convention. -/
theorem actual_empirical_gram_balanced :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (hT : 0 < T) (hn : 0 < Ncount 0 T)
      (r : ℕ), 1 ≤ r → Real.log T^2 ≤ (2:ℝ)^r →
      traceNorm (empirical T hT hn r - columnPair allColumns allColumns) ≤
        ENNReal.ofReal (C/Real.log T) := by
  obtain ⟨C,hC,h⟩ := actual_empirical_gram_rate
  refine ⟨C+2*‖allColumns‖,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T h ht
  intro hT hn r hr hpow
  have hl := Real.log_pos ht
  have hδ : 0 ≤ tailMass r := tsum_nonneg fun k => mass_nonneg _ _
  have htail := one_sided_tail hr
  rw [one_div, inv_pow, ← one_div] at htail
  have htail' : tailMass r ≤ 1/(Real.log T)^2 :=
    htail.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hl) hpow)
  have hs : Real.sqrt (tailMass r) ≤ 1 / Real.log T := by
    refine (Real.sqrt_le_sqrt htail').trans_eq ?_
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_sq hl.le, Real.sqrt_one]
  refine (h hT hn r).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    C/Real.log T + 2*‖allColumns‖*Real.sqrt (tailMass r)
        ≤ C/Real.log T + 2*‖allColumns‖*(1 / Real.log T) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by ring

/-- A total definition for taking limits. The value before the first
positive occurrence has no effect on the limit at infinity. -/
def empiricalAt (T : ℝ) (r : ℕ) : CoeffSpace →L[ℂ] CoeffSpace :=
  if hT : 0 < T then if hn : 0 < Ncount 0 T then empirical T hT hn r else 0 else 0

/-- Padded mode Grams converge in trace norm for every diverging rank
schedule, without any monotonicity requirement. -/
theorem actual_empirical_traceNorm_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => traceNorm (empiricalAt T (rank T) - columnPair allColumns allColumns))
      atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := actual_empirical_gram_rate
  have hg : Tendsto (fun T => (1/2 : ℝ)^rank T) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hr
  have hδ : Tendsto (fun T => tailMass (rank T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    · exact Eventually.of_forall fun T => tsum_nonneg fun k => mass_nonneg _ _
    · filter_upwards [hr.eventually_ge_atTop 1] with T hT
      exact one_sided_tail hT
  have hc : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  have hs : Tendsto (fun T => Real.sqrt (tailMass (rank T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hδ
  have hsum : Tendsto (fun T => C/Real.log T+2*‖allColumns‖*Real.sqrt (tailMass (rank T)))
      atTop (𝓝 0) := by simpa only [mul_zero,add_zero] using hc.add (hs.const_mul (2*‖allColumns‖))
  have hup : Tendsto (fun T => ENNReal.ofReal
      (C/Real.log T+2*‖allColumns‖*Real.sqrt (tailMass (rank T)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [H,eventually_gt_atTop (0 : ℝ),eventually_count_pos] with T H ht hn
    simpa only [empiricalAt,dif_pos ht,dif_pos hn] using H ht hn (rank T)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
