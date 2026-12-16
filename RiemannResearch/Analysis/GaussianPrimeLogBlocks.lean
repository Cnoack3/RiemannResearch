/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MertensClassicalContour
import RiemannResearch.Analysis.GaussianPrimeEnvelope
import RiemannResearch.Analysis.GaussianPrimeRectangle
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
import Lean.Elab.Tactic.Omega
/-!
# A dyadic logarithmic test for the Gaussian prime lower bound

Source: the user's dyadic prime window question. The new counting step
uses GaussianPrimeEnvelope.short_success_count and the internal Ingham
bound. No assertion that the requisite successes occur is assumed in
the obstruction theorem or in the equivalences.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate

open PrimePhasePassage PrimePhasePassage.SharedArray

/-- At least B distinct successful scales in [X,2X). The stride may
depend on k, but the same stride witnesses every tested order there. -/
def ManyAt (W : ℕ → ℕ) (ε : ℝ) (X : ℕ) (B : ℝ) : Prop :=
  ∃ S : Finset ℕ, B ≤ (S.card : ℝ) ∧ ∀ k ∈ S, X ≤ k ∧ k < 2*X ∧
    ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ W k → PrimeLower ε k (d*j)

/-- Whenever the strip fails, the number of successes at any smaller
tolerance is eventually less than X^p beyond the density exponent. -/
theorem log_block_obstruction {T b p : ℝ} {ρ : ℂ} (hb : 0 ≤ b) (hz : ρ ∈ cutoff T)
    (hρ : b < ρ.re - 1 / 2) (hp : 3 * (1 / 2 - b) / (3 / 2 - b) < p) (hp' : p ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, ε ≤ b → ∀ W : ℕ → ℕ, (∀ k, shortWidth k ≤ W k) →
      ¬ ManyAt W ε X ((X:ℝ)^p) := by
  have hr : ρ.re < 1 := (mem_cutoff.mp hz).1.2.2
  have hq : 3 * (1-(1/2+b))/(2-(1/2+b)) < p := by
    rw [show 1-(1/2+b) = 1/2-b by ring,show 2-(1/2+b) = 3/2-b by ring]
    exact hp
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (retained_fit_eight (by linarith) (by linarith) hq 0)
  filter_upwards [short_success_count hb hz hρ,eventually_ge_atTop K,
    eventually_gt_atTop (0:ℕ)] with X hS hX hpos ε hε W hw h
  obtain ⟨S,hcard,hs⟩ := h
  have hsub : S.card ≤ (retained (2*X) (1/2+b)).card := by
    apply hS
    intro k hk
    obtain ⟨hl,hu,d,hd,ht⟩ := hs k hk
    exact ⟨hl,hu,d,hd,fun j hj hJ => ((primeLower_iff _ _ _).mp
      (ht j hj (hJ.trans (hw k)))).trans (heatScale_mono hε _ _)⟩
  have hf := (Nat.mul_le_mul_left 8 hsub).trans (hK (2*X) (by omega))
  unfold sparseWidth at hf
  have hf' := (Nat.cast_le (α := ℝ)).mpr hf
  rw [Real.rpow_zero,mul_one] at hf'
  have hbound := hf'.trans (Nat.floor_le (by positivity))
  push_cast at hbound
  rw [show 2 * (2 * (X:ℝ)) = 4 * (X:ℝ) by ring,
    Real.mul_rpow (by norm_num) (by positivity)] at hbound
  have h4 : (4:ℝ)^p ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hp'
  have hxp : 0 < (X:ℝ)^p := by positivity
  linarith only [hbound,hcard,hxp,mul_le_mul_of_nonneg_right h4 hxp.le]

/-- On RH all large scales work, simultaneously for every width. -/
theorem manyAt_of_RH (h : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℕ → ℕ, ∀ ε : ℝ, 0 ≤ ε →
      ∀ B : ℝ, B ≤ X → ManyAt W ε X B := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (all_gaussian_blocks (maximalDisplacement_eq_zero_iff_RH.mpr h).le)
  filter_upwards [eventually_ge_atTop K] with X hX W ε hε B hB
  refine ⟨Finset.Ico X (2*X),?_,?_⟩
  · rw [Nat.card_Ico,show 2*X-X=X by omega]
    exact hB
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  refine ⟨hl,hu,1,by decide,?_⟩
  intro j hj _
  rw [primeLower_iff,one_mul]
  have hb := (abs_le.mp (hK k (hX.trans hl) j 1 1 hj (by decide) 0 (by decide))).2
  simp only [Nat.add_zero,one_mul,heatScale,zero_mul,Real.exp_zero] at hb
  linarith only [hb,heatScale_one_le hε k j]

/-- For every fixed p < 1, successes at X^p distinct scales along
arbitrarily late windows suffice. The windows can depend on p. -/
theorem log_blocks_iff_RH (X : ℕ → ℕ) (hx : Tendsto X atTop atTop) (W : ℕ → ℕ)
    (hw : ∀ k, shortWidth k ≤ W k) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, 0 ≤ ε n) :
    (∀ p : ℝ, p < 1 → ∃ᶠ n : ℕ in atTop, ManyAt W (ε n) (X n) ((X n:ℝ)^p)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    have hright {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) : ρ.re - 1/2 ≤ 0 := by
      by_contra! hρ
      obtain ⟨b,hb,hr⟩ := exists_between hρ
      have hu := (mem_cutoff.mp hz).1.2.2
      have hq : 3*(1/2-b)/(3/2-b) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      obtain ⟨p,hp,hp'⟩ := exists_between hq
      obtain ⟨n,hgood,hbad,ht⟩ := ((h p hp').and_eventually
        ((hx.eventually (log_block_obstruction hb.le hz hr hp hp'.le)).and
        (hε.eventually_lt_const hb))).exists
      exact hbad _ ht.le W hw hgood
    rw [← maximalDisplacement_eq_zero_iff_RH]
    apply le_antisymm _ maximalDisplacement_nonneg
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · exact le_rfl
    · have hr := hright (reflect_mem hρ)
      rw [Zeta23.reflect_re] at hr
      exact abs_le.mpr ⟨by linarith only [hr],hright hρ⟩
  · intro h p hp
    apply Filter.Eventually.frequently
    filter_upwards [hx.eventually (manyAt_of_RH h), hx.eventually_ge_atTop 1, hn]
      with n hX hX' hε'
    apply hX W _ hε'
    have h₁ : (1:ℝ) ≤ X n := by exact_mod_cast hX'
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hp.le

def originalWidth (k : ℕ) : ℕ := ⌈8 * Real.log (2*(k:ℝ))⌉₊

theorem originalWidth_ge (k : ℕ) : shortWidth k ≤ originalWidth k := by
  by_cases h : k = 0
  · simp [shortWidth,originalWidth,h]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2*(k:ℝ) by linarith)
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity : 0 ≤ 6 * Real.log (2*(k:ℝ)))).trans
    ((show 6 * Real.log (2*(k:ℝ)) ≤ 8 * Real.log (2*(k:ℝ)) by linarith).trans
      (Nat.le_ceil _))

/-- The explicit target uses X = 2^n and permits the factor exp(x / log X)
on the right of the prime deficit. -/
def DyadicTarget (W : ℕ → ℕ) : Prop :=
  ∃ᶠ n : ℕ in atTop, let X : ℕ := 2^n; ManyAt W (1 / Real.log (X:ℝ)) X ((X:ℝ) / (Real.log (X:ℝ))^5)

private theorem power_vs_log_five {p : ℝ} (hp : p < 1) :
    ∀ᶠ t : ℝ in atTop, t^p ≤ t / (Real.log t)^5 := by
  have h := (isLittleO_log_rpow_rpow_atTop 5 (sub_pos.mpr hp)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with t ht ht'
  have h₀ : 0 < t := by linarith
  have hl := Real.log_pos ht'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos h₀ _),one_mul,
    Real.rpow_sub h₀,Real.rpow_one,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at ht
  rwa [mul_comm]

theorem dyadic_target_iff_RH (W : ℕ → ℕ) (hw : ∀ k, shortWidth k ≤ W k) :
    DyadicTarget W ↔ RiemannHypothesis := by
  let X := fun n : ℕ => (2:ℕ)^n
  have hx : Tendsto X atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hr : Tendsto (fun n => (X n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  have hl : Tendsto (fun n => Real.log (X n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hr
  have he : Tendsto (fun n => 1 / Real.log (X n:ℝ)) atTop (𝓝 0) := by
    exact hl.inv_tendsto_atTop.congr' (Eventually.of_forall fun n => (one_div _).symm)
  have hn : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 / Real.log (X n:ℝ) := by
    filter_upwards [hl.eventually_ge_atTop 0] with n h
    exact div_nonneg zero_le_one h
  constructor
  · intro h
    apply (log_blocks_iff_RH X hx W hw _ he hn).mp
    intro p hp
    refine (h.and_eventually (hr.eventually (power_vs_log_five hp))).mono ?_
    rintro n ⟨⟨S,hcard,hs⟩,ht⟩
    exact ⟨S,ht.trans hcard,hs⟩
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [hx.eventually (manyAt_of_RH h),hl.eventually_ge_atTop 1,hn]
      with n hX ht hε
    exact hX W _ hε _ (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ ht))

theorem six_log_target_iff_RH : DyadicTarget shortWidth ↔ RiemannHypothesis :=
  dyadic_target_iff_RH _ (fun _ => le_rfl)

theorem eight_log_target_iff_RH : DyadicTarget originalWidth ↔ RiemannHypothesis :=
  dyadic_target_iff_RH _ originalWidth_ge

#print axioms log_block_obstruction
#print axioms log_blocks_iff_RH
#print axioms six_log_target_iff_RH
#print axioms eight_log_target_iff_RH

open RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.MobiusContour

/-- Same prime test and same scales as the target with an unconditional
weaker tolerance. It works for every width and every large X. -/
def rectangleTolerance (X : ℕ) : ℝ :=
  1/2 - contourWidth / Real.log (2*(X:ℝ)/Real.log X)

theorem manyAt_rectangle :
    ∀ᶠ X : ℕ in atTop, rectangleTolerance X < 1/2 ∧
      ∀ W : ℕ → ℕ, ManyAt W (rectangleTolerance X) X X := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp rectangle_prime_estimate
  have hratio : ∀ᶠ k : ℕ in atTop, 1 < (k:ℝ)/Real.log k := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with k hk
    have hk' : (1:ℝ) < k := by exact_mod_cast hk
    rw [one_lt_div (Real.log_pos hk')]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < k by linarith)]
  obtain ⟨L,hL⟩ := eventually_atTop.mp hratio
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_ge_atTop K,eventually_ge_atTop L]
    with X hx hX hX'
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp := Real.log_pos hx'
  have hr : 1 < 2*(X:ℝ)/Real.log X := (hL X hX').trans_le
    (div_le_div_of_nonneg_right (by linarith) hp.le)
  refine ⟨sub_lt_self _ (div_pos contourWidth_pos (Real.log_pos hr)),?_⟩
  intro W
  refine ⟨Finset.Ico X (2*X),?_,?_⟩
  · rw [Nat.card_Ico,show 2*X-X=X by omega]
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  have hlow : (X:ℝ) ≤ k := Nat.cast_le.mpr hl
  have hhigh : (k:ℝ) < 2*(X:ℝ) := by exact_mod_cast hu
  have hlk := hL k (hX'.trans hl)
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < X) hlow
  have ht : rectangleRate k ≤ rectangleTolerance X := by
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left contourWidth_pos.le (Real.log_pos hlk)
    apply Real.log_le_log (by linarith)
    exact (div_le_div_of_nonneg_right hhigh.le (hp.le.trans hlog)).trans
      (div_le_div_of_nonneg_left (by positivity) hp hlog)
  refine ⟨hl,hu,1,by decide,?_⟩
  intro j hj _
  rw [one_mul,primeLower_iff]
  exact ((primeLower_iff _ _ _).mp ((hK k (hX.trans hl)).2 j hj).2).trans
    (heatScale_mono ht k j)

/-- Conditional input for the stronger published region. Bellotti,
"Explicit bounds for the Riemann zeta function and a new zero-free region",
Theorem 1.3 (arXiv:2306.10680), supplies the nonvanishing hypothesis on
paper. Its proof is external to this module. -/
theorem manyAt_bellotti (h : BellottiKorobovVinogradovNonvanishing) :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℕ → ℕ, ManyAt W (bellottiAbscissa (4*(X:ℝ)) - 1/2) X X := by
  classical
  have hT : Tendsto (fun X : ℕ => 4*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hz : ∀ᶠ T : ℝ in atTop, rightInclusiveCount T (bellottiAbscissa T) = 0 :=
    bellotti_count_of_nonvanishing h
  obtain ⟨K,hK⟩ := eventually_atTop.mp linear_count
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/4))
  have hb : ∀ᶠ T : ℝ in atTop, (1:ℝ)/2 < bellottiAbscissa T :=
    tendsto_bellottiAbscissa.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hT.eventually hz, hT.eventually hb, eventually_ge_atTop K,
    eventually_ge_atTop L] with X hzero hhalf hk hl W
  let b := bellottiAbscissa (4*(X:ℝ)) - 1/2
  have hb' : 0 ≤ b := sub_nonneg.mpr hhalf.le
  have hc : (retained (2*X) (1/2+b)).card = 0 := by
    have he : 1/2+b = bellottiAbscissa (4*(X:ℝ)) := by unfold b; ring
    apply (Nat.cast_eq_zero (R := ℝ)).mp
    rw [retained_count,he,show 2*((2*X:ℕ):ℝ) = 4*(X:ℝ) by push_cast; ring]
    exact hzero
  refine ⟨Finset.Ico X (2*X),?_,?_⟩
  · rw [Nat.card_Ico,show 2*X-X=X by omega]
  intro k hmem
  obtain ⟨hr,hu⟩ := Finset.mem_Ico.mp hmem
  have hempty : retained k (1/2+b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hsub := ActualZeroCoshMass.cutoff_subset_of_le
      (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hu.le)
        (show (0:ℝ) ≤ 2 by norm_num)) i.1.2
    let v : Copies (2*((2*X:ℕ):ℝ)) := ⟨⟨i.1.1,hsub⟩,i.2⟩
    have hv : v ∈ retained (2*X) (1/2+b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    rw [Finset.card_eq_zero.mp hc] at hv
    exact Finset.notMem_empty _ hv
  refine ⟨hr,hu,1,by decide,?_⟩
  intro j hj _
  rw [one_mul, primeLower_iff]
  have hid := retained_block_identity k (1/2+b) j
  have hzero' : retainedTrace k (1/2+b) j = 0 := by rw [retainedTrace,hempty,Finset.sum_empty]
  have he : |blockRemainder k j| ≤ 1/4 := hL k (hl.trans hr) j hj
  have ho := omitted_trace_bound (hK k (hk.trans hr)) b hj
  change primeReading k j ≤ heatScale b k j
  linarith only [hid,hzero',(abs_le.mp he).2,(abs_le.mp ho).2,heatScale_one_le hb' k j]

#print axioms manyAt_rectangle
#print axioms manyAt_bellotti


open Lean in
run_cmd do
  for decl in [``eight_log_target_iff_RH, ``six_log_target_iff_RH, ``log_blocks_iff_RH,
               ``short_success_count, ``rectangle_prime_estimate, ``manyAt_rectangle,
               ``manyAt_bellotti] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.GaussianPrimePowerTest
