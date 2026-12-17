/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

import RiemannResearch.Analysis.RunFifthRise
import RiemannResearch.Analysis.RunWave
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunPhaseSigns
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.ActualZeroDensityWindow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# One progression and a fixed tolerance for positive first differences

Keep k fixed across slopes. Rationalizing a resonant stride recovers a
rational coefficient of √2. Three resonances at the same zero would make
those coefficients collinear, contrary to strict discrete convexity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private def baseN (k j : ℕ) : ℝ := (testValuation j k : ℝ) + 2

private theorem baseN_step (k : ℕ) {j : ℕ} (hj : 4 ≤ j) :
    baseN k (j+1) = 2 * baseN k j - 1 := by
  have H (i : ℕ) : testValuation i k + 1 = runIndex (i-4) (k+1) := by
    have h := runIndex_lower (i-4) (k+1)
    unfold testValuation
    omega
  have h : testValuation (j+1) k + 1 = 2 * (testValuation j k + 1) := by
    rw [H,H,runIndex,runIndex,show j+1-4 = j-4+1 by omega,pow_succ]
    ring
  have he : (testValuation (j+1) k : ℝ) + 1 = 2 * ((testValuation j k : ℝ) + 1) :=
    by exact_mod_cast h
  unfold baseN
  linarith

private def coeff (k : ℕ) (A B : ℝ) (j : ℕ) : ℝ :=
  (A*j+B) / (baseN k j - Real.sqrt 2)

private theorem coeff_step (k : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {j : ℕ} (hj : 10 ≤ j) :
    9 * coeff k A B (j+1) < 5 * coeff k A B j ∧
      coeff k A B j < 3 * coeff k A B (j+1) := by
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have ht : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hN : 3 ≤ baseN k j := by
    unfold baseN
    have h := (testValuation_spec (by omega : 4 ≤ j) k).1
    exact_mod_cast (by omega : 3 ≤ testValuation j k + 2)
  let D := baseN k j - Real.sqrt 2
  let E := baseN k (j+1) - Real.sqrt 2
  have hD : 0 < D := by unfold D; linarith
  have hDE : 2*D < E := by unfold D E; rw [baseN_step k (by omega)]; linarith
  have hED : E < 3*D := by unfold D E; rw [baseN_step k (by omega)]; linarith
  have hE : 0 < E := by linarith
  have hj' : (10:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < A*j+B := by
    have : 0 < j := by omega
    positivity
  have h₁ : 9 * (A*((j:ℝ)+1)+B) < 10 * (A*j+B) := by
    nlinarith only [hA,hB,mul_le_mul_of_nonneg_left hj' hA.le]
  unfold coeff
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ hE hD]
    linarith only [mul_lt_mul_of_pos_right h₁ hD, mul_lt_mul_of_pos_left hDE hp]
  · rw [← mul_div_assoc,div_lt_div_iff₀ hD hE]
    linarith only [mul_lt_mul_of_pos_left hED hp,mul_pos hA hD]

private theorem strict_chord (f : ℕ → ℝ)
    (h : ∀ j : ℕ, 10 ≤ j → f (j+1) - f j < f (j+2) - f (j+1))
    {a b c : ℕ} (ha : 10 ≤ a) (hab : a < b) (hbc : b < c) :
    ((c:ℝ)-a)*f b < ((c:ℝ)-b)*f a + ((b:ℝ)-a)*f c := by
  let g := fun j => f (j+1) - f j
  have step (i l : ℕ) (hi : 10 ≤ i) (hil : i ≤ l) : g i ≤ g l := by
    induction l, hil using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih => exact ih.trans (h l (by omega)).le
  have left (i : ℕ) (hi : a ≤ i) (hi' : i ≤ b) :
      f i - f a ≤ ((i:ℝ)-a) * g (b-1) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he := step i (b-1) (by omega) (by omega)
      rw [Nat.cast_succ]
      unfold g at *
      linarith only [ih (by omega),he]
  have right (i : ℕ) (hi : b ≤ i) : ((i:ℝ)-b)*g b ≤ f i - f b := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he := step b i (by omega) hi
      rw [Nat.cast_succ]
      unfold g at *
      linarith only [ih,he]
  have hlt : g (b-1) < g b := by
    have hh := h (b-1) (by omega)
    rw [show b-1+2 = b+1 by omega,show b-1+1 = b by omega] at hh
    unfold g
    rw [show b-1+1 = b by omega]
    exact hh
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have hq : 0 < (c:ℝ)-b := sub_pos.mpr (by exact_mod_cast hbc)
  have hl := (left b hab.le le_rfl).trans_lt (mul_lt_mul_of_pos_left hlt hp)
  linarith only [mul_lt_mul_of_pos_left hl hq, mul_le_mul_of_nonneg_left (right c hbc.le) hp.le]

private theorem resonance_coeff {k j : ℕ} {z : ℂ} (hj : 4 ≤ j)
    (hr : phaseStep (testValuation j k) (freq j z + freq j z) = 1) :
    ∃ q : ℚ, (q : ℝ) * (baseN k j - Real.sqrt 2) =
      z.im / Real.pi * j + (z.im / Real.pi * z.re / 2) := by
  let v := testValuation j k
  have hstep : ∃ m : ℤ, stride v * freq j z = (m:ℝ) * Real.pi := by
    rw [phaseStep,Complex.exp_eq_one_iff] at hr
    obtain ⟨m,hm⟩ := hr
    refine ⟨m,?_⟩
    have him := congrArg Complex.im hm
    simp [Complex.mul_im,Complex.mul_re] at him
    unfold v
    linarith only [him]
  obtain ⟨m,hm⟩ := hstep
  let N : ℚ := (v:ℚ)+2
  have hN : 2 ≤ (N:ℝ) := by unfold N; push_cast; simp
  have hn : (N:ℝ) ≠ 0 := by linarith
  have hd : 0 < (N:ℝ)^2-2 := by nlinarith
  have ht : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hx : 2^(v+1) * ((N:ℝ)+Real.sqrt 2) * freq j z = (m:ℝ) * Real.pi * N := by
    rw [stride,show (v:ℝ)+2 = (N:ℝ) by unfold N; push_cast; rfl] at hm
    field_simp at hm
    linarith only [hm]
  refine ⟨(j:ℚ)*m*N / (2^(v+1)*(N^2-2)),?_⟩
  rw [show baseN k j = (N:ℝ) by unfold baseN N v; push_cast; rfl]
  push_cast
  have he : z.im / Real.pi * j + z.im / Real.pi * z.re / 2 =
      (j:ℝ) * freq j z / Real.pi := by
    unfold freq
    field_simp
  rw [he, div_mul_eq_mul_div,div_eq_div_iff (by positivity) Real.pi_ne_zero]
  linear_combination -(j:ℝ)*((N:ℝ)-Real.sqrt 2) * hx -
    (j:ℝ)*2^(v+1)*freq j z * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

/-- For any fixed progression number, even arbitrary integer resonances
of the doubled frequency can occur at most twice for the same zero. -/
theorem no_three_doubled (k : ℕ) {a b c : ℕ} (ha : 10 ≤ a) (hab : a < b)
    (hbc : b < c) {z : ℂ} (hz : 0 < z.im) (hβ : 0 ≤ z.re)
    (hx : phaseStep (testValuation a k) (freq a z + freq a z) = 1)
    (hy : phaseStep (testValuation b k) (freq b z + freq b z) = 1)
    (hw : phaseStep (testValuation c k) (freq c z + freq c z) = 1) : False := by
  let A := z.im / Real.pi
  let B := A * z.re / 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have h (i : ℕ) (hi : 10 ≤ i) :
      coeff k A B (i+1) - coeff k A B i <
        coeff k A B (i+2) - coeff k A B (i+1) := by
    have h₁ := (coeff_step k hA hB hi).1
    have h₂ := (coeff_step k hA hB (show 10 ≤ i+1 by omega)).2
    have hp : 0 < coeff k A B (i+1) := by
      have hs : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      apply div_pos (by positivity)
      unfold baseN
      linarith [Nat.cast_nonneg (α := ℝ) (testValuation (i+1) k)]
    linarith
  obtain ⟨x,hx'⟩ := resonance_coeff (by omega : 4 ≤ a) hx
  obtain ⟨y,hy'⟩ := resonance_coeff (by omega : 4 ≤ b) hy
  obtain ⟨w,hw'⟩ := resonance_coeff (by omega : 4 ≤ c) hw
  have idq (i : ℕ) (q : ℚ) (hq : (q:ℝ) * (baseN k i - Real.sqrt 2) = A*i+B) :
      coeff k A B i = q := by
    have hs : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hn : 0 < baseN k i - Real.sqrt 2 := by
      unfold baseN
      linarith [Nat.cast_nonneg (α := ℝ) (testValuation i k)]
    exact (div_eq_iff hn.ne').mpr hq.symm
  have hl := strict_chord _ h ha hab hbc
  rw [idq a x hx',idq b y hy',idq c w hw'] at hl
  let L : ℚ := ((c:ℚ)-b)*x + ((b:ℚ)-a)*w - ((c:ℚ)-a)*y
  let n := fun i : ℕ => (testValuation i k : ℚ) + 2
  let R : ℚ := ((c:ℚ)-b)*x*n a + ((b:ℚ)-a)*w*n c - ((c:ℚ)-a)*y*n b
  have hp : 0 < (L:ℝ) := by unfold L; push_cast; linarith only [hl]
  apply irrational_sqrt_two
  refine ⟨R/L,?_⟩
  rw [Rat.cast_div,div_eq_iff hp.ne']
  unfold R L n
  push_cast
  unfold baseN at hx' hy' hw'
  linear_combination ((c:ℝ)-b)*hx' + ((b:ℝ)-a)*hw' - ((c:ℝ)-a)*hy'

private theorem cosBound {v : ℕ} {x : ℝ} (h : phaseStep v x ≠ 1) :
    ∃ C : ℝ, ∀ a L : ℕ,
      |∑ i ∈ Finset.range L, Real.cos (runCenter (runIndex v (a+i))*x)| ≤ C := by
  let z := fun _ : Unit => phaseStep v x
  let c := fun _ : Unit => phaseStep v (x/2)
  have hz (i : Unit) : ‖z i‖ = 1 := by
    dsimp only [z,phaseStep]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have he (r : ℕ) : (phaseSum z c r).re = Real.cos (runCenter (runIndex v r) * x) := by
    simp only [phaseSum, z, c, Fintype.sum_unique, phaseStep_half_shift]
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  refine ⟨phaseCost z c, fun a L => ?_⟩
  simp_rw [← he]
  rw [← Complex.re_sum]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [z, if_neg h, Finset.sum_const_zero, mul_zero, sub_zero]
    using phaseProjection z c hz a L

private theorem cosCost (x g : ℝ) (hg : 0 ≤ g)
    (hp : Real.cos x < -(1 / 20 : ℝ) → 1 / 2 ≤ g) :
    7/8 ≤ 2 * Real.cos x - Real.cos (x+x) + 8*g := by
  rw [← two_mul,Real.cos_two_mul]
  have hl := Real.neg_one_le_cos x
  have hu := Real.cos_le_one x
  by_cases h : Real.cos x < -(1/20:ℝ)
  · nlinarith [hp h,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_gt h))]

private theorem forcedAlias {j v : ℕ} {z : ℂ} (hz : FirstLeader j z)
    (hsingle : leaders j (rate j z) = {z}) {b : ℝ} (hb : 0 ≤ b)
    (hrate : b < rate j z) (hv' : fifthBlocks j b v) :
    phaseStep v (freq j z + freq j z) = 1 := by
  by_contra hn
  have hn' : phaseStep v (freq j z) ≠ 1 := by
    intro he
    exact hn (by rw [phaseStep_add,he,one_mul])
  obtain ⟨C,hC⟩ := cosBound hn'
  obtain ⟨D,hD⟩ := cosBound hn
  obtain ⟨hv,hs,ht⟩ := hv'
  have hf : ∀ r, 0 ≤ fifthCost v b r := by
    intro r
    unfold fifthCost
    split <;> norm_num
  have hpay : ∀ᶠ r : ℕ in atTop,
      leadingWave j (rate j z) (runCenter (runIndex v r)) < -(1/20:ℝ) →
        1/2 ≤ fifthCost v b r := by
    have hl := rise_leaders hv hs (hb.trans hrate.le) hz.2.1
    have ht' := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hrate)
    have he' := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
    filter_upwards [hl.eventually_const_lt (by norm_num : -(1/100:ℝ) < 0),
      he'.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)] with r h₁ h₂ h₃
    let t := runCenter (runIndex v r)
    have hsmall : Real.exp (-(t * rate j z)) * Real.exp (t * b) < 1/100 := by
      rw [← Real.exp_add,show -(t*rate j z)+t*b = -(t*(rate j z-b)) by ring]
      exact h₂
    change -(1/100:ℝ) < Real.exp (-(t * rate j z)) * riseAt v r +
      leadingWave j (rate j z) t at h₁
    change leadingWave j (rate j z) t < -(1/20:ℝ) at h₃
    have hjump : Real.exp (t * b) < riseAt v r := by
      apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*rate j z))).le
      linarith only [h₁,hsmall,h₃]
    change Real.exp (runCenter (runIndex v r) * b) < riseAt v r at hjump
    rw [fifthCost,if_pos hjump]
  obtain ⟨A,hA⟩ := eventually_atTop.mp hpay
  obtain ⟨K,hK⟩ := exists_nat_gt (20 * (2*C+D))
  obtain ⟨a,N,ha,hN,hlt⟩ := ht A K
  have hS : (∑ _i ∈ Finset.range N, (7/8:ℝ)) ≤
      ∑ i ∈ Finset.range N,
        (2 * Real.cos (runCenter (runIndex v (a+i))*freq j z) -
         Real.cos (runCenter (runIndex v (a+i))*(freq j z+freq j z)) +
         8*fifthCost v b (a+i)) := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_add]
    apply cosCost _ _ (hf _)
    intro hc
    apply hA (a+i) (by omega)
    rw [leadingWave,hsingle,Finset.sum_singleton,wave]
    have hm : (1:ℝ) ≤ zeroMult z := by exact_mod_cast multiplicity_pos hz.1
    nlinarith
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hS
  have hN' := hK.trans_le (Nat.cast_le.mpr hN)
  linarith only [hN',hS,hlt,(abs_le.mp (hC a N)).2,(abs_le.mp (hD a N)).1,
    Nat.cast_nonneg (α := ℝ) N]

def singleFifth (k : ℕ) (d : ℕ → ℝ) (j : ℕ) : Prop :=
  fifthBlocks j (d j) (testValuation j k)

def singleMiss (k j : ℕ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < slopeRate j ∧ fifthBlocks j b (testValuation j k)

theorem singleMiss_alias {k j i : ℕ} (h : singleMiss k j) (hi : j < i)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader i z) :
    phaseStep (testValuation j k) (freq j z + freq j z) = 1 := by
  obtain ⟨b,hb,hp,hw⟩ := h
  have hj : 4 ≤ j := by have := hw.2.1; omega
  obtain ⟨u,hu⟩ := slopeRate_attained (hb.trans_lt hp)
  obtain ⟨hu,heu⟩ := Finset.mem_filter.mp hu
  have hrate := hp.trans_le (heu.symm.le.trans (hz.2.1 u hu))
  have hsingle : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => first_unique (by omega) hi hz hz' h.1 h.2, by
      rintro rfl
      exact ⟨hz.1,rfl⟩⟩
  exact forcedAlias hz hsingle hb hrate hw

open scoped Classical in
def singleMissBand (k M : ℕ) := (Finset.Icc M (M^2)).filter (singleMiss k)

theorem singleMissBand_count (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((singleMissBand k M).card : ℝ) ≤
      3 * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (16 : ℕ)] with M hA' hM
  have bounds (j) (hj : j ∈ singleMissBand k M) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  refine leader_charge_bound (singleMissBand k M) id
    (fun j z => 0 < z.im ∧ 0 ≤ z.re ∧
      phaseStep (testValuation j k) (freq j z + freq j z) = 1) ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := bounds j hj
    obtain ⟨z,hz,hr⟩ := hA j (hA'.trans hl)
    have h4 : 4 ≤ j := by omega
    have ht := mode_height_of_pos_rate h4 hu hz.1 (hb.trans_lt hr)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at ht
    refine ⟨z,hz,ht,by linarith only [hr,rate_lt h4 hz.1],?_⟩
    intro d _ hjd hz'
    obtain ⟨⟨_,hβ,_⟩,hy,_⟩ := mem_cutoff.mp hz.1
    exact ⟨hy,hβ.le,singleMiss_alias (Finset.mem_filter.mp hj).2 hjd hz hz'⟩
  · intro i hi j _ l _ hij hjl w h₁ h₂ h₃
    exact no_three_doubled k (by have := (bounds i hi).1; omega : 10 ≤ i) hij hjl
      h₁.1 h₁.2.1 h₁.2.2 h₂.2.2 h₃.2.2

theorem singleMissBand_power_zero (k : ℕ) {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => ((singleMissBand k M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero hb _ (singleMissBand_count k hb hd) hu hq

private theorem single_bound (k : ℕ) {P : ℕ → Prop} {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    (hd : u < maximalDisplacement) (h : ∀ᶠ j in atTop, P j → singleMiss k j) :
    ∃ C : ℝ, ∀ J, slopeMass P (3*(1/2-u)/(3/2-u)/2) J ≤ C := by
  have hden : 0 < 3/2-u := by linarith
  have hp : 0 < 3*(1/2-u)/(3/2-u)/2 := by
    have := sub_pos.mpr hu
    positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
  obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) hden]
    linarith only [hb]
  obtain ⟨s,hs,hs'⟩ := exists_between hq
  refine slopeMass_bound_of_band (Q := singleMiss k) (s := s) hp (by linarith only [hs']) h ?_
  filter_upwards [(singleMissBand_power_zero k (h₀.trans hb.le) hd' hu' hs).eventually_le_const
    zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hm'
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

theorem singleFifth_iff_strip (k : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (singleFifth k d) (3*(1/2-u)/(3/2-u)/2) J) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro hm
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    have h : ∀ᶠ j in atTop, singleFifth k d j → singleMiss k j := by
      filter_upwards [hl,ht.eventually_lt_const hb,slopeRate_tendsto.eventually_const_lt hb']
        with j hj hu' hv
      exact fun h' => ⟨d j,(le_max_left _ _).trans hj,hu'.trans hv,h'⟩
    obtain ⟨C,hC⟩ := single_bound k h₀ hu hd h
    obtain ⟨J,hJ⟩ := hm C
    exact hJ.not_ge (hC J)
  · intro hd
    have hden : 0 < 3/2-u := by linarith
    have hp : 0 < 3*(1/2-u)/(3/2-u) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hden
    have hq : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    refine slopeMass_unbounded_of_eventually (by positivity) (by linarith) ?_
    filter_upwards [hl,eventually_ge_atTop (4:ℕ)] with j hj hj'
    have hg (k : ℕ) : fifthBlocks j (d j) (testValuation j k) := by
      let v := testValuation j k
      obtain ⟨hv,hs⟩ := testValuation_spec hj' k
      refine ⟨hv,hs,?_⟩
      have hm : ∀ z ∈ modes j, rate j z < d j := by
        intro z hz
        exact (rate_lt_clipped hj' hz).trans_le
          ((max_le_max le_rfl (by linarith only [hd])).trans hj)
      obtain ⟨R,hR⟩ := eventually_atTop.mp
        ((rise_small_of_rates hv hs ((le_max_left _ _).trans hj) hm).eventually_lt_const
          zero_lt_one)
      intro A K
      refine ⟨A+R,K+1,by omega,by omega,?_⟩
      have he : (∑ i ∈ Finset.range (K+1), fifthCost v (d j) (A+R+i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh := hR (A+R+i) (by omega)
        rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
        rw [fifthCost, if_neg (not_lt.mpr hh.le)]
      rw [he,mul_zero]
      positivity
    exact hg k

theorem singleFifth_iff_RH (k : ℕ) {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (singleFifth k d) (1/2) J) ↔ RiemannHypothesis := by
  have h := singleFifth_iff_strip k le_rfl (by norm_num) ht (by
    filter_upwards [hl] with j hj
    refine max_le hj ?_
    have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
    linarith)
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis :=
    ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h' maximalDisplacement_nonneg),
      fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩
  norm_num at h
  exact h.trans he

theorem unit_singleFifth_iff_RH (k : ℕ) :
    (∀ C : ℝ, ∃ J, C < slopeMass (singleFifth k (fun _ => 0)) (1/2) J) ↔ RiemannHypothesis :=
  singleFifth_iff_RH k tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)

#print axioms no_three_doubled
#print axioms singleMiss_alias
#print axioms singleMissBand_count
#print axioms singleFifth_iff_strip
#print axioms unit_singleFifth_iff_RH

end RiemannResearch.Analysis.PrimeRuns
