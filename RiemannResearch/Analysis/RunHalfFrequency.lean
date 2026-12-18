/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSingleFifth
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

import RiemannResearch.Analysis.RunObservationDensity
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Half frequency of large outgoing jumps

A near half-turn pairs all but a sparse set of indices, uniformly over
translated blocks. Rational rotations at a fixed progression number can
be charged to zeros by clearing three denominators simultaneously.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private theorem near_flip {θ : ℝ} (hi : Irrational (θ / (2 * Real.pi)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℕ, ∀ x : ℝ, |Real.cos x + Real.cos (x + q*θ)| < ε := by
  have hd : DenseRange (fun z : ℤ => z • (θ : Real.Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hi
  let F := fun y : Real.Angle => |1 + y.cos| + |y.sin|
  have hc : Continuous F :=
    (continuous_const.add Real.Angle.continuous_cos).abs.add Real.Angle.continuous_sin.abs
  have hπ : F (Real.pi : Real.Angle) < ε := by
    change |1 + Real.cos Real.pi| + |Real.sin Real.pi| < ε
    simpa using he
  obtain ⟨_,hy,z,rfl⟩ := mem_closure_iff_nhds.mp (hd (Real.pi : Real.Angle))
    {y | F y < ε} (hc.continuousAt.eventually (gt_mem_nhds hπ))
  change F (z • (θ : Real.Angle)) < ε at hy
  rw [← Real.Angle.coe_zsmul,zsmul_eq_mul] at hy
  change |1 + Real.cos ((z:ℝ)*θ)| + |Real.sin ((z:ℝ)*θ)| < ε at hy
  have ha : |1 + Real.cos ((z.natAbs:ℝ)*θ)| + |Real.sin ((z.natAbs:ℝ)*θ)| < ε := by
    rw [show (z.natAbs:ℝ) = |(z:ℝ)| by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
    rcases le_total 0 (z:ℝ) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,neg_mul,Real.cos_neg,Real.sin_neg,abs_neg]
  refine ⟨z.natAbs,fun x => lt_of_le_of_lt ?_ ha⟩
  rw [Real.cos_add,show ∀ a b c : ℝ, a + (a*b-c) = a*(1+b)-c by intros; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

private theorem separated_cos {θ : ℝ} (hi : Irrational (θ / (2 * Real.pi)))
    {H : ℕ} (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → d ≤ H → ∀ x : ℝ,
      4*ε ≤ |Real.cos x| + |Real.cos (x + d*θ)| := by
  let f := fun d : ℕ => |Real.sin (d*θ)|
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.Icc 1 H) f
    ⟨H, Finset.mem_Icc.mpr ⟨hH,le_rfl⟩⟩
  have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
  have hp : 0 < f m := by
    apply abs_pos.mpr
    intro h
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp h
    apply hi.ne_rational n (2 * (m : ℤ))
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [hn]
  refine ⟨f m / 4,by positivity,fun d hd hd' x => ?_⟩
  rw [show 4*(f m / 4) = f m by ring]
  apply (hmin d (Finset.mem_Icc.mpr ⟨hd,hd'⟩)).trans
  unfold f
  conv_lhs => rw [show (d:ℝ)*θ = (x+d*θ)-x by ring, Real.sin_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private theorem half_lower {θ α : ℝ} (hi : Irrational (θ / (2 * Real.pi)))
    {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hpay : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, Real.cos (α+r*θ) < -ε → g r = 1)
    {p : ℝ} (hp : p < 1 / 2) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ a : ℕ, p*N < ∑ i ∈ Finset.range N, g (a+i) := by
  classical
  have hpos : 0 < 1-2*p := by linarith
  obtain ⟨H,hH⟩ := exists_nat_gt (1/(1-2*p))
  have hH' : 0 < H := by exact_mod_cast (lt_trans (by positivity) hH : (0:ℝ) < H)
  have hδ : 0 < 1-2*p-1/H := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hH
    linarith
  obtain ⟨ε,he,hs⟩ := separated_cos hi hH'
  obtain ⟨q,hq⟩ := near_flip hi he
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hpay ε he)
  obtain ⟨K,hK⟩ := exists_nat_gt (((A:ℝ)+1+q)/(1-2*p-1/H))
  refine ⟨K,fun N hN a => ?_⟩
  let P := fun i : ℕ => g (a+i) + g (a+i+q) < 1
  have small (i : ℕ) (hl : A ≤ i) (h : P i) : |Real.cos (α+((a+i:ℕ):ℝ)*θ)| < 2*ε := by
    have h₁ : -ε ≤ Real.cos (α+((a+i:ℕ):ℝ)*θ) := by
      by_contra! hh
      unfold P at h
      rw [hA _ (by omega) hh] at h
      linarith [(hg (a+i+q)).1]
    have h₂ : -ε ≤ Real.cos (α+((a+i+q:ℕ):ℝ)*θ) := by
      by_contra! hh
      unfold P at h
      rw [hA _ (by omega) hh] at h
      linarith [(hg (a+i)).1]
    rw [Nat.cast_add,add_mul,← add_assoc] at h₂
    exact abs_lt.mpr ⟨by linarith,by linarith only [h₂,
      (abs_lt.mp (hq (α+((a+i:ℕ):ℝ)*θ))).2]⟩
  have hsp (m n : ℕ) (hm : A ≤ m) (hmn : m < n) (hx : P m) (hy : P n) : m+H ≤ n := by
    by_contra! h
    have ht := hs (n-m) (by omega) (by omega) (α+((a+m:ℕ):ℝ)*θ)
    rw [show α+((a+m:ℕ):ℝ)*θ + ((n-m:ℕ):ℝ)*θ = α+((a+n:ℕ):ℝ)*θ by
      rw [Nat.cast_sub hmn.le,Nat.cast_add,Nat.cast_add]; ring] at ht
    linarith only [small m hm hx,small n (by omega) hy,ht]
  have hc := runCount_of_spacing hH' hsp 0 N
  simp [runCount] at hc
  have hc' : (((Finset.range N).filter P).card : ℝ) ≤ (A:ℝ) + ((N/H:ℕ):ℝ) + 1 := by
    exact_mod_cast (by omega : ((Finset.range N).filter P).card ≤ A + N/H + 1)
  have hdiv : ((N/H:ℕ):ℝ) ≤ (1/(H:ℝ))*N := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N H
  let F := fun i : ℕ => g (a+i)
  have hsum : (∑ _i ∈ Finset.range N, (1:ℝ)) ≤
      ∑ i ∈ Finset.range N, (F i + F (q+i) + if P i then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    unfold F
    rw [show a+(q+i) = a+i+q by omega]
    split
    · linarith [(hg (a+i)).1,(hg (a+i+q)).1]
    · rename_i h
      exact le_trans (le_of_not_gt h) (le_of_eq (add_zero _).symm)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  have hshift : (∑ i ∈ Finset.range N, F (q+i)) ≤ (∑ i ∈ Finset.range N, F i) + q := by
    have he := Finset.sum_range_add F q N
    rw [Nat.add_comm q N,Finset.sum_range_add F N q] at he
    have hn : 0 ≤ ∑ i ∈ Finset.range q, F i :=
      Finset.sum_nonneg fun i _ => (hg _).1
    have hu : (∑ i ∈ Finset.range q, F (N+i)) ≤ ∑ _i ∈ Finset.range q, (1:ℝ) :=
      Finset.sum_le_sum fun i _ => (hg _).2
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hu
    linarith only [he,hn,hu]
  have hk := (div_lt_iff₀ hδ).mp (hK.trans_le (Nat.cast_le.mpr hN))
  change p*N < ∑ i ∈ Finset.range N, F i
  linarith only [hsum,hshift,hdiv,hc',hk]

/-- Indicator of a strict outgoing jump above the given exponential scale. -/
def jumpFlag (v : ℕ) (b : ℝ) (r : ℕ) : ℝ :=
  if Real.exp (runCenter (runIndex v r) * b) < riseAt v r then 1 else 0

/-- A scaled sinusoid is sufficient even for negative thresholds and negative
modal rates. In that case the approximation must hold after magnification. -/
theorem half_rise_of_wave {j v : ℕ} {z : ℂ} (hmul : 0 < zeroMult z)
    (hlimWave : Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * rate j z)) *
        riseAt v r + wave j (runCenter (runIndex v r)) z) atTop (𝓝 0))
    (hi : Irrational (stride v * freq j z / (2 * Real.pi)))
    {b : ℝ} (hr : b < rate j z) {p : ℝ} (hp : p < 1 / 2) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ a : ℕ,
      p*N < (∑ i ∈ Finset.range N, jumpFlag v b (a+i)) ∧
      (∑ i ∈ Finset.range N, jumpFlag v b (a+i)) < (1-p)*N := by
  let θ := stride v * freq j z
  let M : ℝ := 2 * zeroMult z
  have hm : 0 < M := mul_pos (by norm_num) (Nat.cast_pos.mpr hmul)
  have hlim := hlimWave.sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hr)))
  rw [sub_zero] at hlim
  have hpay (ε : ℝ) (he : 0 < ε) : ∀ᶠ r : ℕ in atTop,
      (Real.cos (θ/2+r*θ) < -ε → jumpFlag v b r = 1) ∧
      (ε < Real.cos (θ/2+r*θ) → jumpFlag v b r = 0) := by
    have h := hlim.abs
    rw [abs_zero] at h
    filter_upwards [h.eventually_lt_const (mul_pos hm he)] with r h'
    let t := runCenter (runIndex v r)
    change |Real.exp (-(t*rate j z)) * riseAt v r + wave j t z -
      Real.exp (-(t*(rate j z-b)))| < M*ε at h'
    have hw : wave j t z = M * Real.cos (θ/2+r*θ) := by
      rw [wave]
      unfold t M θ
      rw [runCenter_on]
      ring_nf
    rw [hw,show -(t*(rate j z-b)) = -(t*rate j z)+t*b by ring,Real.exp_add,abs_lt] at h'
    unfold jumpFlag
    constructor
    · intro hc
      apply if_pos
      apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*rate j z))).le
      change Real.exp (-(t*rate j z)) * Real.exp (t*b) < _
      linarith only [h'.1,mul_lt_mul_of_pos_left hc hm]
    · intro hc
      apply if_neg
      intro hx
      change Real.exp (t*b) < riseAt v r at hx
      linarith only [h'.2,mul_lt_mul_of_pos_left hc hm,
        mul_lt_mul_of_pos_left hx (Real.exp_pos (-(t*rate j z)))]
  have hg (r : ℕ) : 0 ≤ jumpFlag v b r ∧ jumpFlag v b r ≤ 1 := by
    unfold jumpFlag
    split <;> norm_num
  obtain ⟨K,hK⟩ := half_lower (α := θ/2) hi hg
    (fun ε he => (hpay ε he).mono fun _ h => h.1) hp
  obtain ⟨L,hL⟩ := half_lower (α := θ/2 + Real.pi) (g := fun r => 1 - jumpFlag v b r)
    hi (fun r => ⟨sub_nonneg.mpr (hg r).2,sub_le_self _ (hg r).1⟩) (by
      intro ε he
      filter_upwards [hpay ε he] with r h hc
      change Real.cos (θ/2 + Real.pi + r*θ) < -ε at hc
      rw [add_right_comm,Real.cos_add_pi,neg_lt_neg_iff] at hc
      exact sub_eq_self.mpr (h.2 hc)) hp
  refine ⟨K+L,fun N hn a => ⟨hK N (by omega) a,?_⟩⟩
  have h := hL N (by omega) a
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  linarith only [h]

/-- A single irrational leading rotation gives frequency exactly one half
in the limit, uniformly in the block start. -/
theorem half_rise_density {j v : ℕ} (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = j)
    {z : ℂ} (hz : FirstLeader j z) (hl : leaders j (rate j z) = {z})
    (hi : Irrational (stride v * freq j z / (2 * Real.pi)))
    {b : ℝ} (hb : 0 ≤ b) (hr : b < rate j z) {p : ℝ} (hp : p < 1 / 2) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ a : ℕ,
      p*N < (∑ i ∈ Finset.range N, jumpFlag v b (a+i)) ∧
      (∑ i ∈ Finset.range N, jumpFlag v b (a+i)) < (1-p)*N := by
  refine half_rise_of_wave (multiplicity_pos hz.1) ?_ hi hr hp
  simpa only [leadingWave,hl,Finset.sum_singleton] using
    rise_leaders hv hs (hb.trans hr.le) hz.2.1

private theorem scaled_resonance {j v : ℕ} {z : ℂ} {x : ℚ}
    (hx : (x : ℝ) = stride v * freq j z / (2 * Real.pi))
    {D : ℕ} (hd : x.den ∣ D) :
    let w : ℂ := ⟨z.re,D*z.im⟩
    phaseStep v (freq j w + freq j w) = 1 := by
  obtain ⟨l,rfl⟩ := hd
  have hp : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  rw [Rat.cast_def,div_eq_div_iff hp.ne' (by positivity)] at hx
  dsimp only
  rw [phaseStep,Complex.exp_eq_one_iff]
  refine ⟨2*x.num*l,?_⟩
  have he : stride v * (freq j (⟨z.re,↑(x.den*l)*z.im⟩ : ℂ) +
      freq j (⟨z.re,↑(x.den*l)*z.im⟩ : ℂ)) =
      ((2*x.num*l:ℤ):ℝ) * (2 * Real.pi) := by
    unfold freq at hx ⊢
    dsimp only
    push_cast
    linear_combination -2*(l:ℝ) * hx
  rw [he]
  push_cast
  ring

/-- Two is also the bound when each slope can have its own rational denominator. -/
theorem no_three_rational (k : ℕ) {a b c : ℕ} (ha : 10 ≤ a) (hab : a < b)
    (hbc : b < c) {z : ℂ} (hz : 0 < z.im) (hβ : 0 ≤ z.re)
    (hx : ¬ Irrational (stride (testValuation a k) * freq a z / (2 * Real.pi)))
    (hy : ¬ Irrational (stride (testValuation b k) * freq b z / (2 * Real.pi)))
    (hw : ¬ Irrational (stride (testValuation c k) * freq c z / (2 * Real.pi))) : False := by
  unfold Irrational at hx hy hw
  obtain ⟨x,hx⟩ := not_not.mp hx
  obtain ⟨y,hy⟩ := not_not.mp hy
  obtain ⟨w,hw⟩ := not_not.mp hw
  let D := x.den * y.den * w.den
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) w.den_pos
  apply no_three_doubled k ha hab hbc (z := ⟨z.re,D*z.im⟩)
    (mul_pos (Nat.cast_pos.mpr hd) hz) hβ
  · exact scaled_resonance hx (show x.den ∣ D from ⟨y.den*w.den,by unfold D; ring⟩)
  · exact scaled_resonance hy (show y.den ∣ D from ⟨x.den*w.den,by unfold D; ring⟩)
  · exact scaled_resonance hw (show w.den ∣ D from ⟨x.den*y.den,by unfold D; ring⟩)

/-- A fixed positive gap below one half may depend on the slope.
Only the length is required to be arbitrarily large. -/
def belowHalf (v : ℕ) (b : ℝ) : Prop :=
  ∃ p : ℝ, p < 1 / 2 ∧ ∀ K : ℕ, ∃ a N : ℕ, K ≤ N ∧
    (∑ i ∈ Finset.range N, jumpFlag v b (a+i)) ≤ p*N

def halfPass (k : ℕ) (d : ℕ → ℝ) (j : ℕ) : Prop :=
  belowHalf (testValuation j k) (d j)

def halfMiss (k j : ℕ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < slopeRate j ∧ belowHalf (testValuation j k) b

theorem halfMiss_alias {k j i : ℕ} (hj : 4 ≤ j) (h : halfMiss k j) (hi : j < i)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader i z) :
    ¬ Irrational (stride (testValuation j k) * freq j z / (2 * Real.pi)) := by
  obtain ⟨b,hb,hp,hw⟩ := h
  obtain ⟨u,hu⟩ := slopeRate_attained (hb.trans_lt hp)
  obtain ⟨hu,heu⟩ := Finset.mem_filter.mp hu
  have hrate := hp.trans_le (heu.symm.le.trans (hz.2.1 u hu))
  have hsingle : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => first_unique (by omega) hi hz hz' h.1 h.2, by
      rintro rfl
      exact ⟨hz.1,rfl⟩⟩
  intro hrot
  obtain ⟨p,hp',hbig⟩ := hw
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨K,hK⟩ := half_rise_density hv hs hz hsingle hrot hb hrate hp'
  obtain ⟨a,N,hN,hsmall⟩ := hbig K
  exact (hK N hN a).1.not_ge hsmall

open scoped Classical in
def halfMissBand (k M : ℕ) := (Finset.Icc M (M^2)).filter (halfMiss k)

theorem halfMissBand_count (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((halfMissBand k M).card : ℝ) ≤
      3 * rightInclusiveCount (2 * (M : ℝ)) (1/2+b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (16 : ℕ)] with M hA' hM
  have bounds (j) (hj : j ∈ halfMissBand k M) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  refine leader_charge_bound (halfMissBand k M) id
    (fun j z => 0 < z.im ∧ 0 ≤ z.re ∧
      ¬ Irrational (stride (testValuation j k) * freq j z / (2 * Real.pi))) ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := bounds j hj
    obtain ⟨z,hz,hr⟩ := hA j (hA'.trans hl)
    have h4 : 4 ≤ j := by omega
    have ht := mode_height_of_pos_rate h4 hu hz.1 (hb.trans_lt hr)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at ht
    refine ⟨z,hz,ht,by linarith only [hr,rate_lt h4 hz.1],?_⟩
    intro d _ hjd hz'
    obtain ⟨⟨_,hβ,_⟩,hy,_⟩ := mem_cutoff.mp hz.1
    exact ⟨hy,hβ.le,halfMiss_alias h4 (Finset.mem_filter.mp hj).2 hjd hz hz'⟩
  · intro i hi j _ l _ hij hjl w h₁ h₂ h₃
    exact no_three_rational k (by have := (bounds i hi).1; omega : 10 ≤ i) hij hjl
      h₁.1 h₁.2.1 h₁.2.2 h₂.2.2 h₃.2.2

theorem halfMissBand_power_zero (k : ℕ) {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => ((halfMissBand k M).card : ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero hb _ (halfMissBand_count k hb hd) hu hq

private theorem half_bound (k : ℕ) {P : ℕ → Prop} {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    (hd : u < maximalDisplacement) (h : ∀ᶠ j in atTop, P j → halfMiss k j) :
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
  refine slopeMass_bound_of_band (Q := halfMiss k) (s := s) hp (by linarith only [hs']) h ?_
  filter_upwards [(halfMissBand_power_zero k (h₀.trans hb.le) hd' hu' hs).eventually_le_const
    zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hm'
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

theorem belowHalf_iff_strip (k : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (halfPass k d) (3*(1/2-u)/(3/2-u)/2) J) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro hm
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    have h : ∀ᶠ j in atTop, halfPass k d j → halfMiss k j := by
      filter_upwards [hl,ht.eventually_lt_const hb,slopeRate_tendsto.eventually_const_lt hb']
        with j hj hu' hv
      exact fun h' => ⟨d j,(le_max_left _ _).trans hj,hu'.trans hv,h'⟩
    obtain ⟨C,hC⟩ := half_bound k h₀ hu hd h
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
    have hg (k : ℕ) : belowHalf (testValuation j k) (d j) := by
      let v := testValuation j k
      obtain ⟨hv,hs⟩ := testValuation_spec hj' k
      refine ⟨0,by norm_num,?_⟩
      have hm : ∀ z ∈ modes j, rate j z < d j := by
        intro z hz
        exact (rate_lt_clipped hj' hz).trans_le
          ((max_le_max le_rfl (by linarith only [hd])).trans hj)
      obtain ⟨R,hR⟩ := eventually_atTop.mp
        ((rise_small_of_rates hv hs ((le_max_left _ _).trans hj) hm).eventually_lt_const
          zero_lt_one)
      intro K
      refine ⟨R,K+1,by omega,?_⟩
      have he : (∑ i ∈ Finset.range (K+1), jumpFlag v (d j) (R+i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh := hR (R+i) (by omega)
        rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
        rw [jumpFlag, if_neg (not_lt.mpr hh.le)]
      rw [he,zero_mul]
    exact hg k

theorem belowHalf_iff_RH (k : ℕ) {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (halfPass k d) (1/2) J) ↔ RiemannHypothesis := by
  have h := belowHalf_iff_strip k le_rfl (by norm_num) ht (by
    filter_upwards [hl] with j hj
    refine max_le hj ?_
    have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
    linarith)
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis :=
    ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h' maximalDisplacement_nonneg),
      fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩
  norm_num at h
  exact h.trans he

theorem unit_belowHalf_iff_RH (k : ℕ) :
    (∀ C : ℝ, ∃ J, C < slopeMass (halfPass k (fun _ => 0)) (1/2) J) ↔ RiemannHypothesis :=
  belowHalf_iff_RH k tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)

#print axioms half_rise_density
#print axioms no_three_rational
#print axioms halfMissBand_count
#print axioms belowHalf_iff_strip
#print axioms unit_belowHalf_iff_RH

end RiemannResearch.Analysis.PrimeRuns
