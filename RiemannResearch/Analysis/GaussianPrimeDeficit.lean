/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# One-sided prime deficits on sparse initial arithmetic progressions

Source: the user's Gaussian prime block question. The proof adapts the
signed peak of HeatPrimeGrowth with the retained-copy
estimate of GaussianPrimeBlocks. Every progression begins at its first
positive multiple. The stride can grow arbitrarily quickly.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray

/-- An extra logarithm in the fit absorbs the factor four between
the two-sided and one-sided detection lengths. -/
theorem retained_fit_eight {σ p : ℝ} (hσ : 1/2 ≤ σ) (hs : σ ≤ 1)
    (hp : 3 * (1-σ)/(2-σ) < p) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, 8 * (retained k σ).card ≤ sparseWidth p A k := by
  have hT : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [retained_fit hσ hs hp (A+1), hT.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 4] with k hk ht hl
  let T := 2*(k:ℝ)
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht
  have hl4 : 4 ≤ Real.log T := hl
  have hl0 : 0 < Real.log T := by linarith
  have hc := (Nat.cast_le (α := ℝ)).mpr hk
  unfold sparseWidth at hc ⊢
  have hb := hc.trans (Nat.floor_le (by positivity))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb
  change 2 * ((retained k σ).card : ℝ) ≤ T^p / (2 * (Real.log T)^(A+1)) at hb
  rw [Real.rpow_add_one hl0.ne', le_div_iff₀ (by positivity)] at hb
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  change 8 * ((retained k σ).card : ℝ) ≤ T^p / (2 * (Real.log T)^A)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hb, mul_le_mul_of_nonneg_left hl4
    (show 0 ≤ 4 * ((retained k σ).card : ℝ) * (Real.log T)^A by positivity)]

/-- A zero beyond the proposed strip forces a positive deficit on every
initial progression at every sufficiently large scale. -/
theorem sparse_deficit_of_zero {T b p : ℝ} {ρ : ℂ} (hb : 0 ≤ b)
    (hp : 3*(1/2-b)/(3/2-b) ≤ p) (A : ℝ) (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧ j ≤ sparseWidth p A k ∧
      heatScale b k (d*j) < primeReading k (d*j) := by
  classical
  obtain ⟨a,hba,ha⟩ := exists_between hρ
  have hr : ρ.re < 1 := (mem_cutoff.mp hz).1.2.2
  have hq : 3 * (1-(1/2+a))/(2-(1/2+a)) < p := by
    refine lt_of_lt_of_le ?_ hp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith only [hba]
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr ha))
  filter_upwards [linear_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 8, hh.eventually_ge_atTop 1,
    retained_fit_eight (by linarith) (by linarith) hq A,
    centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/4)]
    with k hn hk hk' hu hfit he d hd
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  let i : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  let u : ↥(retained k (1/2+a)) :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show 1/2+a ≤ ρ.re by linarith⟩⟩
  let z := fun v : ↥(retained k (1/2+a)) => heatAtom k v.val.1.1 ^ d
  have hl : 8 * Real.exp (a * (k:ℝ)^4) < ‖heatAtom k ρ‖ := by
    rw [heatAtom_norm, ← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    dsimp only [c] at hu
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  have hzd : 8 * heatScale a k d < ‖z u‖ := by
    change 8 * heatScale a k d < ‖heatAtom k ρ ^ d‖
    rw [norm_pow, heatScale_pow]
    have h8 : (8:ℝ) ≤ 8^d := le_self_pow₀ (by norm_num) hd.ne'
    refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_lt ?_
    rw [← mul_pow]
    exact pow_lt_pow_left₀ hl (by positivity) hd.ne'
  obtain ⟨j,hj,hL,hpeak⟩ := large_real_power_scaled z u (show 0 < heatScale a k d from
    Real.exp_pos _) hzd
  rw [Fintype.card_coe] at hL
  refine ⟨j,hj,hL.trans hfit,?_⟩
  have hret : (∑ v, (z v ^ j).re) = retainedTrace k (1/2+a) (d*j) := by
    simp only [z, ← pow_mul]
    exact Finset.sum_attach (retained k (1/2+a)) (fun v => (heatAtom k v.1.1 ^ (d*j)).re)
  have hpow : heatScale a k d ^ j = heatScale a k (d*j) := by
    rw [heatScale_pow, heatScale_pow, pow_mul]
  rw [hret, hpow] at hpeak
  have hpos := Nat.mul_pos hd hj
  have hom := (abs_le.mp (omitted_trace_bound hn a hpos)).1
  have herr := (abs_le.mp (show |blockRemainder k (d*j)| ≤ 1/4 from he _ hpos)).1
  linarith only [retained_block_identity k (1/2+a) (d*j), hpeak, hom, herr,
    heatScale_mono hba.le k (d*j), heatScale_one_le hb k (d*j)]

/-- One upper bound on the normalized deficit, equivalently a lower
bound on the prime sum. This includes the endpoint of the strip. -/
theorem cofinal_sparse_deficit_iff_strip {b p : ℝ} (hb : 0 ≤ b)
    (hp : 3*(1/2-b)/(3/2-b) ≤ p) (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ sparseWidth p A k →
      primeReading k (d*j) ≤ heatScale b k (d*j)) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    have hright {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) : ρ.re - 1/2 ≤ b := by
      by_contra! hd
      obtain ⟨k,⟨d,hD,hg⟩,hbad⟩ :=
        (h.and_eventually (sparse_deficit_of_zero hb hp A hz hd)).exists
      obtain ⟨j,hj,hL,hl⟩ := hbad d hD
      exact hl.not_ge (hg j hj hL)
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · exact hb
    · have hr := hright (reflect_mem hρ)
      rw [Zeta23.reflect_re] at hr
      exact abs_le.mpr ⟨by linarith only [hr],hright hρ⟩
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks h] with k hk
    refine ⟨1,by decide,?_⟩
    intro j hj _
    have hu := (abs_le.mp (hk j 1 1 hj (by decide) 0 (by decide))).2
    rw [Nat.add_zero] at hu
    linarith only [hu, heatScale_one_le hb k (1*j)]

theorem cofinal_sparse_deficit_iff_RH (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      primeReading k (d*j) ≤ 1) ↔ RiemannHypothesis := by
  have h := cofinal_sparse_deficit_iff_strip (b := 0) (p := 1) le_rfl (by norm_num) A
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis := by
    rw [← maximalDisplacement_eq_zero_iff_RH]
    exact ⟨fun ha => le_antisymm ha maximalDisplacement_nonneg, fun ha => ha.le⟩
  simpa only [heatScale,zero_mul,Real.exp_zero] using h.trans he

/-- Maximum positive logarithmic deficit per unit of log center. -/
def sparseDeficitRate (A : ℝ) (d : ℕ → ℕ) (k : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc 1 (sparseWidth 1 A k)).image (fun j =>
    Real.log (max 1 (primeReading k (d k*j))) / (((d k*j:ℕ):ℝ)*(k:ℝ)^4)))).max'
      ⟨0,Finset.mem_insert_self _ _⟩

theorem sparseDeficitRate_le_iff (A : ℝ) (d : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (hd : 0 < d k)
    {b : ℝ} (hb : 0 ≤ b) :
    sparseDeficitRate A d k ≤ b ↔ ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      primeReading k (d k*j) ≤ heatScale b k (d k*j) := by
  constructor
  · intro h j hj hJ
    have hp : 0 < ((d k*j:ℕ):ℝ)*(k:ℝ)^4 := by positivity
    have hlog : Real.log (max 1 (primeReading k (d k*j))) / (((d k*j:ℕ):ℝ)*(k:ℝ)^4) ≤
        sparseDeficitRate A d k := by
      apply Finset.le_max'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hJ⟩,rfl⟩)
    have he := Real.exp_le_exp.mpr ((div_le_iff₀ hp).mp (hlog.trans h))
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))] at he
    exact (le_max_right _ _).trans he
  · intro h
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hj,hJ⟩ := Finset.mem_Icc.mp hj
    have hj' : 0 < j := hj
    have hp : 0 < ((d k*j:ℕ):ℝ)*(k:ℝ)^4 := by positivity
    apply (div_le_iff₀ hp).mpr
    have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (heatScale_one_le hb k (d k*j)) (h j hj' hJ))
    rwa [heatScale, Real.log_exp] at hl

/-- Exact one-sided growth at width floor(k/log(2k)^A).
The positive stride may depend on k without a growth restriction. -/
theorem sparseDeficitRate_tendsto (A : ℝ) (d : ℕ → ℕ) (hd : ∀ᶠ k in atTop, 0 < d k) :
    Tendsto (sparseDeficitRate A d) atTop (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 0 ≤ b
    · have hq : 3*(1/2-b)/(3/2-b) ≤ 1 := by
        have hr : maximalDisplacement ≤ 1/2 := by
          apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
          rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
          · norm_num
          · obtain ⟨_,h₀,h₁⟩ := (mem_cutoff.mp hρ).1
            exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      by_contra hbad
      have hf : ∃ᶠ k : ℕ in atTop, ¬ b < sparseDeficitRate A d k :=
        not_eventually.mp hbad
      apply hb.not_ge
      apply (cofinal_sparse_deficit_iff_strip h hq A).mp
      exact (hf.and_eventually (hd.and (eventually_gt_atTop (0 : ℕ)))).mono
        (fun k hk => ⟨d k,hk.2.1,(sparseDeficitRate_le_iff A d hk.2.2 hk.2.1 h).mp
          (le_of_not_gt hk.1)⟩)
    · apply Filter.Eventually.of_forall
      intro k
      have hz : 0 ≤ sparseDeficitRate A d k := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      exact (lt_of_not_ge h).trans_le hz
  · intro b hb
    filter_upwards [all_gaussian_blocks (le_refl maximalDisplacement),
      hd, eventually_gt_atTop (0 : ℕ)] with k h hd' hk
    refine lt_of_le_of_lt ((sparseDeficitRate_le_iff A d hk hd' maximalDisplacement_nonneg).mpr ?_) hb
    intro j hj _
    have hu := (abs_le.mp (h j (d k) 1 hj hd' 0 (by decide))).2
    rw [Nat.add_zero] at hu
    linarith only [hu,heatScale_one_le maximalDisplacement_nonneg k (d k*j)]

#print axioms sparse_deficit_of_zero
#print axioms cofinal_sparse_deficit_iff_strip
#print axioms cofinal_sparse_deficit_iff_RH
#print axioms sparseDeficitRate_tendsto

/-- Finite Gaussian sum with prime weights, including the exact cutoff. -/
def finiteGaussianPrimes (k m : ℕ) : ℝ :=
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  let P := ∑ p ∈ (Finset.Icc 2 ⌊Real.exp (2*n)⌋₊).filter Nat.Prime,
    Real.log p * Real.exp (-((Real.log p - n)^2) / a)
  P / Real.sqrt (Real.pi * a)

theorem primeReading_le_one_iff (k m : ℕ) :
    primeReading k m ≤ 1 ↔
      Real.exp ((m:ℝ) * (k:ℝ)^4 + (m:ℝ) * (k:ℝ)^2 / 4) -
      Real.exp ((m:ℝ) * (k:ℝ)^4 / 2 + (m:ℝ) * (k:ℝ)^2 / 16) ≤ finiteGaussianPrimes k m := by
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  change (Real.exp (n+a/4) - finiteGaussianPrimes k m) / Real.exp (n/2+a/16) ≤ 1 ↔ _
  rw [div_le_iff₀ (Real.exp_pos _), one_mul, sub_le_comm]

/-- The lower inequality alone, with unit stride and no zeros in the test. -/
theorem sparse_prime_lower_iff_RH (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ ⌊(k:ℝ) / (Real.log (2*(k:ℝ)))^A⌋₊ →
      Real.exp ((m:ℝ) * (k:ℝ)^4 + (m:ℝ) * (k:ℝ)^2 / 4) -
      Real.exp ((m:ℝ) * (k:ℝ)^4 / 2 + (m:ℝ) * (k:ℝ)^2 / 16) ≤ finiteGaussianPrimes k m) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_sparse_deficit_iff_RH A).mp
    refine h.mono ?_
    intro k hk
    refine ⟨1,by decide,?_⟩
    intro m hm hM
    rw [sparseWidth_one] at hM
    rw [one_mul, primeReading_le_one_iff]
    exact hk _ hm hM
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [all_gaussian_blocks (maximalDisplacement_eq_zero_iff_RH.mpr h).le]
      with k hk m hm _
    rw [← primeReading_le_one_iff]
    have hu := (abs_le.mp (hk m 1 1 hm (by decide) 0 (by decide))).2
    simp only [Nat.add_zero, one_mul, heatScale, zero_mul, Real.exp_zero] at hu
    linarith only [hu]

theorem sparseDeficitRate_zero_iff_RH (A : ℝ) (d : ℕ → ℕ) (hd : ∀ᶠ k in atTop, 0 < d k) :
    Tendsto (sparseDeficitRate A d) atTop (𝓝 0) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  have h := sparseDeficitRate_tendsto A d hd
  exact ⟨fun h' => tendsto_nhds_unique h h', fun he => he ▸ h⟩

#print axioms sparse_prime_lower_iff_RH
#print axioms sparseDeficitRate_zero_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
