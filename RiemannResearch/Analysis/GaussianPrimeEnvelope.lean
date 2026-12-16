/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianPrimeCluster
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
/-!
# Short Gaussian blocks and separation between successful scales

Source: the Gaussian prime window question and the signed Fejer bound
DiskPowerDetection.constant_cost. Each successful scale receives a distinct
rightmost zero among the nearly maximizing terms. The proof uses no spacing hypothesis
on distinct zeros and does not require a fixed stride.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate

open DiskPowerDetection MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray

def shortWidth (k : ℕ) : ℕ := ⌊6 * Real.log (2*(k:ℝ))⌋₊

/-- The one-sided finite prime test, starting at the first multiple. -/
def ShortSuccess (b : ℝ) (k : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ shortWidth k →
    primeReading k (d*j) ≤ heatScale b k (d*j)

private theorem short_peak {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) {k : ℕ} (hk : 0 < k)
    (hn : (Fintype.card ι : ℝ) ≤ 1.48 * Real.log (2*(k:ℝ))) :
    ∃ j : ℕ, 0 < j ∧ j ≤ shortWidth k ∧ 1/256 < ∑ v, (z v ^ j).re := by
  by_contra! h
  have ht := constant_cost (shortWidth k + 1) z hz i hi
    (show (1:ℝ)/256 ≤ 1 by norm_num) (fun m hm hl => h m hm (Nat.le_of_lt_succ hl))
  push_cast at ht
  have hf : 6 * Real.log (2*(k:ℝ)) < (shortWidth k : ℝ)+1 := Nat.lt_floor_add_one _
  have hl := Real.log_pos (show 1 < 2*(k:ℝ) by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith)
  have hp : 0 < (shortWidth k : ℝ)+1 := by positivity
  have hc : 4*(Fintype.card ι : ℝ) + 2*(1/256:ℝ)*((shortWidth k : ℝ)+1-2) <
      (shortWidth k : ℝ)+1 := by linarith
  linarith only [ht,mul_lt_mul_of_pos_left hc hp]

/-- Log modulus divided by k squared, affine as a function of k squared. -/
def atomScore (k : ℕ) (ρ : ℂ) : ℝ :=
  (ρ.re-1/2)*(k:ℝ)^2 + (ρ.re^2 - ρ.im^2 - 1/4)/4

theorem heatAtom_score (k : ℕ) (ρ : ℂ) :
    ‖heatAtom k ρ‖ = Real.exp ((k:ℝ)^2 * atomScore k ρ) := by
  rw [heatAtom_norm, atomScore]
  congr 1
  ring

def closeCopies (k : ℕ) (H : ℝ) : Finset (Copies (2*(k:ℝ))) :=
  Finset.univ.filter (fun i => (k:ℝ) * (H-atomScore k i.1.1) ≤ 1/1000000)

private theorem discarded_small :
    ∀ᶠ k : ℕ in atTop,
      (heatCount k : ℝ) * Real.exp (-((k:ℝ)/1000000)) ≤ 1/1024 := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)/1000000) atTop atTop from
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually_lt_const
        (show (0:ℝ) < 1/10000000000000 by norm_num)
  filter_upwards [linear_count,h] with k hn hk
  change 256 * heatCount k ≤ k^2 at hn
  have hn' : 256 * (heatCount k : ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  change ((k:ℝ)/1000000)^2 * Real.exp (-((k:ℝ)/1000000)) < _ at hk
  linarith only [hk,mul_le_mul_of_nonneg_right hn' (Real.exp_pos (-((k:ℝ)/1000000))).le]

private theorem normalized_trace {k : ℕ} {H : ℝ} (hk : 0 < k)
    (hD : (heatCount k : ℝ) * Real.exp (-((k:ℝ)/1000000)) ≤ 1/1024)
    {m : ℕ} (hm : 0 < m) :
    let R := Real.exp ((k:ℝ)^2*H)
    let w := fun i : Copies (2*(k:ℝ)) => heatAtom k i.1.1 / (R:ℂ)
    (∑ i ∈ closeCopies k H, (w i ^ m).re) ≤ trace k m / R^m + 1/1024 := by
  classical
  intro R w
  have hp : 0 < R := Real.exp_pos _
  have he : trace k m / R^m = ∑ i, (w i ^ m).re := by
    rw [div_eq_iff (by positivity), Finset.sum_mul]
    unfold trace
    apply Finset.sum_congr rfl
    intro i _
    have hid : heatAtom k i.1.1 = w i * (R:ℂ) := by
      dsimp only [w]
      exact (div_mul_cancel₀ _ (by exact_mod_cast hp.ne')).symm
    conv_lhs => rw [hid,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  let D := Real.exp (-((k:ℝ)/1000000))
  let S := Finset.univ \ closeCopies k H
  have hbound (i : Copies (2*(k:ℝ))) (hi : i ∈ S) : |(w i ^ m).re| ≤ D := by
    have hg : 1/1000000 < (k:ℝ)*(H-atomScore k i.1.1) := by
      exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hw : ‖w i‖ ≤ D := by
      dsimp only [w,D,R]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        heatAtom_score,← Real.exp_sub,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α := ℝ) k)]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hw m).trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one (Real.exp_pos _).le
      (show D ≤ 1 from Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hm
  have hcard : (S.card : ℝ) ≤ heatCount k := by
    have h := Finset.card_le_univ S
    rw [card_copies] at h
    exact Nat.cast_le.mpr h
  have hsum : |∑ i ∈ S, (w i ^ m).re| ≤ 1/1024 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans hD
  have hdec : (∑ i ∈ S, (w i ^ m).re) + (∑ i ∈ closeCopies k H, (w i ^ m).re) =
      ∑ i, (w i ^ m).re := Finset.sum_sdiff (Finset.subset_univ _)
  linarith only [he,hdec,(abs_le.mp hsum).1]


/-- A successful short test and a large atom require many nearly maximal copies. -/
private theorem success_many {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b)
    (hD : (heatCount k : ℝ) * Real.exp (-((k:ℝ)/1000000)) ≤ 1/1024)
    (he : ∀ m : ℕ, 0 < m → |blockRemainder k m| ≤ 1/4)
    (i : Copies (2*(k:ℝ))) (H : ℝ) (hi : atomScore k i.1.1 = H)
    (hmax : ∀ v : Copies (2*(k:ℝ)), atomScore k v.1.1 ≤ H)
    (hR : 1024 * Real.exp (b*(k:ℝ)^4) ≤ Real.exp ((k:ℝ)^2*H))
    (hg : ShortSuccess b k) :
    1.48 * Real.log (2*(k:ℝ)) < ((closeCopies k H).card : ℝ) := by
  classical
  obtain ⟨d,hd,hs⟩ := hg
  by_contra! hsmall
  let R := Real.exp ((k:ℝ)^2*H)
  have hp : 0 < R := Real.exp_pos _
  let w := fun v : Copies (2*(k:ℝ)) => heatAtom k v.1.1 / (R:ℂ)
  have hw (v : Copies (2*(k:ℝ))) :
      ‖w v‖ = Real.exp ((k:ℝ)^2 * atomScore k v.1.1) / R := by
    dsimp only [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,heatAtom_score]
  let z := fun v : ↥(closeCopies k H) => w v.val ^ d
  let u : ↥(closeCopies k H) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hi]; simp⟩⟩
  have hz (v : ↥(closeCopies k H)) : ‖z v‖ ≤ 1 := by
    dsimp only [z]
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [hw,div_le_one hp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax v.val) (by positivity))
  have hu : ‖z u‖ = 1 := by
    change ‖w i ^ d‖ = 1
    rw [norm_pow,hw,hi,show Real.exp ((k:ℝ)^2 * H) = R from rfl,div_self hp.ne',one_pow]
  obtain ⟨j,hj,hL,hpeak⟩ := short_peak z hz u hu hk (by rwa [Fintype.card_coe])
  let m := d*j
  have hm : 0 < m := Nat.mul_pos hd hj
  have heq : (∑ v, (z v ^ j).re) = ∑ v ∈ closeCopies k H, (w v ^ m).re := by
    simp only [z,← pow_mul]
    exact Finset.sum_attach (closeCopies k H) (fun v => (w v ^ m).re)
  rw [heq] at hpeak
  have hs' : trace k m ≤ heatScale b k m := by
    linarith only [centered_block_identity k m, (abs_le.mp (he m hm)).1,
      show primeReading k m ≤ heatScale b k m from hs j hj hL,heatScale_one_le hb k m]
  have hr : 1024 * heatScale b k m ≤ R^m := by
    rw [heatScale_pow]
    have hpow : (1024:ℝ) ≤ 1024^m := le_self_pow₀ (by norm_num) hm.ne'
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hR m
  have hdiv : trace k m / R^m ≤ 1/1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hr,hs']
  have hrest : (∑ v ∈ closeCopies k H, (w v ^ m).re) ≤ trace k m / R^m + 1/1024 :=
    normalized_trace (H := H) hk hD hm
  linarith only [hrest,hdiv,hpeak]

/-- A zero on the right of every almost-maximizing copy. -/
def LeadingAt (k : ℕ) (ρ : ℂ) : Prop :=
  ρ ∈ cutoff (2*(k:ℝ)) ∧ 0 < atomScore k ρ ∧
  (∀ z : ℂ, IsNontrivialZero z → 0 < z.im →
    (k:ℝ)*(atomScore k z - atomScore k ρ) ≤ 1/1000000) ∧
  ∃ z ∈ cutoff (2*(k:ℝ)), z.re ≤ ρ.re ∧ 0.01 < |z.im-ρ.im| ∧
    (k:ℝ)*(atomScore k ρ - atomScore k z) ≤ 1/1000000

/-- Two distinct successful scales cannot charge the same zero. -/
theorem LeadingAt.unique {k l : ℕ} (hk : 0 < k) (hkl : k < l) {ρ : ℂ}
    (h₁ : LeadingAt k ρ) (h₂ : LeadingAt l ρ) : False := by
  obtain ⟨z,hz,hre,him,h₂'⟩ := h₂.2.2.2
  have h₁' := h₁.2.2.1 z (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkl' : (k:ℝ)+1 ≤ l := by exact_mod_cast hkl
  have hdiff : 0 ≤ ρ.re-z.re := sub_nonneg.mpr hre
  have h₂'' : (k:ℝ)*(atomScore l ρ - atomScore l z) ≤ 1/1000000 := by
    by_cases h : 0 ≤ atomScore l ρ - atomScore l z
    · exact (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ l) h).trans h₂'
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans (by norm_num)
  have hgap : 2*(k:ℝ) ≤ (l:ℝ)^2-(k:ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ (k:ℝ)+1 by positivity) hkl' 2]
  have hx : ((k:ℝ)^2)*(ρ.re-z.re) ≤ 1/1000000 := by
    have hx' := mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hdiff)
    unfold atomScore at h₁' h₂''
    linarith only [hx',h₁',h₂'']
  have hs : ρ.re-z.re ≤ 1/1000000 := by
    exact (le_mul_of_one_le_left hdiff (one_le_pow₀ hk')).trans hx
  have he : |atomScore k z - atomScore k ρ| ≤ 1/1000000 := by
    have hlo : (k:ℝ)*(atomScore k ρ - atomScore k z) ≤ 1/1000000 := by
      apply le_trans _ h₂''
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold atomScore
      linarith only [mul_nonneg (show 0 ≤ (l:ℝ)^2-(k:ℝ)^2 by linarith) hdiff]
    have hab : (k:ℝ)*|atomScore k z - atomScore k ρ| ≤ 1/1000000 := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul,abs_le]
      constructor <;> linarith only [hlo,h₁']
    exact (le_mul_of_one_le_left (abs_nonneg _) hk').trans hab
  obtain ⟨_,hz₀,hz₁⟩ := (mem_cutoff.mp hz).1
  obtain ⟨_,hr₀,hr₁⟩ := (mem_cutoff.mp h₁.1).1
  have hsq : ρ.re^2-z.re^2 ≤ 2/1000000 := by
    nlinarith only [hs,mul_nonneg hdiff (show 0 ≤ 2-(ρ.re+z.re) by linarith)]
  have hpos : 0 ≤ ρ.re^2-z.re^2 := by nlinarith
  have hpz := (mem_cutoff.mp hz).2.1
  have hpr := (mem_cutoff.mp h₁.1).2.1
  rw [abs_le] at he
  unfold atomScore at he
  have he' : 0 ≤ (k:ℝ)^2 * (ρ.re-z.re) := mul_nonneg (sq_nonneg _) hdiff
  rcases lt_abs.mp him with h|h
  · have h' : 0.01^2 < z.im^2-ρ.im^2 := by
      nlinarith only [mul_pos (show 0 < z.im-ρ.im-0.01 by linarith)
        (show 0 < z.im+ρ.im+0.01 by linarith),hpr]
    linarith only [he.1,hpos,h',he']
  · have h' : 0.01^2 < ρ.im^2-z.im^2 := by
      nlinarith only [mul_pos (show 0 < ρ.im-z.im-0.01 by linarith)
        (show 0 < ρ.im+z.im+0.01 by linarith),hpz]
    linarith only [he.2,hsq,h',hx]


/-- A single fixed zero beyond the strip forces a different witness at
every successful large k. The stride and all orders are unrestricted above. -/
theorem success_charged {T b : ℝ} {ρ : ℂ} (hb : 0 ≤ b) (hz : ρ ∈ cutoff T)
    (hρ : b < ρ.re-1/2) :
    ∀ᶠ k : ℕ in atTop, ShortSuccess b k →
      ∃ z : ℂ, LeadingAt k z ∧ 1/2+b ≤ z.re := by
  classical
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1/4)/4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [narrow_cluster_bound, discarded_small,
    centered_primeReading_uniform (by norm_num : (0:ℝ) < 1/4),
    eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 1024,hh.eventually_ge_atTop 2]
    with k hlocal hD he hk ht hk' hu hg
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hmem := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith) hz
  let j : Copies (2*(k:ℝ)) := ⟨⟨ρ,hmem⟩,⟨0,multiplicity_pos hmem⟩⟩
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun v : Copies (2*(k:ℝ)) => atomScore k v.1.1) ⟨j,Finset.mem_univ _⟩
  let H := atomScore k i.1.1
  have hbig : b*(k:ℝ)^2 + 2 ≤ H := by
    refine le_trans ?_ (hmax j (Finset.mem_univ _))
    change b*(k:ℝ)^2 + 2 ≤ atomScore k ρ
    unfold atomScore
    dsimp only [c] at hu
    linarith only [hu]
  have hr : 1024 * Real.exp (b*(k:ℝ)^4) ≤ Real.exp ((k:ℝ)^2*H) := by
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hk',mul_le_mul_of_nonneg_left hbig (sq_nonneg (k:ℝ))]
  have hm := success_many hk hb hD he i H rfl (fun v => hmax v (Finset.mem_univ _)) hr hg
  have hnear (v : Copies (2*(k:ℝ))) (hv : v ∈ closeCopies k H) :
      b*(k:ℝ)^2 + 1 ≤ atomScore k v.1.1 ∧ 1/2+b ≤ v.1.1.re := by
    have h₁ : (k:ℝ)*(H-atomScore k v.1.1) ≤ 1/1000000 := (Finset.mem_filter.mp hv).2
    have h₂ : atomScore k v.1.1 ≤ H := hmax v (Finset.mem_univ _)
    have h₃ : b*(k:ℝ)^2 + 1 ≤ atomScore k v.1.1 := by
      linarith only [hbig,h₁,le_mul_of_one_le_left (sub_nonneg.mpr h₂) hk1]
    refine ⟨h₃,?_⟩
    have h₄ := mem_cutoff.mp v.1.2
    have hγ := one_lt_im_of_positive_zero h₄.1 h₄.2.1
    have h₅ : v.1.1.re^2 ≤ v.1.1.im^2 := by nlinarith [h₄.1.2.1,h₄.1.2.2]
    by_contra! h
    unfold atomScore at h₃
    linarith only [h₃,h₅,mul_le_mul_of_nonneg_right h.le (sq_nonneg (k:ℝ))]
  have hni : i ∈ closeCopies k H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [H]⟩
  obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image (closeCopies k H) (fun v => v.1.1.re) ⟨i,hni⟩
  have hc := hnear v hv
  have hvpos : 0 < atomScore k v.1.1 := by
    linarith only [hc.1,mul_nonneg hb (sq_nonneg (k:ℝ))]
  have hfar : ∃ w ∈ closeCopies k H, 0.01 < |w.1.1.im-v.1.1.im| := by
    by_contra! h
    exact hm.not_ge (hlocal v.1.1.im (mem_cutoff.mp v.1.2).2.2 _ (fun w hw =>
      ⟨by linarith only [(hnear w hw).2,hb], h w hw⟩))
  obtain ⟨w,hw,hw'⟩ := hfar
  refine ⟨v.1.1,⟨v.1.2,hvpos,?_,⟨w.1.1,w.1.2,hvmax w hw,hw',?_⟩⟩,hc.2⟩
  · intro z hz' him
    by_cases him' : z.im ≤ 2*(k:ℝ)
    · have hz'' := mem_cutoff.mpr ⟨hz',him,him'⟩
      let l : Copies (2*(k:ℝ)) := ⟨⟨z,hz''⟩,⟨0,multiplicity_pos hz''⟩⟩
      have hl : atomScore k z ≤ H := hmax l (Finset.mem_univ _)
      exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hl (le_refl (atomScore k v.1.1)))
        (Nat.cast_nonneg (α := ℝ) k)) (Finset.mem_filter.mp hv).2
    · have hn : atomScore k z ≤ 0 := by
        have hre : z.re^2 ≤ 1 := by nlinarith [hz'.2.1,hz'.2.2]
        have him2 := pow_le_pow_left₀ (show 0 ≤ 2*(k:ℝ) by positivity) (le_of_not_ge him') 2
        unfold atomScore
        linarith only [hre,him2,mul_le_mul_of_nonneg_right hz'.2.2.le (sq_nonneg (k:ℝ)),hk']
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
        (hn.trans hvpos.le))).trans (by norm_num)
  · have hv' : atomScore k v.1.1 ≤ H := hmax v (Finset.mem_univ _)
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hv' (le_refl (atomScore k w.1.1)))
      (Nat.cast_nonneg (α := ℝ) k)) (Finset.mem_filter.mp hw).2

#print axioms success_charged

/-- No packing loss. Each successful scale can be charged to a distinct
retained zero, even though the stride is chosen separately at each scale. -/
theorem short_success_count {T b : ℝ} {ρ : ℂ} (hb : 0 ≤ b) (hz : ρ ∈ cutoff T)
    (hρ : b < ρ.re-1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ k ∈ S, X ≤ k ∧ k < 2*X ∧ ShortSuccess b k) →
      S.card ≤ (retained (2*X) (1/2+b)).card := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.1 (success_charged hb hz hρ)
  filter_upwards [eventually_ge_atTop K,eventually_gt_atTop (0:ℕ)] with X hX hpos S hS
  have hc (i : ↥S) : ∃ z : ℂ, LeadingAt i.val z ∧ 1/2+b ≤ z.re :=
    hK i.val (hX.trans (hS i i.property).1) (hS i i.property).2.2
  choose z hz' using hc
  have hm (i : ↥S) : z i ∈ cutoff (2*((2*X:ℕ):ℝ)) := by
    have hr : (i.val:ℝ) ≤ ((2*X:ℕ):ℝ) := Nat.cast_le.mpr (hS i i.property).2.1.le
    exact ActualZeroCoshMass.cutoff_subset_of_le (by linarith :
      2*(i.val:ℝ) ≤ 2*((2*X:ℕ):ℝ)) (hz' i).1.1
  let f : ↥S → ↥(retained (2*X) (1/2+b)) := fun i =>
    ⟨⟨⟨z i,hm i⟩,⟨0,multiplicity_pos (hm i)⟩⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(hz' i).2⟩⟩
  have hi : Function.Injective f := by
    intro i j he
    have he' : z i = z j := congrArg (fun v : ↥(retained (2*X) (1/2+b)) =>
      v.val.1.1) he
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact ((hz' i).1.unique (hpos.trans_le (hS i i.property).1) h
        (he'.symm ▸ (hz' j).1)).elim
    · exact Subtype.ext h
    · exact ((hz' j).1.unique (hpos.trans_le (hS j j.property).1) h
        (he' ▸ (hz' i).1)).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

#print axioms short_success_count

end RiemannResearch.Analysis.GaussianPrimePowerTest
