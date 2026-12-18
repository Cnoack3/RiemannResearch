/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunAdaptiveHalf
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import RiemannResearch.Analysis.RunTwoPositions
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A two-sided frequency law for bands of ordinary prime jump counts

Below the displacement the frequency approaches one half on all but
a sparse set of slopes. At and above the displacement it approaches zero.
The sum of absolute errors is controlled before averaging over slopes.
The long-window limit is taken inside the band limit.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def jumpCount (j k : ℕ) (d : ℝ) (a N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, jumpFlag (testValuation j k) d (a+i)

def JumpFrequency (j k : ℕ) (d c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ,
    |jumpCount j k d a N - c*N| ≤ δ*N

private theorem count_bounds (j k : ℕ) (d : ℝ) (a N : ℕ) :
    0 ≤ jumpCount j k d a N ∧ jumpCount j k d a N ≤ N := by
  unfold jumpCount
  constructor
  · apply Finset.sum_nonneg
    intro i _
    unfold jumpFlag
    split <;> norm_num
  · calc
      _ ≤ ∑ _i ∈ Finset.range N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold jumpFlag
        split <;> norm_num
      _ = _ := by simp

/-- The boundary d = maximalDisplacement belongs to the zero branch. -/
theorem jumpFrequency_zero {j : ℕ} (hj : 4 ≤ j) (k : ℕ) {d : ℝ}
    (hd : maximalDisplacement ≤ d) : JumpFrequency j k d 0 := by
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  have hm : ∀ z ∈ modes j, rate j z < d := by
    intro z hz
    exact (rate_lt hj hz).trans_le
      ((le_abs_self _).trans ((displacement_le_maximal hz).trans hd))
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((rise_small_of_rates hv hs (maximalDisplacement_nonneg.trans hd) hm).eventually_lt_const
      zero_lt_one)
  intro δ hδ
  obtain ⟨K,hK⟩ := exists_nat_gt ((R:ℝ)/δ)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop R] with N hn hr
  intro a
  have he : jumpCount j k d a N = jumpCount j k d a R := by
    unfold jumpCount
    conv_lhs => rw [← Nat.add_sub_of_le hr,Finset.sum_range_add]
    suffices (∑ i ∈ Finset.range (N-R),
        jumpFlag (testValuation j k) d (a+(R+i))) = 0 by rw [this,add_zero]
    apply Finset.sum_eq_zero
    intro i _
    have h := hR (a+(R+i)) (by omega)
    rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at h
    rw [jumpFlag,if_neg (not_lt.mpr h.le)]
  obtain ⟨hl,hu⟩ := count_bounds j k d a R
  rw [zero_mul,sub_zero,he,abs_of_nonneg hl,mul_comm δ]
  exact hu.trans ((div_lt_iff₀ hδ).mp (hK.trans_le (Nat.cast_le.mpr hn))).le

/-- One exceptional set for every nonnegative exponent below the slope
rate and every progression index. -/
def jumpOutlier (j : ℕ) : Prop :=
  ∃ k : ℕ, ∃ d : ℝ, 0 ≤ d ∧ d < slopeRate j ∧ ¬ JumpFrequency j k d (1/2)

private theorem outlier_step {j i : ℕ} (hj : 4 ≤ j) (h : jumpOutlier j) (hi : j < i)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader i z) : rationalStep j z := by
  obtain ⟨k,b,hb,hp,hw⟩ := h
  obtain ⟨u,hu⟩ := slopeRate_attained (hb.trans_lt hp)
  obtain ⟨hu,heu⟩ := Finset.mem_filter.mp hu
  have hrate := hp.trans_le (heu.symm.le.trans (hz.2.1 u hu))
  have hsingle : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => first_unique (by omega) hi hz hz' h.1 h.2, by
      rintro rfl
      exact ⟨hz.1,rfl⟩⟩
  refine ⟨k,fun hrot => hw ?_⟩
  intro δ hδ
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨K,hK⟩ := half_rise_density hv hs hz hsingle hrot hb hrate
    (show 1/2-δ < 1/2 by linarith)
  filter_upwards [eventually_ge_atTop K] with N hn
  intro a
  obtain ⟨hl,hr⟩ := hK N hn a
  unfold jumpCount
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

open scoped Classical in
theorem jumpOutlier_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1 / 2) (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => (((Finset.Icc M (M ^ 2)).filter jumpOutlier).card : ℝ) /
      (2 * (M : ℝ)) ^ s) atTop (𝓝 0) :=
  aliasBand_power_zero (P := jumpOutlier) outlier_step hb hd hu hq

def bandError (M : ℕ) (k : ℕ → ℕ) (d c : ℝ) (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M ^ 2), |jumpCount j (k j) d (a j) N - c*N|

open scoped Classical in
private theorem band_bound {M : ℕ} {P : ℕ → Prop} {d c B : ℝ}
    (h₀ : 0 ≤ c) (h₁ : c ≤ 1)
    (hc : (((Finset.Icc M (M ^ 2)).filter P).card:ℝ) < B)
    (h : ∀ j ∈ Finset.Icc M (M ^ 2), ¬P j → ∀ k, JumpFrequency j k d c)
    (k : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ, bandError M k d c a N ≤ B*N := by
  classical
  let F := Finset.Icc M (M ^ 2)
  let E := F.filter P
  let δ := (B - E.card) / ((F.card:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hc) (by positivity)
  have hs : (F.card:ℝ)*δ + E.card ≤ B := by
    have he : δ * ((F.card:ℝ)+1) = B - E.card := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  have spec (j : ℕ) (hj : j ∈ F) : ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ a : ℕ,
      |jumpCount j (k j) d a N - c*N| ≤ (δ + if P j then 1 else 0)*N := by
    by_cases hp : P j
    · refine ⟨0,fun N _ a => ?_⟩
      rw [if_pos hp,abs_le]
      obtain ⟨hl,hu⟩ := count_bounds j (k j) d a N
      have hn := Nat.cast_nonneg (α := ℝ) N
      constructor <;> linarith only [hl,hu,mul_nonneg h₀ hn,
        mul_le_mul_of_nonneg_right h₁ hn,mul_nonneg hδ.le hn]
    · rw [if_neg hp,add_zero]
      exact eventually_atTop.mp (h j hj hp (k j) δ hδ)
  choose! K hK using spec
  filter_upwards [eventually_ge_atTop (F.sup K)] with N hn
  intro a
  calc
    _ ≤ ∑ j ∈ F, (δ + if P j then 1 else 0)*(N:ℝ) :=
      Finset.sum_le_sum fun j hj => hK j hj N ((Finset.le_sup hj).trans hn) (a j)
    _ = ((F.card:ℝ)*δ + E.card)*N := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_filter,
        Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

/-- Quantitative inner-window limit, uniform over every vector of starts. -/
theorem bandError_half {d b s : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hb : b < maximalDisplacement) (hu : b < 1 / 2)
    (hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      bandError M k d (1/2) a N ≤ ε * (2 * (M : ℝ)) ^ s * N := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (slopeRate_tendsto.eventually_const_lt (hdb.trans hb))
  have ht := jumpOutlier_power_zero (hd.trans hdb.le) hb hu hq
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop (0:ℕ),
    ht.eventually_lt_const he] with M ha hm hc
  have hp : 0 < (2*(M:ℝ))^s := by positivity
  intro k
  refine band_bound (P := jumpOutlier) (by norm_num) (by norm_num)
    ((div_lt_iff₀ hp).mp hc) ?_ k
  intro j hj hn l δ hδ
  exact (show JumpFrequency j l d (1/2) from
    Classical.byContradiction fun h => hn ⟨l,d,hd,hA j (ha.trans (Finset.mem_Icc.mp hj).1),h⟩) δ hδ

def jumpLevel (d : ℝ) : ℝ := if d < maximalDisplacement then 1/2 else 0

/-- Across about M² slopes even the total absolute error is o(M)
after dividing out the window length. -/
theorem jump_band_law {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      bandError M k d (jumpLevel d) a N ≤ ε * M * N := by
  classical
  unfold jumpLevel
  split
  next h =>
    have hD : maximalDisplacement ≤ 1/2 := by
      refine csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩) ?_
      rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
      · norm_num
      · obtain ⟨⟨_,h₀,h₁⟩,_,_⟩ := mem_cutoff.mp hρ
        rw [abs_le]
        constructor <;> linarith
    obtain ⟨b,hb,hb'⟩ := exists_between h
    have hu := hb'.trans_le hD
    have hq : 3 * (1 - (1/2+b)) / (2 - (1/2+b)) < 1 := by
      rw [div_lt_iff₀ (by linarith : 0 < 2 - (1/2+b))]
      linarith
    have ht := bandError_half hd hb hb' hu hq (show 0 < ε/2 by positivity)
    filter_upwards [ht] with M hm
    intro k
    filter_upwards [hm k] with N hn
    intro a
    apply (hn a).trans_eq
    rw [Real.rpow_one]
    ring
  next h =>
    filter_upwards [eventually_ge_atTop (4:ℕ)] with M hm
    intro k
    refine band_bound (P := fun _ => False) le_rfl (by norm_num) ?_ ?_ k
    · have hpos : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
      simpa using (show 0 < ε*(M:ℝ) by positivity)
    · intro j hj _ l
      exact jumpFrequency_zero (hm.trans (Finset.mem_Icc.mp hj).1) l (le_of_not_gt h)

/-- Unconditional upper bound on the aggregate positive excess over half. -/
theorem jump_band_upper {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      (∑ j ∈ Finset.Icc M (M ^ 2),
        max (jumpCount j (k j) d (a j) N - (1/2)*N) 0) ≤ ε * M * N := by
  filter_upwards [jump_band_law hd he] with M hm
  intro k
  filter_upwards [hm k] with N hn
  intro a
  refine le_trans ?_ (hn a)
  apply Finset.sum_le_sum
  intro j _
  have hl : jumpLevel d ≤ 1/2 := by unfold jumpLevel; split <;> norm_num
  exact max_le ((sub_le_sub_left (mul_le_mul_of_nonneg_right hl
    (Nat.cast_nonneg N)) _).trans (le_abs_self _)) (abs_nonneg _)

def prefixJumps (M N : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M ^ 2), jumpCount j 0 d 0 N

private theorem prefix_error (M N : ℕ) (d c : ℝ) :
    |prefixJumps M N d - ((Finset.Icc M (M ^ 2)).card:ℝ)*(c*N)| ≤
      bandError M (fun _ => 0) d c (fun _ => 0) N := by
  unfold prefixJumps bandError
  have h := Finset.abs_sum_le_sum_abs
    (fun j => jumpCount j 0 d 0 N - c*N) (Finset.Icc M (M ^ 2))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  exact h

/-- A fixed progression, common prefix, no adjustable weights. -/
theorem prefixJumps_iff_strip {d : ℝ} (hd : 0 ≤ d) :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      prefixJumps M N d + (M:ℝ)*N ≤ ((Finset.Icc M (M ^ 2)).card:ℝ)*((1/2)*N)) ↔
      maximalDisplacement ≤ d := by
  have ht := jump_band_law hd (by norm_num : (0:ℝ) < 1/2)
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨M,hM,hm,hp⟩ := (h.and_eventually (ht.and (eventually_gt_atTop 0))).exists
    obtain ⟨N,hN,hn,hq⟩ :=
      (hM.and_eventually ((hm (fun _ => 0)).and (eventually_gt_atTop 0))).exists
    have hx := (prefix_error M N d (jumpLevel d)).trans (hn (fun _ => 0))
    rw [jumpLevel,if_pos hlt,abs_le] at hx
    have hpos : 0 < (M:ℝ)*N := by positivity
    linarith only [hpos,hN,hx.1]
  · intro h
    apply Eventually.frequently
    filter_upwards [ht,eventually_ge_atTop (4:ℕ)] with M hm h4
    apply Eventually.frequently
    filter_upwards [hm (fun _ => 0)] with N hn
    have hx := (prefix_error M N d (jumpLevel d)).trans (hn (fun _ => 0))
    rw [jumpLevel,if_neg (not_lt.mpr h),zero_mul,mul_zero,sub_zero] at hx
    have hc : 3*M ≤ (Finset.Icc M (M ^ 2)).card := by
      rw [Nat.card_Icc]
      have : 4*M ≤ M ^ 2 := by nlinarith
      omega
    have hr : 3*(M:ℝ) ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) := by exact_mod_cast hc
    linarith only [(le_abs_self _).trans hx,mul_le_mul_of_nonneg_right hr
      (Nat.cast_nonneg (α := ℝ) N)]

theorem prefixJumps_iff_RH :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      prefixJumps M N 0 + (M:ℝ)*N ≤ ((Finset.Icc M (M ^ 2)).card:ℝ)*((1/2)*N)) ↔
      RiemannHypothesis := by
  exact (prefixJumps_iff_strip le_rfl).trans
    ⟨fun h => maximalDisplacement_eq_zero_iff_RH.mp
      (le_antisymm h maximalDisplacement_nonneg),
      fun h => (maximalDisplacement_eq_zero_iff_RH.mpr h).le⟩

#print axioms jumpOutlier_power_zero
#print axioms jump_band_law
#print axioms jump_band_upper
#print axioms prefixJumps_iff_RH

end RiemannResearch.Analysis.PrimeRuns
