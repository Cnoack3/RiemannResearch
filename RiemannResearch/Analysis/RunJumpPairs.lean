/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Off-diagonal agreement of prime jump tests

Each pair contributes one for agreement and minus one for disagreement.
The finite square identity retains the diagonal. The criterion uses only
distinct positions and permits either direction of bias on each slope.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def jumpSign (j k : ℕ) (d : ℝ) (r : ℕ) : ℝ :=
  1 - 2 * jumpFlag (testValuation j k) d r

/-- Each pair of distinct positions occurs exactly once. -/
def jumpPairs (j k : ℕ) (d : ℝ) (a N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ r ∈ Finset.range t,
    jumpSign j k d (a+r) * jumpSign j k d (a+t)

theorem jumpSign_sum (j k : ℕ) (d : ℝ) (a N : ℕ) :
    (∑ r ∈ Finset.range N, jumpSign j k d (a+r)) =
      (N:ℝ) - 2 * jumpCount j k d a N := by
  unfold jumpSign jumpCount
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem jumpPairs_identity (j k : ℕ) (d : ℝ) (a N : ℕ) :
    2 * jumpPairs j k d a N + N = ((N:ℝ) - 2 * jumpCount j k d a N)^2 := by
  rw [← jumpSign_sum]
  unfold jumpPairs
  induction N with
  | zero => simp
  | succ n ih =>
    have hs : jumpSign j k d (a+n)^2 = 1 := by
      unfold jumpSign jumpFlag
      split <;> norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ
      (fun r => jumpSign j k d (a+r)), ← Finset.sum_mul, Nat.cast_succ]
    nlinarith only [ih, hs]

/-- A pointwise lower bound valid without restrictions on the slope or threshold. -/
theorem jumpPairs_floor (j k : ℕ) (d : ℝ) (a N : ℕ) :
    -(N:ℝ) ≤ 2 * jumpPairs j k d a N := by
  linarith only [jumpPairs_identity j k d a N,
    sq_nonneg ((N:ℝ) - 2 * jumpCount j k d a N)]

private theorem signed_count_bound (j k : ℕ) (d : ℝ) (a N : ℕ) :
    |(N:ℝ) - 2 * jumpCount j k d a N| ≤ N := by
  rw [← jumpSign_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (r : ℕ) : |jumpSign j k d (a+r)| = 1 := by
    unfold jumpSign jumpFlag
    split <;> norm_num
  simp only [hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, le_refl]

/-- Only the positive part of each off-diagonal surplus needs to be charged. -/
theorem jumpPairs_positive_le (j k : ℕ) (d : ℝ) (a N : ℕ) :
    max (jumpPairs j k d a N) 0 ≤ N * |jumpCount j k d a N - (1/2)*N| := by
  refine max_le ?_ (by positivity)
  have h := signed_count_bound j k d a N
  rw [show (N:ℝ) - 2 * jumpCount j k d a N =
    (-2) * (jumpCount j k d a N - (1/2)*N) by ring,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hm := mul_le_mul_of_nonneg_right h
    (abs_nonneg (jumpCount j k d a N - (1/2)*N))
  nlinarith only [hm, sq_abs (jumpCount j k d a N - (1/2)*N),
    jumpPairs_identity j k d a N, Nat.cast_nonneg (α := ℝ) N]

private theorem pair_error (j k : ℕ) (d : ℝ) (a N : ℕ) :
    |2 * jumpPairs j k d a N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2| ≤
      4 * N * |jumpCount j k d a N - jumpLevel d * N| := by
  have h₁ := signed_count_bound j k d a N
  have h₂ : |(N:ℝ) - 2 * (jumpLevel d * N)| ≤ N := by
    unfold jumpLevel
    split <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [jumpPairs_identity, sq_sub_sq,
    show (N:ℝ) - 2 * jumpCount j k d a N - (N - 2 * (jumpLevel d * N)) =
      (-2) * (jumpCount j k d a N - jumpLevel d * N) by ring,
    abs_mul, abs_mul (-2:ℝ), abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

/-- Total absolute error across slopes, uniform in window starts.
The window length can depend on M and the progression choices. -/
theorem jumpPairs_band_law {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      (∑ j ∈ Finset.Icc M (M ^ 2),
        |2 * jumpPairs j (k j) d (a j) N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2|)
          ≤ ε * M * (N:ℝ)^2 := by
  filter_upwards [jump_band_law hd (show 0 < ε/4 by positivity)] with M hm
  intro k
  filter_upwards [hm k] with N hn
  intro a
  calc
    _ ≤ 4 * N * bandError M k d (jumpLevel d) a N := by
      unfold bandError
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => pair_error j (k j) d (a j) N
    _ ≤ 4 * N * (ε/4 * M * N) := mul_le_mul_of_nonneg_left (hn a) (by positivity)
    _ = _ := by ring

def prefixPairs (M N : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M ^ 2), jumpPairs j 0 d 0 N

private theorem prefixPairs_error {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      |2 * prefixPairs M N d + ((Finset.Icc M (M ^ 2)).card:ℝ) * N -
        ((Finset.Icc M (M ^ 2)).card:ℝ) * ((N:ℝ) - 2 * (jumpLevel d * N))^2| ≤
        ε * M * (N:ℝ)^2 := by
  filter_upwards [jumpPairs_band_law hd he] with M hm
  filter_upwards [hm (fun _ => 0)] with N hn
  have h := (Finset.abs_sum_le_sum_abs
    (fun j => 2 * jumpPairs j 0 d 0 N + N - ((N:ℝ) - 2 * (jumpLevel d * N))^2)
    (Finset.Icc M (M ^ 2))).trans (hn (fun _ => 0))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  exact h

/-- Even a fixed positive multiple of M N² in off-diagonal agreement
surplus suffices, on unbounded bands with unbounded prefix lengths. -/
theorem prefixPairs_iff_strip {d η : ℝ} (hd : 0 ≤ d) (hη : 0 < η) :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      η * M * (N:ℝ)^2 ≤ prefixPairs M N d) ↔ maximalDisplacement ≤ d := by
  have ht := prefixPairs_error hd hη
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨M,hM,hm,hp⟩ := (h.and_eventually (ht.and (eventually_gt_atTop 0))).exists
    obtain ⟨N,hN,hn,hq⟩ := (hM.and_eventually (hm.and (eventually_gt_atTop 0))).exists
    rw [jumpLevel, if_pos hlt, abs_le] at hn
    have hp' : 0 < η * M * (N:ℝ)^2 := by positivity
    have hb : 0 ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) * N := by positivity
    linarith only [hp', hb, hN, hn.2]
  · intro h
    obtain ⟨K,hK⟩ := exists_nat_gt (6 * η)
    apply Eventually.frequently
    filter_upwards [ht,eventually_gt_atTop K] with M hm hM
    apply Eventually.frequently
    filter_upwards [hm,eventually_ge_atTop (2:ℕ)] with N hn hN
    rw [jumpLevel, if_neg (not_lt.mpr h), zero_mul, mul_zero, sub_zero, abs_le] at hn
    have hc : K*M ≤ (Finset.Icc M (M ^ 2)).card := by
      rw [Nat.card_Icc]
      have : (K+1)*M ≤ M^2 := by nlinarith
      rw [add_mul, one_mul] at this
      omega
    have hr : 6*η*M ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) := by
      exact (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg M)).trans
        (by exact_mod_cast hc)
    have hn' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hn'' : 2*(N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    linarith only [hn.1, mul_le_mul_of_nonneg_right hr (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left hn'' (Nat.cast_nonneg (α := ℝ) (Finset.Icc M (M ^ 2)).card)]

theorem prefixPairs_iff_RH {η : ℝ} (hη : 0 < η) :
    (∃ᶠ M : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      η * M * (N:ℝ)^2 ≤ prefixPairs M N 0) ↔ RiemannHypothesis := by
  exact (prefixPairs_iff_strip le_rfl hη).trans
    ⟨fun h => maximalDisplacement_eq_zero_iff_RH.mp
      (le_antisymm h maximalDisplacement_nonneg),
      fun h => (maximalDisplacement_eq_zero_iff_RH.mpr h).le⟩

/-- Discard rows with a negative agreement surplus after observing the windows. -/
def positivePairs (M : ℕ) (k : ℕ → ℕ) (d : ℝ) (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M ^ 2), max (jumpPairs j (k j) d (a j) N) 0

theorem positivePairs_power {d b t : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hb : b < maximalDisplacement) (hu : b < 1/2)
    (ht : 3*(1/2-b)/(3/2-b) < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ → ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
      positivePairs M k d a N ≤ ε * (M:ℝ)^t * (N:ℝ)^2 := by
  have ht' : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < t := by
    rw [show 1 - (1/2 + b) = 1/2-b by ring, show 2 - (1/2 + b) = 3/2-b by ring]
    exact ht
  have hc := bandError_half hd hdb hb hu ht' (show 0 < ε / (2:ℝ)^t by positivity)
  filter_upwards [hc] with M hm
  intro k
  filter_upwards [hm k] with N hn
  intro a
  calc
    _ ≤ N * bandError M k d (1/2) a N := by
      unfold positivePairs bandError
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => jumpPairs_positive_le j (k j) d (a j) N
    _ ≤ N * (ε / (2:ℝ)^t * (2 * (M:ℝ))^t * N) :=
      mul_le_mul_of_nonneg_left (hn a) (Nat.cast_nonneg N)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg M),
        ← mul_assoc (ε / (2:ℝ)^t), div_mul_cancel₀ _ (by positivity : (2:ℝ)^t ≠ 0)]
      ring

/-- Progressions may depend on the band. Starts may also depend on the length. -/
def PairSurplus (d : ℝ) (F : ℕ → ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∃ k : ℕ → ℕ, ∃ᶠ N : ℕ in atTop, ∃ a : ℕ → ℕ,
    F M * (N:ℝ)^2 ≤ positivePairs M k d a N

/-- A surplus of order M^(s-o(1)) forces an explicit strip. -/
theorem pairSurplus_strip {d s : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2)
    (hs : 0 < s) (hs' : s ≤ 1)
    {F : ℕ → ℝ} (hg : ∀ t : ℝ, t < s → ∀ᶠ M : ℕ in atTop, (M:ℝ)^t ≤ F M)
    (h : PairSurplus d F) :
    maximalDisplacement ≤ max d (3*(1-s)/(2*(3-s))) := by
  by_contra! hx
  have hq : 3*(1-s)/(2*(3-s)) < 1/2 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2*(3-s))]
    linarith
  obtain ⟨b,hl,hb⟩ := exists_between (lt_min hx (max_lt_iff.mpr ⟨hd',hq⟩))
  obtain ⟨hdb,hl'⟩ := max_lt_iff.mp hl
  obtain ⟨hb',hu⟩ := lt_min_iff.mp hb
  have hlt : 3*(1/2-b)/(3/2-b) < s := by
    rw [div_lt_iff₀ (by linarith : 0 < 3/2-b)]
    rw [div_lt_iff₀ (by linarith : 0 < 2*(3-s))] at hl'
    linarith only [hl']
  obtain ⟨t,ht,ht'⟩ := exists_between hlt
  have hc := positivePairs_power hd hdb hb' hu ht (by norm_num : (0:ℝ) < 1/2)
  unfold PairSurplus at h
  obtain ⟨M,⟨k,hk⟩,hm,hg',hp⟩ :=
    (h.and_eventually (hc.and ((hg t ht').and (eventually_gt_atTop 0)))).exists
  obtain ⟨N,⟨a,ha⟩,hn,hN⟩ :=
    (hk.and_eventually ((hm k).and (eventually_gt_atTop 0))).exists
  have hz : 0 < (M:ℝ)^t * (N:ℝ)^2 := by positivity
  linarith only [hz,ha,hn a,mul_le_mul_of_nonneg_right hg' (sq_nonneg (N:ℝ))]

theorem pairSurplus_of_strip {d : ℝ} (hd : 0 ≤ d) (h : maximalDisplacement ≤ d)
    {F : ℕ → ℝ} (hf : ∀ᶠ M : ℕ in atTop, F M ≤ M) : PairSurplus d F := by
  have ht := (prefixPairs_iff_strip hd (by norm_num : (0:ℝ) < 1)).mpr h
  unfold PairSurplus
  refine (ht.and_eventually hf).mono ?_
  rintro M ⟨hm,hf'⟩
  refine ⟨fun _ => 0, hm.mono ?_⟩
  intro N hn
  rw [one_mul] at hn
  refine ⟨fun _ => 0, (mul_le_mul_of_nonneg_right hf' (sq_nonneg (N:ℝ))).trans
    (hn.trans ?_)⟩
  unfold prefixPairs positivePairs
  exact Finset.sum_le_sum fun j _ => le_max_left _ _

private theorem log_power_lower (p : ℝ) {s t : ℝ} (ht : t < s) :
    ∀ᶠ M : ℕ in atTop, (M:ℝ)^t ≤ (M:ℝ)^s / (Real.log M)^p := by
  have hc : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_rpow_atTop p (sub_pos.mpr ht)).tendsto_div_nhds_zero.comp hc
  filter_upwards [hl.eventually_lt_const zero_lt_one, eventually_gt_atTop (1:ℕ)] with M h hM
  have h₁ : (1:ℝ) < M := by exact_mod_cast hM
  have hm : (0:ℝ) < M := zero_lt_one.trans h₁
  have hp := Real.log_pos h₁
  change (Real.log M)^p / (M:ℝ)^(s-t) < 1 at h
  rw [div_lt_iff₀ (by positivity : 0 < (M:ℝ)^(s-t)), one_mul,
    Real.rpow_sub hm, lt_div_iff₀ (by positivity : 0 < (M:ℝ)^t)] at h
  rw [le_div_iff₀ (by positivity : 0 < (Real.log M)^p), mul_comm]
  exact h.le

/-- At the density exponent an arbitrary fixed logarithmic loss is harmless. -/
theorem logPairSurplus_iff_strip {d p : ℝ} (hd : 0 ≤ d) (hu : d < 1/2) (hp : 0 ≤ p) :
    PairSurplus d (fun M => (M:ℝ)^(3*(1/2-d)/(3/2-d)) / (Real.log M)^p) ↔
      maximalDisplacement ≤ d := by
  let s : ℝ := 3*(1/2-d)/(3/2-d)
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have hs' : s ≤ 1 := by
    unfold s
    rw [div_le_iff₀ (by linarith : 0 < 3/2-d)]
    linarith
  constructor
  · intro h
    have hx := pairSurplus_strip hd hu hs hs' (fun _ ht => log_power_lower p ht) h
    have he : 3*(1-s)/(2*(3-s)) ≤ d := by
      have hse : s*(3/2-d) = 3*(1/2-d) := div_mul_cancel₀ _ (by linarith : 3/2-d ≠ 0)
      rw [div_le_iff₀ (by linarith : 0 < 2*(3-s))]
      linarith only [hse]
    exact hx.trans (max_le le_rfl he)
  · intro h
    apply pairSurplus_of_strip hd h
    have hc : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [(Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℕ)] with M hl hm
    have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
    change (1:ℝ) ≤ Real.log M at hl
    have hb : (M:ℝ)^s ≤ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm' hs'
    exact (div_le_self (by positivity : 0 ≤ (M:ℝ)^s) (Real.one_le_rpow hl hp)).trans hb

theorem logPairSurplus_iff_RH {p : ℝ} (hp : 0 ≤ p) :
    PairSurplus 0 (fun M => (M:ℝ) / (Real.log M)^p) ↔ RiemannHypothesis := by
  have h := logPairSurplus_iff_strip (d := 0) le_rfl (by norm_num) hp
  norm_num [Real.rpow_one] at h
  exact h.trans ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp
    (le_antisymm h' maximalDisplacement_nonneg),
    fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩

#print axioms positivePairs_power
#print axioms pairSurplus_strip
#print axioms logPairSurplus_iff_RH

#print axioms jumpPairs_identity
#print axioms jumpPairs_band_law
#print axioms prefixPairs_iff_RH

end RiemannResearch.Analysis.PrimeRuns
