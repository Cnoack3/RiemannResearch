import RiemannResearch.Analysis.MontgomeryLocalPrimeRanks
import RiemannResearch.Analysis.MicroscopicRankReserve
import RiemannResearch.Analysis.MicroscopicGapDeficitBounds
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.SineDilationLower
import Mathlib.Tactic

/-!
# A region of the local prime comparison with no arithmetic hypothesis

The normalized collision mass only needs to be bounded. The constant
is supplied by the unconditional microscopic second moment. At every
fixed width and cutoff the full signed centering term is retained.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicRankCover MicroscopicSelbergPrimeTrace

theorem localRankScore_add_reserve {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) (c : ℝ) :
    localRankScore T r J + rankReserve T r J c =
      c * unfoldedWindowMean T r - sineDilation r +
        r*(max (-cesaroSignedTrace T r) 0 - (normalizedOrdinateCollision T-1)/2) := by
  unfold localRankScore
  linarith only [rankDilation_add_reserve ht hr J c]

theorem localRankScore_le {K r c : ℝ} {J : ℕ} (hk : GapBounds K) (hr : 0 < r)
    (hc : ProfileCap J c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, localRankScore T r J + rankReserve T r J c ≤
      c*r - sineDilation r + r*(K/2+3/2) + ε ∧
      localRankScore T r J ≤ c*r - sineDilation r + r*(K/2+3/2) + ε := by
  have h1 := (unfoldedWindowMean_tendsto r).const_mul c
  have h2 := (cesaroSignedTrace_add_gapDeficit_fixed hr).const_mul r
  rw [mul_zero] at h2
  filter_upwards [hk.2 r hr,eventually_gt_atTop (1:ℝ),
    h1.eventually_le_const (show c*r < c*r + ε/2 by linarith),
    h2.eventually_const_lt (neg_neg_of_pos (half_pos he))] with T hb ht ha hz
  have hu : r*max (-cesaroSignedTrace T r) 0 ≤
      r*(normalizedOrdinateCollision T+1) + ε/2 := by
    rcases le_total 0 (-cesaroSignedTrace T r) with h|h
    · rw [max_eq_left h]
      linarith only [hz,mul_le_mul_of_nonneg_left hb.2.2.1 hr.le]
    rw [max_eq_right h,mul_zero]
    have := hb.1
    positivity
  have hw : localRankScore T r J + rankReserve T r J c ≤
      c*r - sineDilation r + r*(K/2+3/2) + ε := by
    rw [localRankScore_add_reserve ht hr.le]
    linarith only [ha,hu,mul_le_mul_of_nonneg_left hb.2.1 hr.le]
  exact ⟨hw,(le_add_of_nonneg_right (rankReserve_nonneg (by linarith : 0 ≤ T) r hc)).trans hw⟩

theorem localRankUpper_of_profile {K r c : ℝ} {J : ℕ} (hk : GapBounds K) (hr : 0 < r)
    (hc : ProfileCap J c) (hw : c + K / 2 + 7 / 4 ≤ 5 / 2 * r)
    (hm : 3 / 4 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, localRankScore T r J ≤ ε := by
  filter_upwards [localRankScore_le hk hr hc he] with T h
  exact h.2.trans (by linarith only [sineDilation_lower_quarter hm,
    mul_le_mul_of_nonneg_right hw hr.le])

theorem rootCap_le {J : ℕ} (hJ : 0 < J) :
    rootCap J ≤ (4-Real.sqrt 6)*(J:ℝ)+1 := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hs : Real.sqrt 6 ≤ 5/2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h : Real.sqrt 6 * (J:ℝ) + 1 ≤ Real.sqrt (6*(J:ℝ)*(J+1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [add_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    linarith only [hj,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) J)]
  unfold rootCap
  linarith only [h]

/-- One additive constant works for every fixed width and positive
index cutoff. The height threshold may depend on them. -/
theorem localRankUpper_wide :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → ∀ J : ℕ, 0 < J →
      (4-Real.sqrt 6)*(J:ℝ) + B ≤ 5/2*r →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, localRankScore T r J ≤ ε := by
  obtain ⟨K,hk⟩ := gapBounds_exist
  have h0 := hk.1
  refine ⟨K/2+11/4,by positivity,?_⟩
  intro r hr J hJ hw ε he
  have hs : 0 ≤ 4 - Real.sqrt 6 := by
    rw [sub_nonneg,Real.sqrt_le_iff]
    norm_num
  have hp := mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) J)
  exact localRankUpper_of_profile hk hr (root_profileCap hJ)
    (by linarith only [hw,rootCap_le hJ]) (by linarith only [hp,h0,hw]) he

/-- Only the widths below the exact profile comparison are needed. -/
def InteriorPrimeRanks (K : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ J : ℕ, 0 < J →
    (∀ c : ℝ, ProfileCap J c → sineDilation q < c*(q:ℝ) + q*(K/2+3/2)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, localRankScore T q J ≤ ε

theorem positiveGapPCC_iff_interiorPrimeRanks {K : ℝ} (hk : GapBounds K) :
    PositiveGapPCC ↔ InteriorPrimeRanks K := by
  rw [positiveGapPCC_iff_localRankUpper]
  constructor
  · exact fun h q hq J hJ _ => h q hq J hJ
  intro h q hq J hJ ε he
  by_cases hh : ∀ c : ℝ, ProfileCap J c → sineDilation q < c*(q:ℝ) + q*(K/2+3/2)
  · exact h q hq J hJ hh ε he
  push Not at hh
  obtain ⟨c,hc,hw⟩ := hh
  filter_upwards [localRankScore_le hk (by exact_mod_cast hq : (0:ℝ) < q) hc he] with T hT
  exact hT.2.trans (by linarith only [hw])

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.localRankUpper_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localRankUpper_wide
/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_interiorPrimeRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_interiorPrimeRanks

end RiemannResearch.Analysis.MontgomeryPrimeTrace
