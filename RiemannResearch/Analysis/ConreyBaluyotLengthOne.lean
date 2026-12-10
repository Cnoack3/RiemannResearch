/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The far strip for a length-one Conrey–Baluyot mollifier

Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), Chapter 3,
Theorems 1.2.1–2 and §3.6, proves the estimates for fixed length exponent
below 4/7. The result below is a conditional extension of the near-line
assembly. The actual length-one dyadic moment is an explicit hypothesis.
<https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320>

The far-strip input for c = 4/5 follows analytically from BGSTB, §6 (6.5),
<https://arxiv.org/html/2306.04799v1#S6.E5>.
-/

noncomputable section
open Filter Set

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- The length-one dyadic moment pays for a compact near-line strip.
At its endpoint b the complementary one-log count is exactly the remaining
condition for slope two, including both endpoints and multiplicities. -/
theorem length_one_moment_far_strip_iff {ε : ℝ} (hε : 0 ≤ ε)
    (hm : UniformDyadicMollifiedMoment 1 ε) :
    ∃ b ∈ Ioo (1 / 2 : ℝ) (3 / 4),
      UniformSelbergDensity 2 ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T := by
  obtain ⟨η, hη, hη', D, H, hD, hH, hw⟩ := hm.compact_dyadic zero_lt_one le_rfl hε
  let b := 1 / 2 + η
  have hb : b ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
    dsimp only [b, mem_Ioo]
    constructor <;> linarith only [hη, hη']
  have hexp (σ : ℝ) : 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) := by ring
  refine ⟨b, hb, ?_⟩
  constructor
  · rintro ⟨C, U, hC, _, hd⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop U] with T hUT
    intro σ hσ
    simpa only [hexp] using hd T hUT σ ⟨hb.1.le.trans hσ.1, hσ.2⟩
  · rintro ⟨F, _, hf⟩
    obtain ⟨B, hB, hl⟩ := compact_oneLog_of_compact_dyadic (b := b)
      (by linarith only [hb.2]) (hwindow := ⟨D, H, hD, hH, by
        intro T hT σ hσ
        simpa only [mul_one, hexp] using hw T (by linarith only [hT, hH]) σ hσ⟩)
    have he : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T (max B F) 2 := by
      filter_upwards [hl, hf, eventually_gt_atTop (1 : ℝ)] with T hlow hfar hT
      intro σ hσ
      rw [hexp]
      have enlarge {C : ℝ} (hC : C ≤ max B F) :
          C * T ^ (2 * (1 - σ)) * Real.log T ≤ max B F * T ^ (2 * (1 - σ)) * Real.log T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
          (Real.rpow_nonneg (zero_lt_one.trans hT).le _)) (Real.log_pos hT).le
      rcases le_total σ b with hlo | hhi
      · exact (hlow _ ⟨hσ.1, hlo⟩).trans (enlarge (le_max_left _ _))
      · exact (hfar _ ⟨hhi, hσ.2⟩).trans (enlarge (le_max_right _ _))
    obtain ⟨U, hU⟩ := eventually_atTop.1 he
    exact ⟨max B F, max 2 U, hB.trans (le_max_left _ _),
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
      fun T hT => hU T ((le_max_right _ _).trans hT)⟩

/-- Given a far-strip estimate starting at c, the length-one route needs
a one-log count only on the intervening closed strip. For example, BGSTB
(6.5) permits c = 4/5 on paper. Its far-strip statement remains an input. -/
theorem length_one_moment_middle_strip_iff {ε c : ℝ} (hε : 0 ≤ ε)
    (hm : UniformDyadicMollifiedMoment 1 ε) (hc : c ≤ 1)
    (htail : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc c 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) :
    ∃ b ∈ Ioo (1 / 2 : ℝ) (3 / 4),
      UniformSelbergDensity 2 ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b c,
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T := by
  obtain ⟨b, hb, hiff⟩ := length_one_moment_far_strip_iff hε hm
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨C, hC, hfar⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hfar] with T hT
    intro σ hσ
    exact hT σ ⟨hσ.1, hσ.2.trans hc⟩
  · rintro ⟨C, _, hmid⟩
    have hC' : 1 ≤ max C 1 := le_max_right _ _
    refine ⟨max C 1, zero_le_one.trans hC', ?_⟩
    filter_upwards [hmid, htail, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hmT hfT hT hL
    intro σ hσ
    have hp := Real.rpow_nonneg (zero_le_one.trans hT) (2 * (1 - σ))
    rcases le_total σ c with hlo | hhi
    · exact (hmT σ ⟨hσ.1, hlo⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) hp) (zero_le_one.trans hL))
    · apply (hfT σ ⟨hhi, hσ.2⟩).trans
      calc
        T ^ (2 * (1 - σ)) = (1 * T ^ (2 * (1 - σ))) * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hC' hp) hL zero_le_one
          (mul_nonneg (zero_le_one.trans hC') hp)

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.length_one_moment_middle_strip_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_one_moment_middle_strip_iff

end RiemannResearch.Analysis.ConreyBaluyot
