/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicSupportedBandBlocks
import RiemannResearch.Analysis.ActualSimonicSelbergQuarter
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualMovingDetectorOverlap
import RiemannResearch.Analysis.ActualMovingExcessGrid
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualSelbergDensityConventions
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.PrimeGapBandLocalization
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selberg exponents for consecutive dyadic anchors

Source: the user's consecutive-anchor question in RiemannResearch Proof and
Commit Review. The denominator counts occurrences in (T,2T], with all copies.
The width coordinate is w = δ log(2T). Constants precede T, k and w.

See Simonič, https://arxiv.org/abs/1910.08274, and Baluyot, *On the Zeros
of Riemann's Zeta-function*, Theorem 1.2.1,
https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320.
The literature counts remain explicit hypotheses. The estimates obtained
directly from Ingham below need no such hypothesis.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators Classical
namespace RiemannResearch.Analysis.DyadicSupportedAnchors
open ActualZeroOrdinate ActualInfinitePrimeTorus DyadicPrimeGapZeroMode
open PrimeCountingWindow

/-- A block consists of its start and the next k original occurrences. -/
def anchorBound (a C T : ℝ) (k : ℕ) (w : ℝ) : Prop :=
  loss T k (band T (w / Real.log (2*T))) ≤
    (k : ℝ) / ((ranks T).card : ℝ) + C * ((k : ℝ) + 1) * Real.exp (-a*w)

/-- A single constant and height for all block lengths and all allowed widths. -/
def AnchorExponent (a : ℝ) : Prop :=
  ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ k : ℕ,
    ∀ w ∈ Icc (0 : ℝ) (Real.log (2*T) / 2), anchorBound a C T k w

theorem anchorBound.mono {a b C D T w : ℝ} {k : ℕ} (h : anchorBound b C T k w)
    (hC : 0 ≤ C) (hCD : C ≤ D) (hab : a ≤ b) (hw : 0 ≤ w) :
    anchorBound a D T k w := by
  unfold anchorBound at *
  refine h.trans (add_le_add_right ?_ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hCD (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hw))
    (Real.exp_pos _).le (mul_nonneg (hC.trans hCD) (by positivity))

/-- The same witnesses work for every smaller slope. -/
theorem anchor_exponents_of_density {b : ℝ} (hb : UniformSelbergDensity b) :
    ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ k : ℕ,
      ∀ w ∈ Icc (0 : ℝ) (Real.log (2*T) / 2), ∀ a : ℝ, a ≤ b → anchorBound a C T k w := by
  obtain ⟨C, hC, h⟩ := selberg_block_loss hb
  obtain ⟨H, hH⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨max 1 C, H, le_max_left _ _, (hH H le_rfl).2, ?_⟩
  intro T hT k w hw a ha
  obtain ⟨ht, h1⟩ := hH T hT
  have hL : 0 < Real.log (2*T) := Real.log_pos (by linarith)
  have hδ : w / Real.log (2*T) ∈ Icc (0 : ℝ) (1/2) :=
    ⟨div_nonneg hw.1 hL.le, (div_le_iff₀ hL).mpr (by linarith [hw.2])⟩
  have h₀ := ht k _ hδ
  rw [show -b * Real.log (2*T) * (w / Real.log (2*T)) = -b*w by
    rw [mul_assoc, mul_div_cancel₀ _ hL.ne']] at h₀
  apply anchorBound.mono (b := b) (C := C) _ hC (le_max_right _ _) ha hw.1
  exact h₀.trans_eq (by ring)

theorem anchorExponent_of_density {a : ℝ} (ha : UniformSelbergDensity a) :
    AnchorExponent a := by
  obtain ⟨C, H, hC, hH, h⟩ := anchor_exponents_of_density ha
  exact ⟨C, H, hC, hH, fun T ht k w hw => h T ht k w hw a le_rfl⟩

/-- The near-line numerical estimate is an explicit input. -/
theorem selberg_quarter_anchors (h : SimonicDyadicSource) : AnchorExponent (1/4) :=
  anchorExponent_of_density (uniformSelbergDensity_quarter_of_simonic h)

/-- Jutila's open range in the strict-count convention. Each fixed slope
has its own count witnesses. The switch to inclusive counts is proved. -/
theorem jutila_anchors
    (source : ∀ a : ℝ, 0 < a → a < 1 → ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧
      ∀ T : ℝ, H ≤ T → ∀ σ ∈ Ioc (1/2 : ℝ) 1,
        rightStrictTail T (σ - 1/2) ≤ C * T ^ (1 - a * (σ - 1/2)) * Real.log T)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) : AnchorExponent a :=
  anchorExponent_of_density ((uniformSelbergDensity_iff_strict a).mpr (source a ha ha'))

/-- Baluyot's exponent is 2θ. The quantifier on b is outside the
witnesses, so there is no assertion of uniformity up to 8/7. -/
theorem baluyot_anchors [ZeroDensityLiterature.ConreyBaluyot2017]
    {b : ℝ} (hb : 0 < b) (hb' : b < 8/7) :
    ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ k : ℕ,
      ∀ w ∈ Icc (0 : ℝ) (Real.log (2*T) / 2), ∀ a : ℝ, a ≤ b → anchorBound a C T k w :=
  anchor_exponents_of_density (ZeroDensityLiterature.oneLogSlope hb hb')

/-- The exact single-anchor numerator is the count of *copies* in the open
horizontal tails of (T,2T]. A tie at the upper edge is retained in full. -/
theorem discarded_singleton_eq {T : ℝ} (hT : 1 < 2*T) (δ : ℝ) :
    (((ranks T).card - (retained T 0 (band T δ)).card : ℕ) : ℝ) =
      realSum (2*T) (fun ρ => if T < ρ.im ∧ δ < |ρ.re - 1/2| then 1 else 0) := by
  classical
  let U := 2*T
  let S := (Finset.univ : Finset (Copies U)).filter
    (fun c => T < c.1.val.im ∧ δ < |c.1.val.re - 1/2|)
  let f : Copies U → ℕ := fun c => ((orderedCopies U).symm c).val
  have hf : Function.Injective f := fun _ _ he => (orderedCopies U).symm.injective (Fin.ext he)
  have hL := Real.log_pos hT
  have hnonneg : 0 ≤ T := by linarith
  have he : ranks T \ retained T 0 (band T δ) = S.image f := by
    ext i
    constructor
    · intro hi
      obtain ⟨hir, hn⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hil, hih⟩ := (mem_ranks_iff hnonneg).mp hir
      have hb : i ∈ blockStarts T 0 := by simpa [blockStarts, ranks] using hir
      have htouch : i ∈ touchedStarts U 0 (Finset.univ \ band T δ) := by
        by_contra hc
        exact hn (Finset.mem_sdiff.mpr ⟨hb, hc⟩)
      obtain ⟨_, c, hc, s, hs, hsi⟩ := Finset.mem_filter.mp htouch
      have hfi : f c = i := by simpa [f, show s = 0 by omega] using hsi
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hfi⟩
      · rw [← hfi] at hih
        change T < cutoffOrdinate U ((orderedCopies U).symm c) at hih
        rw [← orderedCopy_ordinate, Equiv.apply_symm_apply] at hih
        exact hih
      · by_contra! hle
        exact (Finset.mem_sdiff.mp hc).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_le_mul_of_nonneg_left hle hL.le⟩)
    · intro hi
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, him, hre⟩ := Finset.mem_filter.mp hc
      have hr : f c ∈ ranks T := by
        apply (mem_ranks_iff hnonneg).mpr
        refine ⟨((orderedCopies U).symm c).isLt, ?_⟩
        change T < cutoffOrdinate U ((orderedCopies U).symm c)
        rw [← orderedCopy_ordinate, Equiv.apply_symm_apply]
        exact him
      refine Finset.mem_sdiff.mpr ⟨hr, ?_⟩
      intro hmem
      obtain ⟨hstart, hclean⟩ := Finset.mem_sdiff.mp hmem
      apply hclean
      have hlt := (Finset.mem_Ico.mp hstart).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, c,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, 0, by omega, by simp [f, U]⟩
      intro hc'
      exact (not_le_of_gt (mul_lt_mul_of_pos_left hre hL)) (Finset.mem_filter.mp hc').2
  rw [← Finset.card_sdiff_of_subset (retained_subset T 0 (band T δ)), he,
    Finset.card_image_of_injective _ hf, realSum_eq_copies]
  simp only [S, U, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- It suffices to control only single anchors on the open transition
interval. The one-unit shift allows β = σ in the inclusive count. -/
def SingleAnchorTransition (a : ℝ) : Prop :=
  ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T →
    ∀ w ∈ Icc (0 : ℝ) (Real.log (2*T) / 2),
      (4/3 - a) * (w+1) < 2 * Real.log (Real.log (2*T)) → anchorBound a C T 0 w

theorem AnchorExponent.single {a : ℝ} (h : AnchorExponent a) : SingleAnchorTransition a := by
  obtain ⟨C, H, hC, hH, h⟩ := h
  exact ⟨C, H, hC, hH, fun T ht w hw _ => h T ht 0 w hw⟩

private theorem inclusive_of_single {T a C σ w : ℝ} (hT : 1 < 2*T)
    (hw : w < (σ - 1/2) * Real.log (2*T)) (h : anchorBound a C T 0 w) :
    rightInclusiveWindow T (2*T) σ ≤
      C * Real.exp (-a*w) * ((ranks T).card : ℝ) := by
  let δ := w / Real.log (2*T)
  have hl := Real.log_pos hT
  have hδ : δ < σ - 1/2 := (div_lt_iff₀ hl).mpr hw
  have hc : rightInclusiveWindow T (2*T) σ ≤
      (((ranks T).card - (retained T 0 (band T δ)).card : ℕ) : ℝ) := by
    rw [discarded_singleton_eq hT]
    apply realSum_mono
    intro ρ _
    split_ifs with hm hm' hm'
    · exact le_rfl
    · exact (hm' ⟨hm.1, hδ.trans_le ((show σ - 1/2 ≤ ρ.re - 1/2 by linarith [hm.2]).trans
        (le_abs_self _))⟩).elim
    · norm_num
    · exact le_rfl
  apply hc.trans
  by_cases hD : (ranks T).card = 0
  · simp [hD]
  have hd : (0 : ℝ) < ((ranks T).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  apply (div_le_iff₀ hd).mp
  simpa only [anchorBound, loss, Nat.cast_zero, zero_div, zero_add, mul_one, δ] using h

theorem SingleAnchorTransition.density {a : ℝ} (h : SingleAnchorTransition a)
    (ha : 0 ≤ a) (ha' : a < 4/3) : UniformSelbergDensity a := by
  obtain ⟨C, H, hC, hH, h⟩ := h
  obtain ⟨D, hD, hcount⟩ := exists_count_le_height_log
  have hc : 0 < C := zero_lt_one.trans_le hC
  apply (uniformSelbergDensity_iff_dyadic_transition 1 ha ha').mpr
  refine ⟨C * Real.exp a * D, max H 9, by positivity, hH.trans_le (le_max_left _ _), ?_⟩
  intro U hU σ hs ho hgap
  have hU₉ : 9 ≤ U := by linarith [le_max_right H (9 : ℝ)]
  have hU₁ : 1 < U := by linarith
  have hL := Real.log_pos hU₁
  have hUH : H ≤ U / 2 := by linarith [le_max_left H (9 : ℝ)]
  have hu : 2 * (U/2) = U := by ring
  have hw : (σ-1/2) * Real.log U - 1 ∈ Icc (0 : ℝ) (Real.log U / 2) :=
    ⟨by linarith, by nlinarith [hs.2]⟩
  have hb := h (U/2) hUH ((σ-1/2) * Real.log U - 1)
  rw [hu] at hb
  have hbound := hb hw (by simpa using hgap)
  have hi := inclusive_of_single (T := U/2) (σ := σ) (a := a) (C := C)
    (w := (σ-1/2)*Real.log U - 1) (by rwa [hu]) (by rw [hu]; linarith) hbound
  rw [hu] at hi
  have hr : ((ranks (U/2)).card : ℝ) ≤ D * U * Real.log U := by
    apply le_trans _ (hcount U hU₉)
    simp only [ranks, Nat.card_Ico, hu]
    exact_mod_cast Nat.sub_le _ _
  calc
    _ ≤ _ := hi
    _ ≤ C * Real.exp (-a*((σ-1/2)*Real.log U-1)) * (D*U*Real.log U) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      rw [mul_assoc (C * Real.exp a * D), selberg_power_kernel_eq_exp U a σ (by linarith),
        show -a*((σ-1/2)*Real.log U-1) = a + (-(a*Real.log U)*(σ-1/2)) by ring,
        Real.exp_add]
      ring

/-- In particular this covers all three requested ranges. -/
theorem anchorExponent_iff_density {a : ℝ} (ha : 0 ≤ a) (ha' : a < 4/3) :
    AnchorExponent a ↔ UniformSelbergDensity a :=
  ⟨fun h => h.single.density ha ha', anchorExponent_of_density⟩

theorem anchorExponent_iff_single_transition {a : ℝ} (ha : 0 ≤ a) (ha' : a < 4/3) :
    AnchorExponent a ↔ SingleAnchorTransition a :=
  ⟨AnchorExponent.single, fun h => anchorExponent_of_density (h.density ha ha')⟩

theorem loss_le_one (T : ℝ) (k : ℕ) (B : Finset (Copies (2*T))) :
    loss T k B ≤ 1 := by
  by_cases hD : (ranks T).card = 0
  · simp [loss, hD]
  have hd : (0 : ℝ) < ((ranks T).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  unfold loss
  apply (div_le_one hd).mpr
  exact_mod_cast Nat.sub_le _ _

/-- Without a one-log input the only uncovered interval has
log(k+1)+R < aw and (4/3-a)w < 2 log log(2T). The witnesses below
are independent of a, k and w. The right endpoint uses Ingham. -/
theorem unconditional_anchor_ranges (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ w : ℝ, 0 ≤ w → ∀ a : ℝ,
      (a*w ≤ Real.log ((k : ℝ)+1) + R ∨
        2 * Real.log (Real.log (2*T)) ≤ (4/3 - a)*w) → anchorBound a C T k w := by
  obtain ⟨F, hF, hi⟩ := ingham_block_loss
  let C := max (max 1 (Real.exp R)) F
  have he : Real.exp R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hf : F ≤ C := le_max_right _ _
  refine ⟨C, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  filter_upwards [hi, eventually_gt_atTop (1 : ℝ)] with T hi hT
  intro k w hw a ha
  have hL : 0 < Real.log (2*T) := Real.log_pos (by linarith)
  have hk : 0 < (k : ℝ)+1 := by positivity
  unfold anchorBound
  rcases ha with ha | ha
  · apply (loss_le_one _ _ _).trans
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (R + Real.log ((k : ℝ)+1) + -a*w) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp R * ((k : ℝ)+1) * Real.exp (-a*w) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hk]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hk.le)
        (Real.exp_pos _).le
  · have hu := hi k (w / Real.log (2*T)) (div_nonneg hw hL.le)
    rw [show -(4/3 : ℝ) * Real.log (2*T) * (w / Real.log (2*T)) = -(4/3 : ℝ)*w by
      rw [mul_assoc, mul_div_cancel₀ _ hL.ne']] at hu
    have ht : Real.log (2*T)^2 * Real.exp (-(4/3 : ℝ)*w) ≤ Real.exp (-a*w) := by
      have hb := Real.exp_le_exp.mpr
        (show Real.log (Real.log (2*T)) + Real.log (Real.log (2*T)) +
          -(4/3 : ℝ)*w ≤ -a*w by linarith)
      rwa [Real.exp_add, Real.exp_add, Real.exp_log hL, ← sq] at hb
    refine hu.trans (add_le_add_right ?_ _)
    calc
      _ = ((k : ℝ)+1) * (F * (Real.log (2*T)^2 * Real.exp (-(4/3 : ℝ)*w))) := by ring
      _ ≤ ((k : ℝ)+1) * (C * Real.exp (-a*w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf ht (by positivity) (hF.trans hf)) hk.le
      _ = _ := by ring

/-- For long blocks the two unconditional ranges meet. Equality in
the slope budget is allowed, and one pair of witnesses works for all p. -/
theorem unconditional_long_blocks :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, ∀ p : ℝ, 0 < p →
      Real.log (2*T) ^ p ≤ (k : ℝ)+1 → ∀ w : ℝ, 0 ≤ w → ∀ a : ℝ,
      2*a ≤ p * (4/3 - a) → anchorBound a C T k w := by
  obtain ⟨C, hC, h⟩ := unconditional_anchor_ranges 0
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T h hT
  intro k p hp hk w hw a ha
  have hL : 0 < Real.log (2*T) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hL p) hk
  rw [Real.log_rpow hL] at hlog
  apply h k w hw a
  by_cases hsmall : a*w ≤ Real.log ((k : ℝ)+1) + 0
  · exact Or.inl hsmall
  right
  apply le_of_mul_le_mul_left _ hp
  linarith only [hlog, hsmall, mul_le_mul_of_nonneg_right ha hw]

/-- A sparse test on actual occurrences. Only T = 2^j, k = 0 and
integer widths m below the Ingham switch are tested. -/
def DyadicAnchorGrid (a : ℝ) : Prop :=
  ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ)^j) → ∀ m : ℕ,
      (m : ℝ) ≤ Real.log (2*T)/2 →
      (4/3-a)*(m : ℝ) < 2*Real.log (Real.log (2*T)) → anchorBound a C T 0 m

private theorem DyadicAnchorGrid.fill {a : ℝ} (h : DyadicAnchorGrid a) :
    ∃ C H : ℝ, 1 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T →
      T ∈ Set.range (fun j : ℕ => (2 : ℝ)^j) → ∀ m : ℕ,
        (m : ℝ) ≤ Real.log (2*T)/2 → anchorBound a C T 0 m := by
  obtain ⟨C, H, hc, hh, h⟩ := h
  obtain ⟨D, hd, hd'⟩ := unconditional_anchor_ranges 0
  obtain ⟨K, hk⟩ := eventually_atTop.1 hd'
  refine ⟨max C D, max H K, hc.trans (le_max_left _ _), hh.trans_le (le_max_left _ _), ?_⟩
  intro T ht hpow m hm
  rcases lt_or_ge ((4/3-a)*(m : ℝ)) (2*Real.log (Real.log (2*T))) with hlt | hge
  · exact (h T ((le_max_left _ _).trans ht) hpow m hm hlt).mono
      (zero_le_one.trans hc) (le_max_left _ _) le_rfl (Nat.cast_nonneg _)
  · exact (hk T ((le_max_right _ _).trans ht) 0 m (Nat.cast_nonneg _) a (.inr hge)).mono
      (zero_le_one.trans hd) (le_max_right _ _) le_rfl (Nat.cast_nonneg _)

/-- Each arbitrary window is covered by two adjacent dyadic windows.
The common integer strike stays strictly inside both horizontal cutoffs. -/
private theorem grid_pair_bound {U S a C σ : ℝ} {m : ℕ}
    (hs : 1 < S) (hlo : 2*S ≤ U) (hhi : U ≤ 2*(2*S))
    (hm : (m : ℝ) < (σ - 1/2)*Real.log (2*S))
    (hm' : (m : ℝ) < (σ - 1/2)*Real.log (2*(2*S)))
    (h : anchorBound a C S 0 m) (h' : anchorBound a C (2*S) 0 m) :
    rightInclusiveWindow (U/2) U σ ≤ C * Real.exp (-a*(m : ℝ)) *
      (((ranks S).card : ℝ) + ((ranks (2*S)).card : ℝ)) := by
  rw [mul_add]
  apply le_trans _ (add_le_add (inclusive_of_single (by linarith) hm h)
    (inclusive_of_single (by linarith) hm' h'))
  rw [rightInclusiveWindow_eq_sub (show U/2 ≤ U by linarith),
    rightInclusiveWindow_eq_sub (show S ≤ 2*S by linarith),
    rightInclusiveWindow_eq_sub (show 2*S ≤ 2*(2*S) by linarith)]
  have h₁ : rightInclusiveCount S σ ≤ rightInclusiveCount (U/2) σ :=
    rightInclusiveCount_monotone_height σ (by linarith : S ≤ U/2)
  have h₂ : rightInclusiveCount U σ ≤ rightInclusiveCount (2*(2*S)) σ :=
    rightInclusiveCount_monotone_height σ hhi
  linarith only [h₁, h₂]

private theorem grid_pair_mass {U S D : ℝ} (hs : 1 < S) (hu : 9 ≤ U)
    (hlo : 2*S ≤ U) (hD : 0 < D)
    (hcount : ∀ T : ℝ, 9 ≤ T → (Ncount 0 T : ℝ) ≤ D*T*Real.log T) :
    ((ranks S).card : ℝ) + ((ranks (2*S)).card : ℝ) ≤ 4*D*U*Real.log U := by
  have h₀ : 0 < U := by linarith
  have hlog : Real.log (2*U) ≤ 2*Real.log U := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h₀.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ U by linarith)]
  have hn : Ncount 0 (2*S) ≤ Ncount 0 (2*(2*S)) :=
    Ncount_mono le_rfl (by linarith)
  have hn' : Ncount 0 (2*(2*S)) ≤ Ncount 0 (2*U) :=
    Ncount_mono le_rfl (by linarith)
  calc
    _ ≤ (Ncount 0 (2*U) : ℝ) := by
      simp only [ranks, Nat.card_Ico, ← Nat.cast_add]
      exact_mod_cast (show Ncount 0 (2*S) - Ncount 0 S +
        (Ncount 0 (2*(2*S)) - Ncount 0 (2*S)) ≤ Ncount 0 (2*U) by omega)
    _ ≤ _ := hcount (2*U) (by linarith)
    _ ≤ D*(2*U)*(2*Real.log U) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

theorem DyadicAnchorGrid.density {a : ℝ} (grid : DyadicAnchorGrid a)
    (ha : 0 ≤ a) (ha' : a < 4/3) : UniformSelbergDensity a := by
  obtain ⟨C, H, hC, hH, h⟩ := grid.fill
  obtain ⟨D, hD, hcount⟩ := exists_count_le_height_log
  have hc := zero_lt_one.trans_le hC
  apply (uniformSelbergDensity_iff_dyadic_transition 1 ha ha').mpr
  refine ⟨4 * C * Real.exp (2*a) * D, max (2*H) 9, by positivity,
    lt_of_lt_of_le (by linarith : 1 < 2*H) (le_max_left _ _), ?_⟩
  intro U hU σ hs ho _
  have hU₉ : 9 ≤ U := by linarith [le_max_right (2*H) (9 : ℝ)]
  have hU₀ : 0 < U := by linarith
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show 1 ≤ U/2 by linarith)
    (by norm_num : (1 : ℝ) < 2)
  let S := (2 : ℝ)^j
  have hlo : 2*S ≤ U := by dsimp only [S]; linarith
  have hhi : U ≤ 2*(2*S) := by rw [pow_succ] at hj'; dsimp only [S]; linarith
  have hSH : H ≤ S := by linarith [le_max_left (2*H) (9 : ℝ)]
  have hS := hH.trans_le hSH
  have hL : Real.log U ≤ Real.log (2*S) + 1 := by
    have hlog := Real.log_le_log hU₀ hhi
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : 2*S ≠ 0)] at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let m := ⌊(σ-1/2)*Real.log U - 1⌋₊
  have hm : (m : ℝ) ≤ (σ-1/2)*Real.log U - 1 := Nat.floor_le (by linarith)
  have hm' : (σ-1/2)*Real.log U - 1 < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have htest (V : ℝ) (hv : S ≤ V) (hp : V ∈ Set.range (fun j : ℕ => (2 : ℝ)^j)) :
      (m : ℝ) < (σ-1/2)*Real.log (2*V) ∧ anchorBound a C V 0 m := by
    have hl := Real.log_pos (show 1 < 2*V by linarith)
    have hlogs := Real.log_le_log (show 0 < 2*S by linarith) (show 2*S ≤ 2*V by linarith)
    have hwidth : (m : ℝ) < (σ-1/2)*Real.log (2*V) := by
      have hmul := mul_le_mul_of_nonneg_left
        (show Real.log U ≤ Real.log (2*V) + 1 by linarith) (sub_nonneg.mpr hs.1)
      linarith only [hm, hmul, hs.2]
    exact ⟨hwidth, h V (hSH.trans hv) hp m (by nlinarith [hs.2])⟩
  obtain ⟨h₁, h₁'⟩ := htest S le_rfl ⟨j,rfl⟩
  obtain ⟨h₂, h₂'⟩ := htest (2*S) (by linarith)
    ⟨j+1, by simp [pow_succ, S, mul_comm]⟩
  have he : Real.exp (-a*(m : ℝ)) ≤
      Real.exp (2*a) * Real.exp (-(a*Real.log U)*(σ-1/2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hm'.le ha])
  calc
    _ ≤ _ := grid_pair_bound hS hlo hhi h₁ h₂ h₁' h₂'
    _ ≤ C * (Real.exp (2*a) * Real.exp (-(a*Real.log U)*(σ-1/2))) * (4*D*U*Real.log U) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hc.le)
        (grid_pair_mass hS hU₉ hlo hD hcount) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc (4 * C * Real.exp (2*a) * D), selberg_power_kernel_eq_exp U a σ hU₀]
      ring

/-- For 0 ≤ a < 4/3 one needs only O(log j) single-anchor tests
at each sufficiently large height 2^j, with common witnesses. -/
theorem anchorExponent_iff_dyadic_grid {a : ℝ} (ha : 0 ≤ a) (ha' : a < 4/3) :
    AnchorExponent a ↔ DyadicAnchorGrid a := by
  constructor
  · rintro ⟨C, H, hc, hh, h⟩
    exact ⟨C, H, hc, hh, fun T ht _ m hm _ => h T ht 0 m ⟨Nat.cast_nonneg _, hm⟩⟩
  · exact fun grid => anchorExponent_of_density (grid.density ha ha')

/-- A sufficient count input on powers of two and integer offsets only.
For the slopes 1/4, 1, 8/7 the respective grid budgets are 3/13, 3, 6.
An endpoint here needs its own grid hypothesis. -/
theorem anchors_of_moving_excess_grid {a : ℝ} (ha : 0 < a) (ha' : a < 4/3)
    (grid : MovingExcessGrid (a / (4/3 - a))) : AnchorExponent a := by
  have hg : 0 < 4/3 - a := sub_pos.mpr ha'
  have hB : 0 < a / (4/3 - a) := div_pos ha hg
  have hd := (moving_excess_iff_grid hB).mpr grid
  apply anchorExponent_of_density
  apply hd.uniform_overlap (d := 2 / (4/3 - a)) hB.le ha.le ha'.le
  · exact le_of_eq (by ring)
  · rw [mul_div_cancel₀ _ hg.ne']

/-- In particular, an open family of grid budgets below six suffices.
No endpoint or single constant for the full family is assumed. -/
theorem anchors_below_eight_sevenths_of_grids
    (grid : ∀ B : ℝ, 0 < B → B < 6 → MovingExcessGrid B)
    {a : ℝ} (ha : 0 < a) (ha' : a < 8/7) : AnchorExponent a := by
  have hg : 0 < 4/3 - a := by linarith
  apply anchors_of_moving_excess_grid ha (by linarith)
  exact grid _ (div_pos ha hg) ((div_lt_iff₀ hg).mpr (by linarith))

#print axioms selberg_quarter_anchors
#print axioms jutila_anchors
#print axioms baluyot_anchors
#print axioms anchorExponent_iff_density
#print axioms anchorExponent_iff_single_transition
#print axioms unconditional_long_blocks
#print axioms anchors_below_eight_sevenths_of_grids

#print axioms anchorExponent_iff_dyadic_grid

end RiemannResearch.Analysis.DyadicSupportedAnchors
