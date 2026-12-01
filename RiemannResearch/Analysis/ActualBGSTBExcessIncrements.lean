/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBDensity
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualSelbergUnitBand
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import RiemannResearch.Analysis.ActualZeroDensityLogExcess
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Littlewood excess differences on the closed BGSTB strip

Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, Theorem 3 and §6,
<https://arxiv.org/abs/2306.04799>, assume uniform strong density down to the
moving left endpoint. Chourasiya and Simonič, Theorem 1 and §4,
<https://arxiv.org/abs/2507.15184>, give the Ingham profile and Littlewood
zero sums. The equivalence below uses two adjacent lines at height `2*T`
to recover the inclusive count at the moving endpoint of height `T`.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Subtracting the two Littlewood excesses leaves the inclusive count at the
right line and the exact contribution of zeros strictly between the lines. -/
theorem rightLogExcessWindow_sub_exact (H T a s : ℝ) (has : a ≤ s) :
    rightLogExcessWindow H T a - rightLogExcessWindow H T s =
      (s - a) * rightInclusiveWindow H T s + rightLogExcessBandWindow H T a s := by
  have he : rightLogExcessAboveWindow H T s = rightLogExcessWindow H T s := by
    unfold rightLogExcessAboveWindow rightLogExcessWindow realSum
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hh : H < ρ.im
    · by_cases hs : s ≤ ρ.re
      · simp [hh, hs]
      · simp [hh, hs, max_eq_left (sub_nonpos.mpr (lt_of_not_ge hs).le)]
    · simp [hh]
  linarith only [rightLogExcessWindow_exact H T a s has, he]

/-- The difference quotient is between the two inclusive window counts. -/
theorem rightLogExcessWindow_sub_bounds (H T a s : ℝ) (has : a ≤ s) :
    (s - a) * rightInclusiveWindow H T s ≤
        rightLogExcessWindow H T a - rightLogExcessWindow H T s ∧
      rightLogExcessWindow H T a - rightLogExcessWindow H T s ≤
        (s - a) * rightInclusiveWindow H T a := by
  constructor
  · rw [rightLogExcessWindow_sub_exact H T a s has]
    exact le_add_of_nonneg_right (rightLogExcessBandWindow_nonneg H T a s)
  · have hu : rightLogExcessWindow H T a ≤ rightLogExcessWindow H T s +
        rightInclusiveWindow H T a * (s - a) := by
      unfold rightLogExcessWindow rightInclusiveWindow
      rw [← realSum_mul_const, ← realSum_add]
      apply realSum_mono
      intro ρ _
      by_cases hh : H < ρ.im
      · by_cases ha : a ≤ ρ.re
        · simp only [hh, true_and, if_pos, ha, one_mul, max_eq_right (sub_nonneg.mpr ha)]
          linarith only [le_max_right (0 : ℝ) (ρ.re - s)]
        · have hs := (lt_of_not_ge ha).le.trans has
          simp [hh, ha, max_eq_left (sub_nonpos.mpr (lt_of_not_ge ha).le),
            max_eq_left (sub_nonpos.mpr hs)]
      · simp [hh]
    linarith only [hu, mul_comm (rightInclusiveWindow H T a) (s - a)]

/-- For fixed width the excess difference is antitone in the left line.
Each zero contributes its horizontal excess capped at the width. -/
theorem rightLogExcessWindow_step_antitone (H T : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Antitone (fun a => rightLogExcessWindow H T a - rightLogExcessWindow H T (a + w)) := by
  have cap (x a : ℝ) :
      max 0 (x - a) - max 0 (x - (a + w)) = min w (max 0 (x - a)) := by
    by_cases hxa : x ≤ a
    · have hxs : x ≤ a + w := by linarith
      simp [max_eq_left (sub_nonpos.mpr hxa), max_eq_left (sub_nonpos.mpr hxs), min_eq_right hw]
    · have hx := (lt_of_not_ge hxa).le
      by_cases hxs : x ≤ a + w
      · simp [max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hxs),
          min_eq_right (show x - a ≤ w by linarith)]
      · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_right (sub_nonneg.mpr (lt_of_not_ge hxs).le),
          min_eq_left (show w ≤ x - a by linarith)]
        ring
  have hdiff (a : ℝ) : rightLogExcessWindow H T a - rightLogExcessWindow H T (a + w) =
      realSum T (fun ρ => if H < ρ.im then min w (max 0 (ρ.re - a)) else 0) := by
    unfold rightLogExcessWindow realSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hh : H < ρ.im
    · simp only [if_pos hh, ← mul_sub, cap]
    · simp [hh]
  intro a s has
  change rightLogExcessWindow H T s - rightLogExcessWindow H T (s + w) ≤
    rightLogExcessWindow H T a - rightLogExcessWindow H T (a + w)
  rw [hdiff, hdiff]
  apply realSum_mono
  intro ρ _
  by_cases hh : H < ρ.im
  · simp only [if_pos hh]
    exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_left has _))
  · simp [hh]

/-- Half the width of the symmetric BGSTB box. -/
abbrev bgstbHalfWidth (T : ℝ) : ℝ := 1 / (2 * Real.log T)

/-- Left abscissa in the right-hand strong density estimate. -/
abbrev bgstbLeftEndpoint (T : ℝ) : ℝ := 1 / 2 + bgstbHalfWidth T

private theorem full_excess_bounds (T a s : ℝ) (has : a ≤ s) :
    (s - a) * rightInclusiveCount T s ≤
        rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ∧
      rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
        (s - a) * rightInclusiveCount T a := by
  have hcount (x : ℝ) : rightInclusiveWindow 0 T x = rightInclusiveCount T x := by
    unfold rightInclusiveWindow rightInclusiveCount realSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp [(mem_cutoff.mp hρ).2.1]
  simpa only [hcount] using rightLogExcessWindow_sub_bounds 0 T a s has

/-- Exact width between the two moving cutoffs at doubled height. -/
theorem bgstbLeftEndpoint_sub_double {T : ℝ} (hT : 1 < T) :
    bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T) =
      Real.log 2 / (2 * Real.log T * Real.log (2 * T)) := by
  have hL := Real.log_pos hT
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  dsimp [bgstbLeftEndpoint, bgstbHalfWidth]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans hT).ne']
  field_simp [hL.ne', (add_pos h2 hL).ne']
  ring

private theorem double_gap_pos {T : ℝ} (hT : 1 < T) :
    0 < bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T) := by
  rw [bgstbLeftEndpoint_sub_double hT]
  exact div_pos (Real.log_pos (by norm_num))
    (mul_pos (mul_pos (by norm_num) (Real.log_pos hT)) (Real.log_pos (by linarith)))

private theorem endpoint_weight {T : ℝ} (hT : 1 < T) :
    T ^ (2 * (1 - bgstbLeftEndpoint T)) = T / Real.exp 1 := by
  rw [show bgstbLeftEndpoint T = 1 / 2 + (1 / 2) / Real.log T by
    dsimp [bgstbLeftEndpoint, bgstbHalfWidth]; ring,
    bgstb_scaled_height hT, show 2 * (1 / 2 : ℝ) = 1 by norm_num]

/-- The upper line includes every zero on the original boundary at height T. -/
theorem bgstb_endpoint_excess_sandwich {T : ℝ} (hT : 1 < T) :
    let a := bgstbLeftEndpoint (2 * T)
    let s := bgstbLeftEndpoint T
    (s - a) * rightInclusiveCount T s ≤
        rightLogExcessWindow 0 (2 * T) a - rightLogExcessWindow 0 (2 * T) s ∧
      rightLogExcessWindow 0 (2 * T) a - rightLogExcessWindow 0 (2 * T) s ≤
        (s - a) * rightInclusiveCount (2 * T) a := by
  have hg := double_gap_pos hT
  have h := full_excess_bounds (2 * T) _ _ (sub_pos.mp hg).le
  exact ⟨(mul_le_mul_of_nonneg_left (rightInclusiveCount_monotone_height _
    (show T ≤ 2 * T by linarith)) hg.le).trans h.1, h.2⟩

/-- Uniform smallness of the single excess difference at doubled height. -/
def BGSTBEdgeExcess : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    let a := bgstbLeftEndpoint (2 * T)
    let s := bgstbLeftEndpoint T
    rightLogExcessWindow 0 (2 * T) a - rightLogExcessWindow 0 (2 * T) s ≤
      (s - a) * (ε * (T / Real.exp 1))

/-- The edge difference tests the closed-endpoint count at its exact height scale. -/
theorem bgstb_endpoint_iff_edge_excess :
    ((fun T : ℝ => rightInclusiveCount T (bgstbLeftEndpoint T)) =o[atTop]
      (fun T : ℝ => T / Real.exp 1)) ↔ BGSTBEdgeExcess := by
  constructor
  · intro h ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.1
      (Asymptotics.isLittleO_iff.mp h (show 0 < ε / 2 by linarith))
    filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ)] with T hu hT
    have ht : 0 < 2 * T := by linarith
    have hh := hU (2 * T) (by linarith)
    simp only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
      abs_of_pos (div_pos ht (Real.exp_pos 1))] at hh
    have he : ε / 2 * (2 * T / Real.exp 1) = ε * (T / Real.exp 1) := by ring
    rw [he] at hh
    exact (bgstb_endpoint_excess_sandwich hT).2.trans
      (mul_le_mul_of_nonneg_left hh (double_gap_pos hT).le)
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T hinc hT
    have hn := (mul_le_mul_iff_right₀ (double_gap_pos hT)).mp
      ((bgstb_endpoint_excess_sandwich hT).1.trans hinc)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
      abs_of_pos (div_pos (zero_lt_one.trans hT) (Real.exp_pos 1))] using hn

/-- Interior increments of width 1/(2 log T), with one height for all left lines. -/
def BGSTBInteriorExcess (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ a ∈ Icc (bgstbLeftEndpoint T) (b - bgstbHalfWidth T),
      rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T (a + bgstbHalfWidth T) ≤
        bgstbHalfWidth T * (ε * T ^ (2 * (1 - a)))

private theorem transfer_one_step {T ε a σ : ℝ} (hT : 1 < T) (hε : 0 < ε)
    (hstep : σ - bgstbHalfWidth T ≤ a) :
    (ε / Real.exp 1) * T ^ (2 * (1 - a)) ≤ ε * T ^ (2 * (1 - σ)) := by
  have hL := Real.log_pos hT
  have he : T ^ (2 * (1 - (σ - bgstbHalfWidth T))) =
      Real.exp 1 * T ^ (2 * (1 - σ)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hT),
      Real.rpow_def_of_pos (zero_lt_one.trans hT), ← Real.exp_add]
    congr 1
    dsimp [bgstbHalfWidth]
    field_simp [hL.ne']
    ring
  calc
    _ ≤ (ε / Real.exp 1) * T ^ (2 * (1 - (σ - bgstbHalfWidth T))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT.le (by linarith))
        (div_pos hε (Real.exp_pos 1)).le
    _ = _ := by rw [he]; field_simp

/-- A single doubled-height edge difference and uniform interior differences
are equivalent to the strong density hypothesis on the entire closed strip. -/
theorem bgstbStripDensity_iff_logExcess_increments {b : ℝ} (hb : 1 / 2 < b) :
    BGSTBStripDensity b ↔ BGSTBEdgeExcess ∧ BGSTBInteriorExcess b := by
  constructor
  · intro h
    refine ⟨bgstb_endpoint_iff_edge_excess.mp (bgstb_endpoint_isLittleO_height_div_exp hb h), ?_⟩
    intro ε hε
    filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T hbound hT
    intro a ha
    have hw : 0 < bgstbHalfWidth T := div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos hT))
    have hup := (full_excess_bounds T a (a + bgstbHalfWidth T) (by linarith)).2
    rw [add_sub_cancel_left] at hup
    exact hup.trans (mul_le_mul_of_nonneg_left (hbound a ⟨ha.1, by linarith [ha.2]⟩) hw.le)
  · rintro ⟨hedge, hbulk⟩ ε hε
    have heps : 0 < ε / Real.exp 1 := div_pos hε (Real.exp_pos 1)
    have hsmall := Asymptotics.isLittleO_iff.mp (bgstb_endpoint_iff_edge_excess.mpr hedge) heps
    filter_upwards [hsmall, hbulk _ heps, eventually_gt_atTop (1 : ℝ)] with T hend hinc hT
    intro σ hσ
    have hw : 0 < bgstbHalfWidth T := div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos hT))
    simp only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
      abs_of_pos (div_pos (zero_lt_one.trans hT) (Real.exp_pos 1))] at hend
    rw [← endpoint_weight hT] at hend
    by_cases hnear : σ - bgstbHalfWidth T ≤ bgstbLeftEndpoint T
    · exact ((rightInclusiveCount_antitone T hσ.1).trans hend).trans
        (transfer_one_step hT hε hnear)
    · have ha : σ - bgstbHalfWidth T ∈ Icc (bgstbLeftEndpoint T) (b - bgstbHalfWidth T) :=
        ⟨(lt_of_not_ge hnear).le, sub_le_sub_right hσ.2 _⟩
      have hh := hinc _ ha
      rw [sub_add_cancel] at hh
      have hl := (full_excess_bounds T (σ - bgstbHalfWidth T) σ (by linarith)).1
      rw [sub_sub_cancel] at hl
      exact ((mul_le_mul_iff_right₀ hw).mp (hl.trans hh)).trans
        (transfer_one_step hT hε le_rfl)

/-- The finitely many complete grid cells at each height share a single tolerance. -/
def BGSTBGridExcess (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℕ,
    let a := bgstbLeftEndpoint T + (k : ℝ) * bgstbHalfWidth T
    a + bgstbHalfWidth T ≤ b →
      rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T (a + bgstbHalfWidth T) ≤
        bgstbHalfWidth T * (ε * T ^ (2 * (1 - a)))

/-- With the left endpoint tested at doubled height, testing complete mesh
intervals is equivalent to the strong density hypothesis. -/
theorem bgstbStripDensity_iff_gridExcess {b : ℝ} (hb : 1 / 2 < b) :
    BGSTBStripDensity b ↔ BGSTBEdgeExcess ∧ BGSTBGridExcess b := by
  rw [bgstbStripDensity_iff_logExcess_increments hb]
  constructor
  · rintro ⟨hedge, hbulk⟩
    refine ⟨hedge, ?_⟩
    intro ε hε
    filter_upwards [hbulk ε hε, eventually_gt_atTop (1 : ℝ)] with T hinc hT
    intro k a hk
    have hw : 0 < bgstbHalfWidth T := div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos hT))
    apply hinc
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw.le), by linarith only [hk]⟩
  · rintro ⟨hedge, hgrid⟩
    refine ⟨hedge, ?_⟩
    intro ε hε
    have heps := div_pos hε (Real.exp_pos 1)
    filter_upwards [hgrid _ heps, eventually_gt_atTop (1 : ℝ)] with T hinc hT
    intro a ha
    have hw : 0 < bgstbHalfWidth T := div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos hT))
    let d := (a - bgstbLeftEndpoint T) / bgstbHalfWidth T
    let k : ℕ := ⌊d⌋₊
    let x := bgstbLeftEndpoint T + (k : ℝ) * bgstbHalfWidth T
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ha.1) hw.le
    have hl : (k : ℝ) * bgstbHalfWidth T ≤ a - bgstbLeftEndpoint T :=
      (le_div_iff₀ hw).mp (Nat.floor_le hd)
    have hr : a - bgstbLeftEndpoint T < ((k : ℝ) + 1) * bgstbHalfWidth T :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one d)
    have hxa : x ≤ a := by dsimp only [x]; linarith only [hl]
    have hax : a - bgstbHalfWidth T ≤ x := by dsimp only [x]; linarith only [hr]
    have hg := hinc k (show x + bgstbHalfWidth T ≤ b by linarith only [hxa, ha.2])
    exact (((rightLogExcessWindow_step_antitone 0 T hw.le) hxa).trans hg).trans
      (mul_le_mul_of_nonneg_left (transfer_one_step hT hε hax) hw.le)

/-- With the Lewko, Huxley and Bellotti source hypotheses from the compact-detector
module, the grid may end at any fixed overlap strictly above three quarters. -/
theorem bgstbStripDensity_iff_short_grid_of_lewko {c b : ℝ}
    (hc : 3 / 4 < c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hv : BellottiKorobovVinogradovCount) :
    BGSTBStripDensity b ↔ BGSTBEdgeExcess ∧ BGSTBGridExcess c := by
  rw [← bgstbStripDensity_iff_gridExcess (b := c) (by linarith only [hc])]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with T hT
    exact fun σ hσ => hT σ ⟨hσ.1, hσ.2.trans hcb⟩
  · intro h ε hε
    filter_upwards [h ε hε, eventually_slopeTwo_far_lewko hc hL hH hv ε hε] with T hnear hfar
    intro σ hσ
    by_cases hs : σ ≤ c
    · exact hnear σ ⟨hσ.1, hs⟩
    · exact hfar σ ⟨(lt_of_not_ge hs).le, hσ.2.trans hb⟩

/-- The all-heights Ingham bound and the total-count bound apply to each
excess difference, with its actual line spacing as a factor. -/
theorem exists_ingham_logExcess_increment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ a ∈ Icc (1 / 2 : ℝ) 1, ∀ s : ℝ, a ≤ s →
      let q := 3 * (1 - a) / (2 - a)
      rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
        (s - a) * (C * min (T * Real.log T) (T ^ q * (Real.log T) ^ (2 + q))) := by
  obtain ⟨C, hC, hcount⟩ := exists_ingham_littlewood_density_all_heights
  exact ⟨C, hC, fun T ht a ha s hs => (full_excess_bounds T a s hs).2.trans
    (mul_le_mul_of_nonneg_left (hcount T ht a ha) (sub_nonneg.mpr hs))⟩

/-- The unconditional one-log slope-two estimate gives an explicit bound
for the doubled-height edge difference. -/
theorem eventually_bgstb_edge_excess_one_log :
    ∀ᶠ T : ℝ in atTop,
      rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint (2 * T)) -
        rightLogExcessWindow 0 (2 * T) (bgstbLeftEndpoint T) ≤
          (Real.log 2 / Real.exp 1) * (T / Real.log T) := by
  have hp : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hfour : (1 : ℝ) ≤ Real.log (4 * Real.pi) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three, Real.pi_gt_three]
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (eventually_slopeTwo_unit_microscopic (h := 0) (by linarith [Real.log_pos hp]))
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ)] with T hu hT
  have ht : 1 < 2 * T := by linarith
  have hlog := Real.log_pos ht
  have hw : 0 < bgstbHalfWidth (2 * T) := div_pos zero_lt_one (mul_pos (by norm_num) hlog)
  have hwidth : (bgstbLeftEndpoint (2 * T) - 1 / 2) * Real.log (2 * T) = 1 / 2 := by
    dsimp [bgstbLeftEndpoint, bgstbHalfWidth]
    field_simp [hlog.ne']
    ring
  have hc := hU (2 * T) (by linarith) (bgstbLeftEndpoint (2 * T))
    (le_add_of_nonneg_right hw.le) (by rw [hwidth, zero_div, add_zero]; linarith only [hfour])
  rw [endpoint_weight ht] at hc
  calc
    _ ≤ (bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T)) *
        rightInclusiveCount (2 * T) (bgstbLeftEndpoint (2 * T)) :=
      (bgstb_endpoint_excess_sandwich hT).2
    _ ≤ (bgstbLeftEndpoint T - bgstbLeftEndpoint (2 * T)) *
        ((2 * T / Real.exp 1) * Real.log (2 * T)) :=
      mul_le_mul_of_nonneg_left hc (double_gap_pos hT).le
    _ = _ := by
      rw [bgstbLeftEndpoint_sub_double hT]
      field_simp [hlog.ne', (Real.log_pos hT).ne', (Real.exp_pos 1).ne']
      <;> ring

/-- With unit leading factors, taking the minimum of the checked Ingham
profile and even the one-log slope-two profile leaves precisely the latter. -/
theorem ingham_slopeTwo_oneLog_min_eq {T σ : ℝ} (hT : 1 < T) (hL : 1 ≤ Real.log T)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) :
    let q := 3 * (1 - σ) / (2 - σ)
    min (min (T * Real.log T) (T ^ q * (Real.log T) ^ (2 + q)))
      (T ^ (2 * (1 - σ)) * Real.log T) = T ^ (2 * (1 - σ)) * Real.log T := by
  dsimp only
  apply min_eq_right
  apply le_min
  · apply mul_le_mul_of_nonneg_right _ (Real.log_pos hT).le
    calc
      T ^ (2 * (1 - σ)) ≤ T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT.le (by linarith only [hσ.1])
      _ = T := Real.rpow_one _
  · have hd : 0 < 2 - σ := by linarith only [hσ.2]
    have hq : 0 ≤ 3 * (1 - σ) / (2 - σ) :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hσ.2)) hd.le
    have hexp : 2 * (1 - σ) ≤ 3 * (1 - σ) / (2 - σ) := by
      apply sub_nonneg.mp
      rw [ingham_height_exponent_sub_strong_density (show σ < 2 by linarith only [hσ.2])]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hσ.2) (by linarith only [hσ.1])) hd.le
    have hlogs : Real.log T ≤ (Real.log T) ^ (2 + 3 * (1 - σ) / (2 - σ)) := calc
      _ = (Real.log T) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hq])
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hT.le hexp) hlogs
      (Real.log_pos hT).le (Real.rpow_nonneg (zero_lt_one.trans hT).le _)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstbStripDensity_iff_gridExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstbStripDensity_iff_gridExcess

end RiemannResearch.Analysis.ActualZeroOrdinate
