/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.TaperedPrimeRectangle
import RiemannResearch.Analysis.TaperedRectangleCount
import RiemannResearch.Analysis.TaperedRectangleCurvature
import RiemannResearch.Analysis.TaperedRectangleTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local counts with independent errors and exact limiting multiplicities

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/heat.html#tentbend.
The tent and right-slope errors are applied to all copies at each cutoff.
-/
set_option autoImplicit false
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate

/-- All analytic copies in the closed interval, including coincidences.
For δ < h each such copy belongs to the prefix through T + h. -/
def localCopies (T h δ : ℝ) : Finset (Copies (T + h)) :=
  Finset.univ.filter fun c : Copies (T + h) => |c.1.1.im - T| ≤ δ

/-- The tent controls the total number of copies, even at different heights. -/
theorem localCopies_le_triMass {T h δ : ℝ} (hh : 0 < h) :
    ((localCopies T h δ).card : ℝ) * (1 - δ / h) ≤ triMass T h := by
  let f := fun c : Copies (T + h) => tent T h c.1.1.im
  rw [triMass, realSum_eq_copies]
  calc
    _ = ∑ _c ∈ localCopies T h δ, (1 - δ / h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ localCopies T h δ, f c := by
      apply Finset.sum_le_sum
      intro c hc
      have hd := (Finset.mem_filter.mp hc).2
      exact le_max_of_le_right (sub_le_sub_left (div_le_div_of_nonneg_right hd hh.le) _)
    _ ≤ ∑ c : Copies (T + h), f c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _

/-- Independent input errors at left, center and right. No gap or
simplicity input is needed for this bound. -/
theorem noisy_bend_error_RH (rh : RiemannHypothesis) (g : ℝ → ℝ)
    {T h u a b c : ℝ} (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 ≤ u)
    (ha : |g (T - h) - taperedRectangle (T - h) u| ≤ a)
    (hb : |g T - taperedRectangle T u| ≤ b)
    (hc : |g (T + h) - taperedRectangle (T + h) u| ≤ c) :
    |bend g T h - triMass T h| ≤ (a + 2 * b + c) / h + taperDecay u / (2 * Real.pi) := by
  exact (abs_sub_le _ (rectBend T h u) _).trans (add_le_add
    (bend_noise (fun t => taperedRectangle t u) g hh ha hb hc) (rectBend_error rh hh ht hu))

/-- Arbitrary integer budget k. Taking k=1 and a=b=c=η gives the
closed interval test with the sharp noise allowance 4η/h. -/
theorem localCopies_noisy_budget_RH (rh : RiemannHypothesis) (g : ℝ → ℝ) (k : ℕ)
    {T h u δ a b c : ℝ} (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 ≤ u) (hd : δ < h)
    (ha : |g (T - h) - taperedRectangle (T - h) u| ≤ a)
    (hb : |g T - taperedRectangle T u| ≤ b)
    (hc : |g (T + h) - taperedRectangle (T + h) u| ≤ c)
    (hbound : bend g T h + (a + 2 * b + c) / h + taperDecay u / (2 * Real.pi) <
      ((k : ℝ) + 1) * (1 - δ / h)) : (localCopies T h δ).card ≤ k := by
  by_contra hn
  have hk : k + 1 ≤ (localCopies T h δ).card := Nat.succ_le_of_lt (lt_of_not_ge hn)
  have hk' : (k : ℝ) + 1 ≤ ((localCopies T h δ).card : ℝ) := by exact_mod_cast hk
  have hδ : 0 ≤ 1 - δ / h := sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by linarith))
  have hl := (mul_le_mul_of_nonneg_right hk' hδ).trans (localCopies_le_triMass hh)
  have he := (abs_le.mp (noisy_bend_error_RH rh g hh ht hu ha hb hc)).1
  linarith only [he, hl, hbound]

/-- The inclusive count with noisy endpoint readings. -/
theorem noisy_slope_error_RH (rh : RiemannHypothesis) {T S u x y a b : ℝ}
    (ht : 1 ≤ T) (hu : 0 ≤ u) (hs : T < S) (hgap : cutoff S = cutoff T)
    (hx : |x - taperedRectangle T u| ≤ a) (hy : |y - taperedRectangle S u| ≤ b) :
    |(y-x)/(S-T) - (Ncount 0 T : ℝ)| ≤ (a+b)/(S-T) + taperDecay u / (4*Real.pi) := by
  apply (abs_sub_le _ ((taperedRectangle S u - taperedRectangle T u)/(S-T)) _).trans
  refine add_le_add ?_ (taperedRectangle_slope_of_RH rh ht hu hs hgap)
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr hs)]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.le)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- Shrinking windows with arbitrary positive frequencies. The corrected
reading is eventually the exact multiplicity, even if u tends to zero. -/
theorem corrected_bend_eventually_RH (rh : RiemannHypothesis) {z : ℂ}
    (hz : z ∈ cutoff z.im) {h u : ℕ → ℝ} (hl : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n ∧ 0 < u n) :
    ∀ᶠ n in atTop, (rectBend z.im (h n) (u n) - taperDecay (u n) *
      rectBend z.im (h n) 0) / (1 - taperDecay (u n)) = (zeroMult z : ℝ) := by
  obtain ⟨r, hr, hs⟩ := triMass_isolate rh hz
  filter_upwards [hp, hl.eventually_lt_const hr] with n hn hn'
  obtain ⟨ht, he⟩ := hs (h n) hn.1 hn'
  exact (rectBend_two rh hn.1 ht hn.2).trans he

/-- One frequency suffices for a true limit as the frequency grows.
The window and frequency schedules have no relative rate restriction. -/
theorem rectBend_tendsto_mult_RH (rh : RiemannHypothesis) {z : ℂ}
    (hz : z ∈ cutoff z.im) {h u : ℕ → ℝ} (hl : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n) (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => rectBend z.im (h n) (u n)) atTop (𝓝 (zeroMult z : ℝ)) := by
  obtain ⟨r, hr, hs⟩ := triMass_isolate rh hz
  have hneg : Tendsto (fun n => 3 * (-u n) / 2) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [hu.eventually_ge_atTop (-2 * b/3)] with n hn
    change 3 * (-u n) / 2 ≤ b
    linarith
  have hdec : Tendsto (fun n => taperDecay (u n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have herr := hdec.div_const (2 * Real.pi)
  rw [zero_div] at herr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp, hl.eventually_lt_const hr, hu.eventually_ge_atTop 0,
    herr.eventually_lt_const hε] with n hn hn' hn'' he
  obtain ⟨ht, hm⟩ := hs (h n) hn hn'
  rw [Real.dist_eq, ← hm]
  exact (rectBend_error rh hn ht hn'').trans_lt he

#print axioms localCopies_noisy_budget_RH
#print axioms noisy_slope_error_RH
#print axioms corrected_bend_eventually_RH
#print axioms rectBend_tendsto_mult_RH

end RiemannResearch.Analysis.PrimeCountingWindow
