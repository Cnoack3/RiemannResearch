/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryJointWiener
import RiemannResearch.RH.PrimeAiryUniformRank
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Survival cost with arbitrary joint schedules

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#survival.
When the scalar limit is positive, its logarithm is the full limiting cost,
before any normalization. This applies even to a moving arithmetic center.
The process and marginal hypotheses are those of the joint Wiener theorem.
-/
noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

theorem joint_survival {ι : Type*} {l : Filter ι} {s n r : ι → ℕ}
    (hRH : RiemannHypothesis) (ht : OriginTight)
    {F : ℝ → ℝ} (hF : ContinuousAt F 0)
    (hread : ∀ x : ℝ, Tendsto (fun k => reading k x) atTop (𝓝 (F x)))
    (hs : ∀ᶠ i in l, 3 ≤ s i) (hn : Tendsto n l atTop) (hr : Tendsto r l atTop) :
    Tendsto (fun i => finiteCDF (s i) (n i) (r i)) l (𝓝 (F 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, R, hNR⟩ := joint_finiteCDF hRH ht hF hread ε he
  filter_upwards [hs, hn.eventually_ge_atTop N, hr.eventually_ge_atTop R] with i hsi hni hri
  rw [Real.dist_eq]
  exact hNR _ hni _ hri _ hsi

theorem joint_log_cost {ι : Type*} {l : Filter ι} {s n r : ι → ℕ}
    (hRH : RiemannHypothesis) (ht : OriginTight)
    {F : ℝ → ℝ} (hF : ContinuousAt F 0) (hp : 0 < F 0)
    (hread : ∀ x : ℝ, Tendsto (fun k => reading k x) atTop (𝓝 (F x)))
    (hs : ∀ᶠ i in l, 3 ≤ s i) (hn : Tendsto n l atTop) (hr : Tendsto r l atTop) :
    (∀ᶠ i in l, F 0 / 2 < finiteCDF (s i) (n i) (r i)) ∧
    Tendsto (fun i => -Real.log (finiteCDF (s i) (n i) (r i))) l (𝓝 (-Real.log (F 0))) ∧
    ∀ D : ι → ℝ, Tendsto D l atTop →
      Tendsto (fun i => -Real.log (finiteCDF (s i) (n i) (r i)) / D i) l (𝓝 0) := by
  have hq := joint_survival hRH ht hF hread hs hn hr
  have hc := (hq.log hp.ne').neg
  exact ⟨hq.eventually (lt_mem_nhds (by linarith : F 0 / 2 < F 0)), hc, fun _ hD => hc.div_atTop hD⟩

#print axioms joint_log_cost
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
