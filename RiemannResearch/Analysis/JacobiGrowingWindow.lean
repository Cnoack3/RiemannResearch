import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiTwinSurplus
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.GuinandTensorJump
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Complementary energy versus signed sinc surplus

Source: JacobiGrowingWindow.md, Section 5. The two growing-window estimates
are explicit hypotheses. The strict positive surplus is a separate question.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi

def scaledPolar (X : ℕ) (r : ℕ → ℝ) (q : ℕ) (T : ℝ) :=
  (massScale X)^2 * polarTerm X r (majorSet X q) T

/-- Exact identity on one recovered block, with the two remainders retained. -/
theorem complementary_identity {X q : ℕ} {r : ℕ → ℝ} {T : ℝ} (S : ℝ)
    (hx : 0 < X) (ht : 0 ≤ T) (hr : Recovered X r) :
    scaledArc X r (majorSet X q)ᶜ T + 2 * Real.pi * packetSurplus S X T r =
      scaledArc X r (majorSet X q) T -
        (scaledPolar X r q T - 4 * Real.pi * S * firstWeight X) := by
  rw [packet_surplus_eq hr, surplus, sincCost_eq hx ht, scaledArc, scaledArc,
    energy_decomposition hr (major_measurable X q), scaledPolar]
  field_simp
  ring

variable {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {T : ℕ → ℝ} {S : ℝ}

theorem saving_iff_packet_cut (hr : ∀ᶠ X in atTop, Recovered X (R X))
    (ht : ∀ᶠ X in atTop, 0 ≤ T X)
    (ha : Tendsto (fun X => scaledArc X (R X) (majorSet X (Q X)) (T X)) atTop
      (𝓝 (3 * Real.pi * S ^ 2)))
    (hp : Tendsto (fun X => scaledPolar X (R X) (Q X) (T X) -
      4 * Real.pi * S * firstWeight X) atTop (𝓝 0)) :
    MinorSaving R Q T (3 * Real.pi * S ^ 2) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ X in atTop, c < packetSurplus S X (T X) (R X) := by
  let C := 3 * Real.pi * S ^ 2
  let N := fun X => scaledArc X (R X) (majorSet X (Q X))ᶜ (T X)
  let U := fun X => packetSurplus S X (T X) (R X)
  have he : Tendsto (fun X => N X + 2 * Real.pi * U X) atTop (𝓝 C) := by
    have h := ha.sub hp
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr, ht, eventually_gt_atTop (0:ℕ)] with X hR hT hX
    exact (complementary_identity S hX hT hR).symm
  constructor
  · rintro ⟨b,hb,hf⟩
    change b < C at hb
    refine ⟨(C-b)/(4*Real.pi), div_pos (sub_pos.mpr hb) (by positivity), ?_⟩
    apply (hf.and_eventually (he.eventually (Ioi_mem_nhds
      (show (C+b)/2 < C by linarith)))).mono
    rintro X ⟨h₁,h₂⟩
    change N X < b at h₁
    change (C+b)/2 < N X + 2 * Real.pi * U X at h₂
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 4 * Real.pi)]
    change C - b < U X * (4 * Real.pi)
    linarith
  · rintro ⟨c,hc,hf⟩
    have hpc : 0 < Real.pi*c := by positivity
    refine ⟨C - Real.pi*c, sub_lt_self _ hpc, ?_⟩
    apply (hf.and_eventually (he.eventually (Iio_mem_nhds
      (show C < C + Real.pi*c by linarith)))).mono
    rintro X ⟨h₁,h₂⟩
    change c < U X at h₁
    change N X + 2 * Real.pi * U X < C + Real.pi*c at h₂
    change N X < C - Real.pi*c
    linarith [mul_lt_mul_of_pos_left h₁ Real.pi_pos]

run_cmd do
  for decl in [``complementary_identity, ``saving_iff_packet_cut] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
