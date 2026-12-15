import RiemannResearch.Analysis.FZEulerTwists
import RiemannResearch.Analysis.FZEulerSpectrum
import Mathlib.Tactic

/-!
# The signed prescribed-frequency endpoint as a finite Gaussian Gram sum

There are no zeta factors or improper integrals in the arithmetic test.
The frequency width can be any sufficiently small fixed positive multiple
of log S. Exact coincidences enter with Gaussian weight one.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def signedGram (α S : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) : ℝ :=
  (retainedSpectrum α X N v M).gram (1 / (α*S)^2)

theorem sectionBlock_eq_gram {α S : ℝ} (ha : 0 < α) (hs : 0 < S) {X : ℕ}
    (hx : 1 < X) (N : ℕ) (v : ℝ) (M : ℕ) :
    sectionBlock α S X N v M =
      Real.sqrt π * α * S * signedGram α S X N v M := by
  have he := (retainedSpectrum α X N v M).gaussian_gram (by positivity : 0 < 1 / (α*S)^2)
  simp only [one_div] at he
  rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity),
    ← mul_assoc] at he
  unfold signedGram
  rw [one_div]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with x
  rw [retainedSpectrum_eq _ _ _ _ _ hx, sectionDensity, sectionProduct,
    norm_mul (phaseVector v M x), mul_pow (‖phaseVector v M x‖),
    show -(x/(α*S))^2 = -((α*S)^2)⁻¹*x^2 by ring]
  ring

def FiniteTwists (α δ l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
    ∀ v : ℝ, signedGram α S X (sectionLength S) v ⌈δ * Real.log S⌉₊ ≤
      (⌈δ * Real.log S⌉₊ : ℝ) * B

theorem euler_iff_finite {α δ l u : ℝ} (ha : 0 < α) :
    EulerTwists α δ l u ↔ FiniteTwists α δ l u := by
  let c := Real.sqrt π * α
  have hc : 0 < c := by unfold c; positivity
  constructor
  · rintro ⟨B,hb,hB⟩
    refine ⟨B/c, by positivity, ?_⟩
    filter_upwards [hB, eventually_gt_atTop (0:ℝ)] with S hS hs
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    have hh := h v
    rw [sectionBlock_eq_gram ha hs hx] at hh
    apply le_of_mul_le_mul_left _ (show 0 < c*S by positivity)
    exact hh.trans_eq (by field_simp)
  · rintro ⟨B,hb,hB⟩
    refine ⟨c*B, by positivity, ?_⟩
    filter_upwards [hB, eventually_gt_atTop (0:ℝ)] with S hS hs
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    rw [sectionBlock_eq_gram ha hs hx]
    exact (mul_le_mul_of_nonneg_left (h v) (by positivity : 0 ≤ c*S)).trans_eq (by ring)


theorem signed_iff_finite {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hd' : δ ≤ 10 / twistRate α) (hu : u ≤ 1 / 2) :
    SignedTwists α l u ↔ FiniteTwists α δ l u :=
  (signed_iff_euler ha hd hd' hu).trans (euler_iff_finite ha)

theorem phaseSelberg_of_finite {α δ l u v w b W : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hu : u < v) (hu' : u ≤ 1 / 2) (hw : w ≤ 1 / 2) (hW : 0 ≤ W) (hb : 0 ≤ b)
    (hb' : b < 1) (hl : b < 2 * l) (h1 : FiniteTwists α δ l u) (h2 : FiniteTwists α δ v w) :
    PhaseSelberg α W b :=
  phaseSelberg_of_short ha hd hu hu' hw hW hb hb' hl
    ((short_iff_euler ha hd hu').mpr ((euler_iff_finite ha).mpr h1))
    ((short_iff_euler ha hd hw).mpr ((euler_iff_finite ha).mpr h2))

#print axioms signed_iff_finite
#print axioms phaseSelberg_of_finite


end RiemannResearch.Analysis.FZInterval
