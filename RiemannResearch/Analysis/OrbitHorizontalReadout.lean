import RiemannResearch.Analysis.HarmonicEndpointJumps
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.RH.HorizontalEnergyCriterion

/-!
# Compact Orbit — centered horizontal detection and all-frequency transfer

The Compact Orbit circle and signed-contour entries motivate the notation.
The midpoint rotation gives a one-sided test for the unnormalized discrepancy.
The fixed-frequency test instead compares jumps at all real heights.
-/

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalEdge HorizontalTransferDensity
open RiemannResearch.RH

theorem cutoff_on_line (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    ρ.re = 1 / 2 := by
  have hz := (mem_cutoff.mp hρ).1
  exact riemannHypothesis_iff_strip_zeros_on_line.mp hRH ρ hz.1 hz.2.1 hz.2.2

/-- No symmetry of the weights, height regularity, or restriction on u. -/
theorem weighted_transfer_of_rh (hRH : RiemannHypothesis) (T u : ℝ) (w : ℂ → ℂ) :
    weightedLandauSum T u w = weightedOrdinateSum T u w := by
  unfold weightedLandauSum weightedOrdinateSum ActualZeroOrdinate.sum
  apply Finset.sum_congr rfl
  intro ρ hρ
  dsimp only
  rw [exp_centered_eq, cutoff_on_line hRH hρ, sub_self, mul_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one]

theorem raw_transfer_of_rh (hRH : RiemannHypothesis) (T u : ℝ) :
    landauSum T u = ordinateSum T u := by
  simpa only [weightedLandauSum, weightedOrdinateSum, one_mul, landauSum, ordinateSum]
    using weighted_transfer_of_rh hRH T u (fun _ => 1)

/-- Exact signed reading rotated about an arbitrary center. -/
def rotatedReading (T u c : ℝ) : ℝ :=
  (phase u (-c) * (landauSum T u - ordinateSum T u)).re

theorem rotatedReading_eq (T u c : ℝ) :
    rotatedReading T u c = realSum T (fun ρ =>
      Real.cos (u * (ρ.im - c)) * (Real.cosh (u * (ρ.re - 1 / 2)) - 1)) := by
  classical
  rw [rotatedReading, exact_signed_correction, sub_sub_cancel, coshCorrection,
    sum_eq_copies, realSum_eq_copies, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he (t : ℝ) : phase u (-c) * phase u t = phase u (t - c) := by
    rw [phase, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, he]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, mul_zero, sub_zero]
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- The full open semicircle |u| T < π is available, with either frequency sign. -/
theorem midpoint_lower {T u a : ℝ} (ha : a < Real.pi / 2) (hu : |u| * T ≤ 2 * a) :
    horizontalEnergy T * (Real.cos a / 2 * u ^ 2) ≤ rotatedReading T u (T / 2) := by
  rw [rotatedReading_eq, horizontalEnergy, ← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  obtain ⟨_, hp, ht⟩ := mem_cutoff.mp hρ
  have hdist : |ρ.im - T / 2| ≤ T / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hangle : |u * (ρ.im - T / 2)| ≤ a := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hdist (abs_nonneg u)).trans (by linarith)
  have hc : Real.cos a ≤ Real.cos (u * (ρ.im - T / 2)) := by
    rw [← Real.cos_abs (u * (ρ.im - T / 2))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
  have hca : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (u * (ρ.im - T / 2)), Real.pi_pos], ha⟩
  have hq := Real.sq_div_two_le_cosh_sub_one (u * (ρ.re - 1 / 2))
  calc
    _ = Real.cos a * ((u * (ρ.re - 1 / 2)) ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul hc hq (by positivity) (hca.le.trans hc)

theorem midpoint_sandwich {T u a : ℝ} (ha : a < Real.pi / 2) (hu : |u| * T ≤ 2 * a) :
    horizontalEnergy T * (Real.cos a / 2 * u ^ 2) ≤ rotatedReading T u (T / 2) ∧
    rotatedReading T u (T / 2) ≤ ‖landauSum T u - ordinateSum T u‖ ∧
    ‖landauSum T u - ordinateSum T u‖ ≤
      (u ^ 2 * Real.exp (|u| / 2)) * horizontalEnergy T := by
  refine ⟨midpoint_lower ha hu, ?_, ?_⟩
  · unfold rotatedReading
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, phase_norm, one_mul])
  · rw [norm_sub_rev]
    exact ordinate_landau_error T u

/-- One freely chosen nonzero frequency at each selected height suffices.
Only the upper side of the real reading is tested. -/
theorem rh_iff_midpoint {a : ℝ} (ha : 0 < a) (hap : a < Real.pi / 2) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ T u : ℝ, B ≤ T ∧ 1 ≤ T ∧ u ≠ 0 ∧ |u| * T ≤ 2 * a ∧
        rotatedReading T u (T / 2) < ε * u ^ 2 := by
  constructor
  · intro h ε hε B
    let T := max B 1
    have ht : 1 ≤ T := le_max_right _ _
    have htp : 0 < T := by linarith
    have hp : 0 < a / T := by positivity
    refine ⟨T, a / T, le_max_left _ _, ht, hp.ne', ?_, ?_⟩
    · rw [abs_of_pos hp, div_mul_cancel₀ _ htp.ne']
      linarith
    · simp only [rotatedReading, raw_transfer_of_rh h, sub_self, mul_zero, Complex.zero_re]
      positivity
  · intro h
    rw [riemannHypothesis_iff_cofinal_horizontalEnergy_small]
    intro ε hε B
    have hc : 0 < Real.cos a :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hap⟩
    obtain ⟨T,u,hB,_,hu,hw,hr⟩ := h (ε * (Real.cos a / 2)) (by positivity) B
    refine ⟨T, hB, ?_⟩
    have hl := (midpoint_lower hap hw).trans_lt hr
    rw [mul_assoc ε] at hl
    exact lt_of_mul_lt_mul_right hl (by positivity)

/-- A single fixed nonzero frequency works if every cutoff is observed.
Equal ordinates add rather than cancel in the jump. -/
theorem rh_iff_one_frequency {u : ℝ} (hu : u ≠ 0) :
    RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → landauSum T u = ordinateSum T u := by
  refine ⟨fun h T _ => raw_transfer_of_rh h T u, ?_⟩
  intro h
  have hz (T : ℝ) (ht : 0 < T) : coshCorrection T u = 0 := by
    have he := h T ht
    rw [exact_signed_correction] at he
    calc
      _ = landauSum T u - (landauSum T u - coshCorrection T u) := (sub_sub_cancel _ _).symm
      _ = 0 := by rw [← he, sub_self]
  rw [riemannHypothesis_iff_cofinal_horizontalEnergy_small]
  intro ε hε B
  refine ⟨B, le_rfl, ?_⟩
  apply lt_of_eq_of_lt _ hε
  apply (horizontalEnergy_eq_zero_iff B).mpr
  intro ρ hρ
  obtain ⟨h0,hp,_⟩ := mem_cutoff.mp hρ
  obtain ⟨S,hS⟩ := exists_before hp
  have hj := jump_atom hS (mem_cutoff.mpr ⟨h0,hp,le_rfl⟩ : ρ ∈ cutoff ρ.im) rfl u
  rw [hz _ hp, hz S (by linarith [hS.1]), sub_self, norm_zero] at hj
  have hq := (Real.sq_div_two_le_cosh_sub_one _).trans hj
  by_contra hn
  have hne := mul_ne_zero hu (abs_ne_zero.mpr (sub_ne_zero.mpr hn))
  exact (not_lt.mpr hq) (by positivity)

theorem all_bands_of_rh (hRH : RiemannHypothesis) (α : ℝ) (g : ℝ → ℝ) :
    InBand α g correction := by
  intro ε hε
  exact Eventually.of_forall fun T k _ => by
    simpa only [correction, raw_transfer_of_rh hRH, sub_self, zero_div, norm_zero] using hε

theorem boundary_of_rh (hRH : RiemannHypothesis) : BoundaryEscape :=
  escape_of_one_scale zero_lt_one (all_bands_of_rh hRH 1 _)

theorem common_endpoint_of_rh (hRH : RiemannHypothesis) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E = 0 ∧
      ∀ α : ℝ, 0 < α → α ∉ E →
        NonzeroBand α (fun _ => 0) ordinate ∧ NonzeroBand α (fun _ => 0) landau := by
  obtain ⟨E, he, hd, h⟩ := ordinate_exceptional_zero
  refine ⟨E, he, hd, fun α ha haE => ⟨h α ha haE, ?_⟩⟩
  simpa only [NonzeroBand, landau, raw_transfer_of_rh hRH, ordinate] using h α ha haE

open Lean in
run_cmd do
  for decl in [``weighted_transfer_of_rh,
               ``midpoint_sandwich,
               ``rh_iff_midpoint,
               ``rh_iff_one_frequency,
               ``boundary_of_rh,
               ``common_endpoint_of_rh] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HorizontalCircle
