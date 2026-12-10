import RiemannResearch.Analysis.PositiveOccupationOperator
import RiemannResearch.RH.MellinMontgomeryFourierBand

/-!
# Positive occupations retain the exact Montgomery-band probe bounds

Use the actual public unfolded orthonormal family from
`MellinMontgomeryFourierBand`, with center T and its unchanged gauge.
Every occupation sequence in [0,1], including non-summable sequences, gives
a bounded positive operator on that same space. Its positive-band probe
energy is at most `8 / log T`, and it annihilates the centered sine probe.
The proof passes the existing finite-rank arithmetic estimate to the
positive coefficient series. No configuration law or gauge classification
is asserted.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency.MontgomeryBand
open RiemannResearch.Analysis

def occupationOperator (T : ℝ) (hT : 1 < T) (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) : UnitBand.Space →L[ℂ] UnitBand.Space :=
  PositiveOccupation.operator (unfoldedMode T hT) (unfoldedMode_orthonormal T hT)
    θ hθ0 hθ1

private theorem projection_coefficient_energy (n : ℕ) (T : ℝ) (hT : 1 < T) :
    ‖unfoldedProjection n T hT positiveBandProbe‖ ^ 2 =
      ∑ j : Fin n, ‖inner ℂ (unfoldedMode T hT j.val) positiveBandProbe‖ ^ 2 := by
  let v := fun j : Fin n => unfoldedMode T hT j.val
  let b := fun j : Fin n => inner ℂ (v j) positiveBandProbe
  have ho : Orthonormal ℂ v := (unfoldedMode_orthonormal T hT).comp Fin.val
    (fun _ _ h => Fin.ext h)
  have hid := congrArg Complex.re (ho.inner_sum b b Finset.univ)
  have hsq (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hself (z : UnitBand.Space) : (inner ℂ z z).re = ‖z‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) z
  simp only [hself, Complex.re_sum, hsq] at hid
  rw [unfoldedProjection_apply]
  exact hid

private theorem weighted_probe_prefix_le (θ : ℕ → ℝ) (hθ1 : ∀ j, θ j ≤ 1)
    (n : ℕ) (T : ℝ) (hT : 1 < T) :
    (∑ j ∈ Finset.range n, θ j * ‖inner ℂ (unfoldedMode T hT j) positiveBandProbe‖ ^ 2) ≤
      8 / Real.log T := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖inner ℂ (unfoldedMode T hT j) positiveBandProbe‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hθ1 j)
          (sq_nonneg (‖inner ℂ (unfoldedMode T hT j) positiveBandProbe‖))
    _ = ∑ j : Fin n, ‖inner ℂ (unfoldedMode T hT j.val) positiveBandProbe‖ ^ 2 :=
      (Fin.sum_univ_eq_sum_range
        (fun j => ‖inner ℂ (unfoldedMode T hT j) positiveBandProbe‖ ^ 2) n).symm
    _ = ‖unfoldedProjection n T hT positiveBandProbe‖ ^ 2 :=
      (projection_coefficient_energy n T hT).symm
    _ ≤ _ := positiveBandProbe_energy_le n T hT

/-- The same arithmetic probe estimate holds for every admissible all-mode
occupation sequence, with no global trace-summability hypothesis. -/
theorem occupation_positiveBandProbe_quadratic_le (T : ℝ) (hT : 1 < T)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    (inner ℂ positiveBandProbe
      (occupationOperator T hT θ hθ0 hθ1 positiveBandProbe)).re ≤ 8 / Real.log T := by
  rw [occupationOperator, PositiveOccupation.operator_quadratic, SquareSummableSynthesis.norm_sq]
  change (∑' j, ‖inner ℂ (PositiveOccupation.column (unfoldedMode T hT) θ j)
    positiveBandProbe‖ ^ 2) ≤ _
  have hs := PositiveOccupation.column_inner_sq_summable (unfoldedMode T hT)
    (unfoldedMode_orthonormal T hT) θ hθ0 hθ1 positiveBandProbe
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  simp_rw [PositiveOccupation.column_inner_norm_sq (unfoldedMode T hT) θ hθ0]
  exact weighted_probe_prefix_le θ hθ1 n T hT

theorem occupation_positiveBandProbe_energy_le (T : ℝ) (hT : 1 < T)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    ‖occupationOperator T hT θ hθ0 hθ1 positiveBandProbe‖ ^ 2 ≤ 8 / Real.log T := by
  let B : UnitBand.Space →L[ℂ] SquareSummableSynthesis.Coeff ℕ :=
    PositiveOccupation.analysis (unfoldedMode T hT) (unfoldedMode_orthonormal T hT)
      θ hθ0 hθ1
  let S : SquareSummableSynthesis.Coeff ℕ →L[ℂ] UnitBand.Space :=
    PositiveOccupation.synthesis (unfoldedMode T hT) (unfoldedMode_orthonormal T hT)
      θ hθ0 hθ1
  let a : SquareSummableSynthesis.Coeff ℕ := B positiveBandProbe
  have hS : ‖S‖ ≤ 1 := PositiveOccupation.synthesis_norm_le_one (unfoldedMode T hT)
    (unfoldedMode_orthonormal T hT) θ hθ0 hθ1
  have hnorm : ‖S a‖ ≤ ‖a‖ := by
    calc
      ‖S a‖ ≤ ‖S‖ * ‖a‖ := S.le_opNorm a
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg a)
      _ = ‖a‖ := one_mul _
  have he := occupation_positiveBandProbe_quadratic_le T hT θ hθ0 hθ1
  rw [occupationOperator, PositiveOccupation.operator_quadratic] at he
  change ‖a‖ ^ 2 ≤ 8 / Real.log T at he
  change ‖S a‖ ^ 2 ≤ 8 / Real.log T
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm).trans he

private theorem mode_sineProbe_inner (T : ℝ) (hT : 1 < T) (j : ℕ) :
    inner ℂ (unfoldedMode T hT j) sineProbe = 0 := by
  let v := fun i : Fin (j + 1) => unfoldedMode T hT i.val
  have ho : Orthonormal ℂ v := (unfoldedMode_orthonormal T hT).comp Fin.val
    (fun _ _ h => Fin.ext h)
  have h := congrArg (fun f => inner ℂ (unfoldedMode T hT j) f)
    (unfoldedProjection_probe (j + 1) T hT)
  rw [unfoldedProjection_apply, inner_zero_right] at h
  exact (ho.inner_right_fintype (fun i => inner ℂ (v i) sineProbe) (Fin.last j)).symm.trans h

theorem occupationOperator_sineProbe (T : ℝ) (hT : 1 < T) (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    occupationOperator T hT θ hθ0 hθ1 sineProbe = 0 := by
  apply (PositiveOccupation.operator_eq_zero_iff_analysis (unfoldedMode T hT)
    (unfoldedMode_orthonormal T hT) θ hθ0 hθ1 sineProbe).2
  apply lp.ext
  funext j
  change inner ℂ (PositiveOccupation.column (unfoldedMode T hT) θ j) sineProbe = 0
  simp only [PositiveOccupation.column, inner_smul_left, mode_sineProbe_inner, mul_zero]

end RiemannResearch.RH.Pareto.MellinFrequency.MontgomeryBand
