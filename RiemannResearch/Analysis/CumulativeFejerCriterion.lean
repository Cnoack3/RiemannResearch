import RiemannResearch.Analysis.ActualZeroTriangularIntegral
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.OrdinateCollisionRemainder

/-!
# A strict cumulative Fejér criterion in the plain occurrence normalization

Source: the user-requested cumulative strict Fejér upper bound. The exact
integral and finite collision certificates come from the imported modules.

The statistic is the plain, uncentered cumulative ordinate periodogram.
It has no Cauchy pair weight. Cycles bandwidth B is angular bandwidth 2πB.
The global conclusion intentionally includes both RH and analytic simplicity.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate

open ActualZeroOrdinate OrdinateCollisionCertificate

private theorem plain_sincSquared_tendsto_zero {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun R : ℝ => sincSquared R v) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto (fun R : ℝ => (4 / v ^ 2) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (4 / v ^ 2)
  apply squeeze_zero' (Eventually.of_forall fun R => sincSquared_nonneg R v) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  calc
    _ ≤ 4 / (R ^ 2 * v ^ 2) := sincSquared_le_inverse_square hR.ne' hv
    _ = _ := by field_simp [hR.ne', hv]

private theorem plain_sincSquared_tendsto_atom (v : ℝ) :
    Tendsto (fun R : ℝ => sincSquared R v) atTop
      (𝓝 (if v = 0 then (1 : ℝ) else 0)) := by
  by_cases hv : v = 0
  · subst v
    simp
  · simpa only [if_neg hv] using plain_sincSquared_tendsto_zero hv

theorem finiteBandEnergy_tendsto_actualCollision (T : ℝ) :
    Tendsto (finiteBandEnergy T) atTop (𝓝 (actualCollision T : ℝ)) := by
  classical
  unfold finiteBandEnergy sincEnergy kernelEnergy actualCollision occurrenceCollision
  push_cast
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  simpa only [sub_eq_zero] using
    plain_sincSquared_tendsto_atom (copyOrdinate T i - copyOrdinate T j)

theorem actualTriangularEnergy_tendsto_actualCollision (T : ℝ) :
    Tendsto (actualTriangularEnergy T) atTop (𝓝 (actualCollision T : ℝ)) := by
  refine (finiteBandEnergy_tendsto_actualCollision T).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (actualTriangularEnergy_eq_finiteBandEnergy T hR).symm

theorem plainTriangular_finite_certificate_iff (T : ℝ) :
    (∃ R : ℝ, 0 < R ∧ actualTriangularEnergy T R < (Ncount 0 T : ℝ) + 2) ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  constructor
  · rintro ⟨R, hR, hs⟩
    exact actualTriangular_certificate T hR hs
  · intro hall
    have hl := actualTriangularEnergy_tendsto_actualCollision T
    rw [(actualCollision_eq_count_iff T).mpr hall] at hl
    have h2 : (Ncount 0 T : ℝ) < (Ncount 0 T : ℝ) + 2 := by linarith
    exact ((eventually_gt_atTop (0 : ℝ)).and
      (hl.eventually (gt_mem_nhds h2))).exists

theorem cofinal_plainTriangular_iff_global :
    (∀ H : ℝ, ∃ T R : ℝ, H ≤ T ∧ 0 < R ∧
      actualTriangularEnergy T R < (Ncount 0 T : ℝ) + 2) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro h H ρ hρ
    obtain ⟨T, R, hHT, hR, hs⟩ := h H
    obtain ⟨hz, hpos, hheight⟩ := mem_cutoff.mp hρ
    exact actualTriangular_certificate T hR hs ρ
      (mem_cutoff.mpr ⟨hz, hpos, hheight.trans hHT⟩)
  · intro h H
    obtain ⟨R, hR, hs⟩ := (plainTriangular_finite_certificate_iff H).mpr (h H)
    exact ⟨H, R, le_rfl, hR, hs⟩

/-- Cycles convention: R = 2πB. For N(T)>0 this is the normalized
plain triangular average of |∑ exp(2π i ξ γ)|². -/
def normalizedCumulativeFejer (T B : ℝ) : ℝ :=
  actualTriangularEnergy T (2 * Real.pi * B) / (Ncount 0 T : ℝ)

theorem cofinal_normalizedCumulativeFejer_iff_global :
    (∀ H : ℝ, ∃ T B : ℝ, H ≤ T ∧ 0 < B ∧ 0 < Ncount 0 T ∧
      normalizedCumulativeFejer T B < 1 + 2 / (Ncount 0 T : ℝ)) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro h
    apply cofinal_plainTriangular_iff_global.mp
    intro H
    obtain ⟨T, B, hHT, hB, hN, hs⟩ := h H
    have hNR : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    refine ⟨T, 2 * Real.pi * B, hHT, by positivity, ?_⟩
    change actualTriangularEnergy T (2 * Real.pi * B) / (Ncount 0 T : ℝ) <
      1 + 2 / (Ncount 0 T : ℝ) at hs
    have hm := (div_lt_iff₀ hNR).mp hs
    simpa only [add_mul, one_mul, div_mul_cancel₀ _ hNR.ne'] using hm
  · intro h H
    have hall := MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mpr h
    obtain ⟨T, hHT, hN⟩ := ((eventually_ge_atTop H).and eventually_count_pos).exists
    obtain ⟨R, hR, hs⟩ := (plainTriangular_finite_certificate_iff T).mpr (hall T)
    have hNR : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    refine ⟨T, R / (2 * Real.pi), hHT, div_pos hR (by positivity), hN, ?_⟩
    have hscale : 2 * Real.pi * (R / (2 * Real.pi)) = R := by
      field_simp [Real.pi_ne_zero]
    change actualTriangularEnergy T (2 * Real.pi * (R / (2 * Real.pi))) /
      (Ncount 0 T : ℝ) < 1 + 2 / (Ncount 0 T : ℝ)
    rw [hscale]
    apply (div_lt_iff₀ hNR).mpr
    simpa only [add_mul, one_mul, div_mul_cancel₀ _ hNR.ne'] using hs

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
