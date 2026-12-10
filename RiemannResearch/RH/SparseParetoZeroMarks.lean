import RiemannResearch.RH.SparseParetoZeroQuadrature
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.RH.MellinDPPIntensity
import RiemannResearch.RH.RealZetaNonvanishing

/-! # The horizontal mark in rank-one zero quadrature

With the actual occurrences and macroscopic unfolding of
`SparseParetoZeroQuadrature`, multiplying each occurrence weight by
`cosh (u * (Re ρ - 1/2))` changes the rank-one determinant by an exact sum.
The conductor-two feature at the limiting coordinate of every fixed zero
is nonzero. Arbitrarily small unnormalized differences therefore detect
each individual positive zero. The smallness estimate is the RH obligation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open RiemannResearch.Analysis.MontgomeryFormFactor
open MellinFrequency

/-- Every fixed positive ordinate approaches a nonvanishing first-mode value. -/
theorem first_feature_at_origin_ne_zero : feature 0 0 ≠ 0 := by
  have hz : riemannZeta (criticalPoint 0) ≠ 0 := by
    simpa [criticalPoint] using
      RiemannResearch.RH.riemannZeta_ofReal_ne_zero (1/2) (by norm_num) (by norm_num)
  have he : zetaEnvelope 0 ≠ 0 := div_ne_zero hz (criticalPoint_ne_zero 0)
  rw [feature, index_zero, modeFeature_zero_formula]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne'))
    (mul_ne_zero he (residueSymbol_zero_ne_zero 0))

/-- The excess retains every multiplicity and the actual squared mode. -/
def markedMass (T u : ℝ) : ℝ :=
  realSum T (fun ρ => coshDefect u ρ * ‖feature 0 (ρ.im / T)‖ ^ 2)

private theorem rank_one_hole (T : ℝ) (a : ℂ → ℝ) :
    (occurrenceDet 1 T (-1) a).re =
      1 - (1 / (2 * Real.pi)) * ((Ncount 0 T : ℝ)⁻¹ *
        ∑ c : Copies T, a c.1.val * ‖feature 0 (copyOrdinate T c / T)‖ ^ 2) := by
  have hs (v : ℂ) : conj v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpow (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp [occurrenceDet, occurrenceGram, hs, hpow, Complex.re_sum, Complex.mul_re, sub_eq_add_neg]

/-- The unmarked minus marked determinant at the hole parameter has an exact
positive numerator. Both Gram matrices use identical sampled heights. -/
theorem rank_one_marked_difference (T u : ℝ) :
    (occurrenceDet 1 T (-1) 1).re -
      (occurrenceDet 1 T (-1) (fun ρ => Real.cosh (u * (ρ.re - 1/2)))).re =
      (1 / (2 * Real.pi)) * ((Ncount 0 T : ℝ)⁻¹ * markedMass T u) := by
  rw [rank_one_hole, rank_one_hole, markedMass, realSum_eq_copies]
  have hmark (ρ : ℂ) : Real.cosh (u * (ρ.re - 1/2)) = 1 + coshDefect u ρ := by
    unfold coshDefect
    ring
  simp only [hmark, Pi.one_apply, add_mul, one_mul, Finset.sum_add_distrib, copyOrdinate]
  ring

/-- Removing the empirical normalization gives the exact mark mass, also
at empty cutoffs. -/
theorem scaled_marked_difference (T u : ℝ) :
    (2 * Real.pi * (Ncount 0 T : ℝ)) * ((occurrenceDet 1 T (-1) 1).re -
      (occurrenceDet 1 T (-1) (fun ρ => Real.cosh (u * (ρ.re - 1/2)))).re) =
      markedMass T u := by
  rw [rank_one_marked_difference]
  by_cases h : Ncount 0 T = 0
  · haveI : IsEmpty (Copies T) := Fintype.card_eq_zero_iff.mp ((card_copies T).trans h)
    simp [h, markedMass, realSum_eq_copies]
  · have hn : (Ncount 0 T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    field_simp [Real.pi_ne_zero, hn]

/-- A single zero bounds the full nonnegative difference from below, with
its analytic multiplicity. -/
theorem single_charge_le_markedMass {T : ℝ} (u : ℝ) {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    singleCharge u ρ * ‖feature 0 (ρ.im / T)‖ ^ 2 ≤ markedMass T u := by
  simp only [markedMass, realSum, singleCharge, mul_assoc]
  exact Finset.single_le_sum (f := fun z : ℂ => (zeroMult z : ℝ) *
    (coshDefect u z * ‖feature 0 (z.im / T)‖ ^ 2))
    (fun z _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (coshDefect_nonneg u z)
      (sq_nonneg _))) hρ

/-- The existing arithmetic horizontal-energy bound yields a quantitative
rate after dividing the entire marked mass by height. -/
theorem markedMass_div_height_isBigO (u : ℝ) :
    Asymptotics.IsBigO atTop (fun T : ℝ => markedMass T u / T) horizontalLogRate := by
  have hc : Continuous (fun x => ‖feature 0 x‖ ^ 2) := (modeFeature_continuous (index 0)).norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image hc.continuousOn
  have hrel : Asymptotics.IsBigO atTop (fun T : ℝ => markedMass T u / T)
      (fun T => horizontalEnergy T / T) := by
    apply Asymptotics.IsBigO.of_bound (|C| * (4 * (Real.cosh (|u|/2) - 1)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hnon : 0 ≤ markedMass T u := realSum_nonneg T _
      (fun ρ _ => mul_nonneg (coshDefect_nonneg u ρ) (sq_nonneg _))
    have hcomp : markedMass T u ≤ |C| * coshMass T u := by
      rw [markedMass, coshMass, realSum_eq_copies, realSum_eq_copies, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      have hm := mem_cutoff.mp c.1.property
      have hx : c.1.val.im / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hm.2.1.le hT.le, (div_le_one hT).mpr hm.2.2⟩
      exact (mul_le_mul_of_nonneg_left ((hC ⟨_, hx, rfl⟩).trans (le_abs_self C))
        (coshDefect_nonneg u c.1.val)).trans_eq (mul_comm _ _)
    have hmass := hcomp.trans (mul_le_mul_of_nonneg_left (coshMass_le_horizontalEnergy_sharp T u)
      (abs_nonneg C))
    rw [Real.norm_of_nonneg (div_nonneg hnon hT.le),
      Real.norm_of_nonneg (div_nonneg (horizontalEnergy_nonneg T) hT.le)]
    simpa only [mul_div_assoc, mul_assoc] using div_le_div_of_nonneg_right hmass hT.le
  exact hrel.trans horizontalEnergy_div_height_isBigO_loglog_sq_div_log

theorem markedMass_div_height_tendsto_zero (u : ℝ) :
    Tendsto (fun T : ℝ => markedMass T u / T) atTop (𝓝 0) :=
  (markedMass_div_height_isBigO u).trans_tendsto horizontalLogRate_tendsto_zero

/-- This criterion uses absolute, unnormalized mass. It requires only a
cofinal subsequence of small values at one fixed nonzero mark frequency. -/
theorem cofinal_markedMass_iff_RH {u : ℝ} (hu : u ≠ 0) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T ≥ H, markedMass T u < ε) ↔ RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hcrit.mp
    intro H ρ hρ
    by_contra hn
    have hp : 0 < singleCharge u ρ :=
      mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ)) (coshDefect_pos hu hn)
    let L := singleCharge u ρ * ‖feature 0 0‖ ^ 2
    have hL : 0 < L := mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr first_feature_at_origin_ne_zero))
    have hx : Tendsto (fun T : ℝ => ρ.im / T) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul ρ.im
    have hc : Continuous (feature 0) := modeFeature_continuous (index 0)
    have hlim : Tendsto (fun T : ℝ => singleCharge u ρ * ‖feature 0 (ρ.im / T)‖ ^ 2)
        atTop (𝓝 L) := (((hc.tendsto 0).comp hx).norm.pow 2).const_mul _
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_const_lt (half_lt_self hL))
    obtain ⟨T, hT, hsmall⟩ := h (L / 2) (half_pos hL) (max H B)
    have hlo := single_charge_le_markedMass u
      (cutoff_subset_of_le ((le_max_left H B).trans hT) hρ)
    exact (not_lt_of_ge (hB T ((le_max_right H B).trans hT)).le) (hlo.trans_lt hsmall)
  · intro h ε hε H
    refine ⟨H, le_rfl, ?_⟩
    have hzero : markedMass H u = 0 := by
      unfold markedMass realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      dsimp only
      rw [(coshDefect_eq_zero_iff hu ρ).mpr (hcrit.mpr h H ρ hρ), zero_mul, mul_zero]
    simpa only [hzero] using hε

/-- The same RH test stated directly for signed determinants of the sampled matrices. -/
theorem cofinal_scaled_determinant_iff_RH {u : ℝ} (hu : u ≠ 0) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T ≥ H, (2 * Real.pi * (Ncount 0 T : ℝ)) *
      ((occurrenceDet 1 T (-1) 1).re -
        (occurrenceDet 1 T (-1) (fun ρ => Real.cosh (u * (ρ.re - 1/2)))).re) < ε) ↔
      RiemannHypothesis := by
  simpa only [scaled_marked_difference] using cofinal_markedMass_iff_RH hu

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
