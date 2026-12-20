import RiemannResearch.Analysis.HardyOddWindow
import RiemannResearch.Analysis.HardyZPackedDetector

/-! Paired analytic orders from a derivative test on all zero occurrences.
The response may be signed. Its second moment uses the same occurrence law
as its mean. There is no hypothesis on distinct gaps or pair correlation. -/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate SingletonWindowDensity
open Zeta23.XiPrime (sline sline_re sline_im sline_ne_one)
open RiemannResearch.RH.ParetoHorizontalZeroBridge
open ActualZeroHorizontalEnergy MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate

/-- The extra term charges each odd multiple once, beyond its paired copies. -/
theorem paired_budget_RH (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop,
      2 * (criticalPairs T : ℝ) + oddMultiple T ≤ 0.32749796881 * (Ncount 0 T : ℝ) := by
  obtain ⟨U,hU⟩ := packed_cumulative _ (sub_pos.mpr packed_decimal)
  filter_upwards [eventually_ge_atTop U] with T ht
  have h := hU T ht
  rw [← simpleCount_N0simple, sub_sub_cancel] at h
  have he : (Ncount 0 T : ℝ) = simpleCriticalCount T + (oddMultiple T : ℝ) +
      2 * (criticalPairs T : ℝ) := by
    exact_mod_cast (count_split_RH rh T).trans (by rw [reversals_split])
  linarith

theorem paired_ceiling_RH (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, (criticalPairs T : ℝ) / (Ncount 0 T : ℝ) ≤ 0.163748984405 := by
  filter_upwards [paired_budget_RH rh,eventually_count_pos] with T h hn
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  linarith only [h, Nat.cast_nonneg (α := ℝ) (oddMultiple T)]

def response (M : ℂ → ℂ) (z : ℂ) : ℝ := (M z * deriv riemannZeta z).re

def loss (T : ℝ) (M : ℂ → ℂ) (a : ℝ) :=
  ∑ z ∈ cutoff T, (zeroMult z : ℝ) * (1 - a * response M z)^2

def first (T : ℝ) (M : ℂ → ℂ) :=
  ∑ z ∈ cutoff T, (zeroMult z : ℝ) * response M z

def second (T : ℝ) (M : ℂ → ℂ) :=
  ∑ z ∈ cutoff T, (zeroMult z : ℝ) * (response M z)^2

private theorem vanish {z : ℂ} (hz : z.re = 1/2) (hm : 2 ≤ zeroMult z) :
    deriv riemannZeta z = 0 := by
  have he : sline z.im = z := Complex.ext ((sline_re _).trans hz.symm) (sline_im _)
  have ha : AnalyticAt ℂ riemannZeta z := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (show z ≠ 1 from he ▸ sline_ne_one z.im))
  have ho : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta z := by
    by_cases ht : analyticOrderAt riemannZeta z = ⊤
    · rw [ht]; exact le_top
    calc
      _ ≤ (↑(zeroMult z) : ℕ∞) := Nat.cast_le.mpr hm
      _ = _ := ENat.natCast_toNat ht
  have hj := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ho
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hj 1 (by decide)

/-- Exact separation of unrecoverable occurrences and error on simple roots. -/
theorem loss_exact_RH (rh : RiemannHypothesis) (T : ℝ) (M : ℂ → ℂ) (a : ℝ) :
    loss T M a = 2 * (criticalPairs T : ℝ) + oddMultiple T +
      ∑ z ∈ simpleRows T, (1 - a * response M z)^2 := by
  classical
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  unfold loss criticalPairs oddMultiple simpleRows
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hl := hall T z hz
  by_cases hm : zeroMult z = 1
  · simp [hl,hm]
  · have hp := multiplicity_pos hz
    have hd := vanish hl (by omega)
    have he : (zeroMult z : ℝ) = 2 * ((zeroMult z / 2 : ℕ) : ℝ) +
        ((zeroMult z % 2 : ℕ) : ℝ) := by
      exact_mod_cast (show zeroMult z = 2 * (zeroMult z / 2) + zeroMult z % 2 by omega)
    simpa [hl,hm,response,hd] using he

theorem loss_quadratic (T : ℝ) (M : ℂ → ℂ) (a : ℝ) :
    loss T M a = (Ncount 0 T : ℝ) - 2*a * first T M + a^2 * second T M := by
  unfold loss first second
  rw [count_eq_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- A single global scalar is optimized without fitting at individual zeros. -/
theorem moment_bound_RH (rh : RiemannHypothesis) (T : ℝ) (M : ℂ → ℂ) :
    2 * (criticalPairs T : ℝ) + oddMultiple T ≤
      (Ncount 0 T : ℝ) - (first T M)^2 / second T M := by
  let a := first T M / second T M
  have h : loss T M a = (Ncount 0 T : ℝ) - (first T M)^2 / second T M := by
    rw [loss_quadratic]
    unfold a
    by_cases he : second T M = 0
    · simp [he]
    · field_simp
      <;> ring
  rw [← h, loss_exact_RH rh]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pairs_of_moments_RH (rh : RiemannHypothesis) (M : ℝ → ℂ → ℂ)
    (h : Tendsto (fun T => ((first T (M T))^2 / second T (M T)) / (Ncount 0 T : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (criticalPairs T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const 2
  norm_num at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun T => by positivity
  · filter_upwards [eventually_count_pos] with T ht
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr ht
    have hb := moment_bound_RH rh T (M T)
    have hx : 2 * (criticalPairs T : ℝ) ≤
        (Ncount 0 T : ℝ) - (first T (M T))^2 / second T (M T) := by
      linarith [Nat.cast_nonneg (α := ℝ) (oddMultiple T)]
    have hd := div_le_div_of_nonneg_right hx hp.le
    rw [sub_div, div_self hp.ne', mul_div_assoc] at hd
    linarith only [hd]

#print axioms paired_ceiling_RH
#print axioms loss_exact_RH
#print axioms pairs_of_moments_RH

end RiemannResearch.Analysis.CriticalSignDetector
