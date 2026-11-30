import RiemannResearch.Analysis.InclusiveCriticalLineDensity
import RiemannResearch.Analysis.MontgomeryMacroscopicGapSecondTerm
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A unit-coefficient slope-two bound close to the critical line

Reflection supplies a finite-height certificate from the counted off-line mass.
The secondary cumulative Riemann--von Mangoldt term extends the closed
microscopic radius by a term of order 1/log T in the rescaled coordinate.
The separate critical-line proportion argument uses Pratt--Robles--Zaharescu--
Zeindler, section 8, DOI 10.1007/s40687-019-0199-8, as an explicit premise.
These estimates concern the actual zero occurrences with analytic multiplicity.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open MontgomeryPositiveGap DyadicZeroWasserstein

private theorem slopeTwo_power (T σ : ℝ) (hT : 0 < T) :
    T ^ (2 * (1 - σ)) * Real.log T =
      (T * Real.log T) * Real.exp (-2 * ((σ - 1 / 2) * Real.log T)) := by
  rw [show 2 * (1 - σ) = 1 - 2 * (σ - 1 / 2) by ring,
    selberg_power_kernel_eq_exp T 2 σ hT]
  rw [show -(2 * Real.log T) * (σ - 1 / 2) = -2 * ((σ - 1 / 2) * Real.log T) by ring]

/-- A finite-height certificate for a unit coefficient. Its only mass is the
number of off-line occurrences, counting both reflected sides. -/
theorem slopeTwo_unit_of_offline_budget {T σ : ℝ} (hT : 1 < T) (hσ : 1 / 2 < σ)
    (hbudget : ((Ncount 0 T : ℝ) - rightBoundaryCount T (1 / 2)) *
        Real.exp (2 * ((σ - 1 / 2) * Real.log T)) ≤ 2 * (T * Real.log T)) :
    rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ)) * Real.log T := by
  rw [slopeTwo_power T σ (zero_lt_one.trans hT)]
  let v := 2 * ((σ - 1 / 2) * Real.log T)
  have h := (mul_le_mul_of_nonneg_right (twice_inclusive_count_le_off_line hσ T)
    (Real.exp_pos v).le).trans hbudget
  have h' : rightInclusiveCount T σ * Real.exp v ≤ T * Real.log T := by linarith
  have h'' := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-v)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h''
  simpa only [v, neg_mul] using h''

/-- The measured off-line mass gives the entire positive displacement range
of this finite-height certificate. -/
theorem slopeTwo_unit_of_measured_radius {T σ : ℝ} (hT : 1 < T) (hσ : 1 / 2 < σ)
    (hm : 0 < (Ncount 0 T : ℝ) - rightBoundaryCount T (1 / 2))
    (hr : 2 * ((σ - 1 / 2) * Real.log T) ≤
      Real.log (2 * (T * Real.log T) / ((Ncount 0 T : ℝ) - rightBoundaryCount T (1 / 2)))) :
    rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ)) * Real.log T := by
  apply slopeTwo_unit_of_offline_budget hT hσ
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have he := Real.exp_le_exp.mpr hr
  rw [Real.exp_log (div_pos (by positivity) hm)] at he
  simpa only [mul_comm] using (le_div_iff₀ hm).mp he

private theorem unit_at_half :
    ∀ᶠ T : ℝ in atTop, rightInclusiveCount T (1 / 2) ≤
      T ^ (2 * (1 - (1 / 2 : ℝ))) * Real.log T := by
  have hc : 1 / (2 * Real.pi) < 1 := (div_lt_iff₀ (by positivity)).mpr
    (by linarith [Real.pi_gt_three])
  filter_upwards [eventually_count_le_log_of_lt hc] with T h
  norm_num only at *
  simpa using (rightInclusiveCount_le_count T (1 / 2)).trans h

/-- At every sufficiently large height, with one uniform coefficient equal
to one, slope two reaches the closed microscopic radius log(4π)/2, plus a
second-order correction h / log T for each h < (1 + log(2π))/2. -/
theorem eventually_slopeTwo_unit_microscopic {h : ℝ}
    (hh : 2 * h < 1 + Real.log (2 * Real.pi)) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ →
      (σ - 1 / 2) * Real.log T ≤ Real.log (4 * Real.pi) / 2 + h / Real.log T →
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ)) * Real.log T := by
  have hlim := log_mul_count_ratio_sub_one actual_cumulativeRvM
  have hcut := hlim.eventually_lt_const (show -(1 + Real.log (2 * Real.pi)) < -(2 * h) by
    linarith)
  filter_upwards [hcut, unit_at_half, eventually_gt_atTop (1 : ℝ)] with T hN hhalf hT
  intro σ hσ hwidth
  rcases eq_or_lt_of_le hσ with heq | hpos
  · simpa only [← heq] using hhalf
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hratio : (Ncount 0 T : ℝ) / unfoldedCutoff T ≤ 1 + (-(2 * h)) / Real.log T := by
    have hx : (Ncount 0 T : ℝ) / unfoldedCutoff T - 1 ≤ (-(2 * h)) / Real.log T :=
      (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hN.le)
    linarith
  have hexp : (Ncount 0 T : ℝ) ≤ Real.exp (-(2 * h) / Real.log T) * unfoldedCutoff T := by
    apply (div_le_iff₀ hD).mp
    have hz := Real.add_one_le_exp (-(2 * h) / Real.log T)
    exact hratio.trans (by linarith)
  have hangle : Real.exp (-(2 * h) / Real.log T) / (4 * Real.pi) ≤
      Real.exp (-2 * ((σ - 1 / 2) * Real.log T)) := by
    have hx : -(2 * h) / Real.log T - Real.log (4 * Real.pi) ≤
        -2 * ((σ - 1 / 2) * Real.log T) := calc
      _ = -2 * (Real.log (4 * Real.pi) / 2 + h / Real.log T) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hwidth (by norm_num)
    have he := Real.exp_le_exp.mpr hx
    rwa [Real.exp_sub, Real.exp_log (by positivity : 0 < 4 * Real.pi)] at he
  have hraw := twice_inclusive_count_le_off_line hpos T
  have hn := rightBoundaryCount_nonneg T (1 / 2)
  rw [slopeTwo_power T σ ht]
  calc
    rightInclusiveCount T σ ≤ (Ncount 0 T : ℝ) / 2 := by linarith
    _ ≤ (Real.exp (-(2 * h) / Real.log T) * unfoldedCutoff T) / 2 :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    _ = (T * Real.log T) * (Real.exp (-(2 * h) / Real.log T) / (4 * Real.pi)) := by
      unfold unfoldedCutoff
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hangle (mul_nonneg ht.le hl.le)

/-- A lower critical-line proportion expands the fixed microscopic radius.
The displayed strict product condition is equivalent, for κ < 1, to
A < log(4π/(1-κ))/2. -/
theorem eventually_slopeTwo_unit_of_line_proportion {κ A : ℝ}
    (hline : CriticalLineProportionAtLeast κ) (hκ : κ ≤ 1)
    (hA : (1 - κ) * Real.exp (2 * A) < 4 * Real.pi) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ → (σ - 1 / 2) * Real.log T ≤ A →
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ)) * Real.log T := by
  let ε := (4 * Real.pi / Real.exp (2 * A) - (1 - κ)) / 2
  have hex := Real.exp_pos (2 * A)
  have hε : 0 < ε := by
    dsimp [ε]
    linarith [(lt_div_iff₀ hex).mpr hA]
  have hgap : (1 - κ + ε) * Real.exp (2 * A) ≤ 4 * Real.pi := by
    apply (le_div_iff₀ hex).mp
    dsimp [ε]; linarith [(lt_div_iff₀ hex).mpr hA]
  have hlim := log_mul_count_ratio_sub_one actual_cumulativeRvM
  have hpos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hcut := hlim.eventually_lt_const (show -(1 + Real.log (2 * Real.pi)) < 0 by linarith)
  filter_upwards [hcut, hline ε hε, unit_at_half, eventually_gt_atTop (1 : ℝ)]
    with T hN hlineT hhalf hT
  intro σ hσ hwidth
  rcases eq_or_lt_of_le hσ with heq | hpos
  · simpa only [← heq] using hhalf
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hratio : (Ncount 0 T : ℝ) / unfoldedCutoff T - 1 ≤ 0 := by
    by_contra! hc
    exact (not_lt_of_ge (mul_pos hl hc).le) hN
  have hn : (Ncount 0 T : ℝ) ≤ unfoldedCutoff T := by
    have hu : (Ncount 0 T : ℝ) / unfoldedCutoff T ≤ 1 := by linarith
    simpa only [one_mul] using (div_le_iff₀ hD).mp hu
  have hm : (Ncount 0 T : ℝ) - rightBoundaryCount T (1 / 2) ≤
      (1 - κ + ε) * unfoldedCutoff T := calc
    _ ≤ (1 - κ + ε) * (Ncount 0 T : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by linarith)
  have hmpos : 0 ≤ (1 - κ + ε) * unfoldedCutoff T := by
    exact mul_nonneg (by linarith) hD.le
  apply slopeTwo_unit_of_offline_budget hT hpos
  calc
    _ ≤ ((1 - κ + ε) * unfoldedCutoff T) *
        Real.exp (2 * ((σ - 1 / 2) * Real.log T)) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ ((1 - κ + ε) * unfoldedCutoff T) * Real.exp (2 * A) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hmpos
    _ = unfoldedCutoff T * ((1 - κ + ε) * Real.exp (2 * A)) := by ring
    _ ≤ unfoldedCutoff T * (4 * Real.pi) := mul_le_mul_of_nonneg_left hgap hD.le
    _ = _ := by
      unfold unfoldedCutoff
      field_simp [Real.pi_ne_zero]
      ring

end RiemannResearch.Analysis.ActualZeroOrdinate
