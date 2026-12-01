/-
Copyright (c) 2026 RiemannResearch contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualSelbergTransitionWindow

/-!
# The least height-uniform loss at the Baluyot endpoint

Baluyot, Theorem 1.2.1, gives a single logarithm for each fixed density
slope strictly below 8/7. Constants may depend on the slope. Over all
physical heights and strikes up to v, take the supremum of the ratio
to the endpoint kernel, with a floor of one. This least monotone
loss is finite without the subcritical theorem. The subcritical family is
equivalent to subexponential growth of the loss in the strike. A bounded
loss is equivalent to the endpoint itself.
-/

noncomputable section
open Filter Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The microscopic displacement of the abscissa at physical height T. -/
def densityStrike (T σ : ℝ) : ℝ := (σ - 1 / 2) * Real.log T

private def kernel (q T σ : ℝ) : ℝ :=
  T ^ (1 - q * (σ - 1 / 2)) * Real.log T

private theorem kernel_pos (q : ℝ) {T : ℝ} (hT : 2 ≤ T) (σ : ℝ) :
    0 < kernel q T σ :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos (by linarith))

private theorem kernel_shift (q : ℝ) {T : ℝ} (hT : 2 ≤ T) (σ : ℝ) :
    kernel q T σ = Real.exp (((8 / 7) - q) * densityStrike T σ) *
      kernel (8 / 7) T σ := by
  have ht : 0 < T := by linarith
  unfold kernel densityStrike
  rw [show ((8 / 7 : ℝ) - q) * ((σ - 1 / 2) * Real.log T) =
    Real.log T * (((8 / 7) - q) * (σ - 1 / 2)) by ring, ← Real.rpow_def_of_pos ht]
  rw [show 1 - q * (σ - 1 / 2) =
    (((8 / 7) - q) * (σ - 1 / 2)) + (1 - (8 / 7) * (σ - 1 / 2)) by ring,
    Real.rpow_add ht]
  ring

/-- Inclusive zero count divided by the proposed endpoint kernel. -/
def endpointDensityRatio (T σ : ℝ) : ℝ :=
  rightInclusiveCount T σ / kernel (8 / 7) T σ

private theorem ratio_le_iff (q C : ℝ) {T : ℝ} (hT : 2 ≤ T) (σ : ℝ) :
    endpointDensityRatio T σ ≤ C * Real.exp (((8 / 7) - q) * densityStrike T σ) ↔
      rightInclusiveCount T σ ≤ C * T ^ (1 - q * (σ - 1 / 2)) * Real.log T := by
  unfold endpointDensityRatio
  rw [div_le_iff₀ (kernel_pos _ hT σ)]
  have he : (C * Real.exp (((8 / 7) - q) * densityStrike T σ)) * kernel (8 / 7) T σ =
      C * T ^ (1 - q * (σ - 1 / 2)) * Real.log T := by
    rw [mul_assoc, ← kernel_shift q hT σ]
    simp only [kernel, mul_assoc]
  rw [he]

private def endpointRatiosThrough (v : ℝ) : Set ℝ :=
  insert 1 {x | ∃ T σ : ℝ, 2 ≤ T ∧ σ ∈ Icc (1 / 2 : ℝ) 1 ∧
    densityStrike T σ ≤ v ∧ endpointDensityRatio T σ = x}

/-- The smallest height-uniform majorant, floored at one, through strike v. -/
def endpointStrikePenalty (v : ℝ) : ℝ := sSup (endpointRatiosThrough v)

private theorem ratios_nonempty (v : ℝ) : (endpointRatiosThrough v).Nonempty :=
  ⟨1, Set.mem_insert _ _⟩

private theorem density_at_zero_slope : UniformSelbergDensity 0 := by
  obtain ⟨B,hB,hs⟩ := exists_selberg_form_on_logarithmic_strip (0 : ℝ) 0 (by norm_num)
  refine ⟨B,9,hB.le,by norm_num,?_⟩
  intro T hT σ hσ
  have hh := hs T hT (1 / 2) (by simp)
  simpa using (rightInclusiveCount_antitone T hσ.1).trans hh

private theorem ratios_bound_of_density {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 8 / 7)
    (h : UniformSelbergDensity q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v x : ℝ, x ∈ endpointRatiosThrough v →
      x ≤ C * Real.exp (((8 / 7) - q) * max v 0) := by
  obtain ⟨D,hD,hd⟩ := h.all_heights_ge_two hq (by linarith)
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro v x hx
  have hp : 0 ≤ (8 / 7 : ℝ) - q := sub_nonneg.mpr hq'
  have hv : 0 ≤ max v 0 := le_max_right _ _
  rcases hx with h | h
  · subst x
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hp hv)))
  · obtain ⟨T,σ,ht,hσ,hu,rfl⟩ := h
    exact ((ratio_le_iff q D ht σ).mpr (hd T ht σ hσ.1)).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hu.trans (le_max_left _ _)) hp))
        (Real.exp_pos _).le (by positivity))

private theorem ratios_bdd (v : ℝ) : BddAbove (endpointRatiosThrough v) := by
  obtain ⟨C,_,hc⟩ := ratios_bound_of_density (q := 0) (by norm_num) (by norm_num)
    density_at_zero_slope
  exact ⟨_, fun x hx => hc v x hx⟩

theorem one_le_endpointStrikePenalty (v : ℝ) : 1 ≤ endpointStrikePenalty v :=
  le_csSup (ratios_bdd v) (Set.mem_insert _ _)

/-- For each strike cutoff the supremum has the stated universal property. -/
theorem endpointStrikePenalty_le_iff (v C : ℝ) :
    endpointStrikePenalty v ≤ C ↔
      1 ≤ C ∧ ∀ T σ : ℝ, 2 ≤ T → σ ∈ Icc (1 / 2 : ℝ) 1 →
        densityStrike T σ ≤ v → endpointDensityRatio T σ ≤ C := by
  constructor
  · intro h
    refine ⟨(one_le_endpointStrikePenalty v).trans h, ?_⟩
    intro T σ ht hσ hu
    exact (le_csSup (ratios_bdd v) (Or.inr ⟨T,σ,ht,hσ,hu,rfl⟩)).trans h
  · rintro ⟨hC,h⟩
    apply csSup_le (ratios_nonempty v)
    intro x hx
    rcases hx with hx | hx
    · simpa [hx] using hC
    · obtain ⟨T,σ,ht,hσ,hu,rfl⟩ := hx
      exact h T σ ht hσ hu

theorem endpointStrikePenalty_monotone : Monotone endpointStrikePenalty := by
  intro v w hvw
  apply (endpointStrikePenalty_le_iff v _).mpr
  have h := (endpointStrikePenalty_le_iff w _).mp le_rfl
  exact ⟨h.1, fun T σ ht hσ hu => h.2 T σ ht hσ (hu.trans hvw)⟩

/-- Count at each physical pair, including ordinates with multiplicity. -/
theorem endpointDensityRatio_le_penalty {T σ : ℝ} (hT : 2 ≤ T)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) :
    endpointDensityRatio T σ ≤ endpointStrikePenalty (densityStrike T σ) :=
  ((endpointStrikePenalty_le_iff _ _).mp le_rfl).2 T σ hT hσ le_rfl

private theorem penalty_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 8 / 7)
    (h : UniformSelbergDensity q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℝ, 0 ≤ v →
      endpointStrikePenalty v ≤ C * Real.exp (((8 / 7) - q) * v) := by
  obtain ⟨C,hC,hb⟩ := ratios_bound_of_density hq hq' h
  refine ⟨C,hC,?_⟩
  intro v hv
  apply csSup_le (ratios_nonempty v)
  intro x hx
  simpa only [max_eq_left hv] using hb v x hx

private theorem density_of_penalty_bound {q C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ v : ℝ, 0 ≤ v →
      endpointStrikePenalty v ≤ C * Real.exp (((8 / 7) - q) * v)) :
    UniformSelbergDensity q := by
  refine ⟨C,2,by linarith,by norm_num,?_⟩
  intro T ht σ hσ
  have hu : 0 ≤ densityStrike T σ :=
    mul_nonneg (sub_nonneg.mpr hσ.1) (Real.log_nonneg (by linarith))
  exact (ratio_le_iff q C ht σ).mp
    ((endpointDensityRatio_le_penalty ht hσ).trans (hb _ hu))

/-- The published strict-slope family gives exactly subexponential loss in
the microscopic strike, uniformly over height. -/
theorem conreyBaluyotDensity_iff_subexponential_penalty :
    ConreyBaluyotDensityHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℝ, 0 ≤ v →
        endpointStrikePenalty v ≤ C * Real.exp (ε * v) := by
  constructor
  · intro h ε hε
    let δ := min ε (4 / 7 : ℝ)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hδ' : δ ≤ 4 / 7 := min_le_right _ _
    have hq : 0 < (8 / 7 : ℝ) - δ := by linarith
    have hq' : (8 / 7 : ℝ) - δ < 8 / 7 := by linarith
    obtain ⟨C,hC,hb⟩ := penalty_bound hq.le hq'.le (h _ hq hq')
    refine ⟨C,hC,?_⟩
    intro v hv
    apply (hb v hv).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hv
    have hh : δ ≤ ε := min_le_left _ _
    linarith
  · intro h q _ hq
    obtain ⟨C,hC,hb⟩ := h ((8 / 7) - q) (sub_pos.mpr hq)
    exact density_of_penalty_bound hC hb

/-- A genuinely uniform constant at the endpoint is equivalent to boundedness
of the minimal loss. -/
theorem endpointDensity_iff_bounded_strikePenalty :
    UniformSelbergDensity (8 / 7) ↔
      ∃ C : ℝ, ∀ v : ℝ, 0 ≤ v → endpointStrikePenalty v ≤ C := by
  constructor
  · intro h
    obtain ⟨C,_,hc⟩ := penalty_bound (q := 8 / 7) (by norm_num) le_rfl h
    exact ⟨C, fun v hv => by simpa using hc v hv⟩
  · rintro ⟨C,hC⟩
    have hC' := (one_le_endpointStrikePenalty 0).trans (hC 0 le_rfl)
    apply density_of_penalty_bound hC'
    intro v hv
    simpa using hC v hv

/-- The logarithm of the height-uniform endpoint loss is o(v). -/
theorem endpointStrikePenalty_log_div_tendsto (h : ConreyBaluyotDensityHypothesis) :
    Tendsto (fun v => Real.log (endpointStrikePenalty v) / v) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C,hC,hb⟩ := conreyBaluyotDensity_iff_subexponential_penalty.mp h (ε / 2) (by linarith)
  refine ⟨max 1 ((Real.log C + 1) / (ε / 2)), ?_⟩
  intro v hv
  have hv₁ := (le_max_left _ _).trans hv
  have hv₀ : 0 < v := by linarith
  have hbig := (div_le_iff₀ (show 0 < ε / 2 by linarith)).mp ((le_max_right _ _).trans hv)
  have hP := one_le_endpointStrikePenalty v
  have hlog := Real.log_le_log (show 0 < endpointStrikePenalty v by linarith) (hb v hv₀.le)
  rw [Real.log_mul (show C ≠ 0 by linarith) (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hP) hv₀.le),
    div_lt_iff₀ hv₀]
  linarith

/-- Endpoint failure forces the least loss to diverge along all sufficiently
large strikes. Together with the strict family, any divergence is subexponential. -/
theorem endpointStrikePenalty_tendsto_top_of_endpoint_failure
    (h : ¬ UniformSelbergDensity (8 / 7)) :
    Tendsto endpointStrikePenalty atTop atTop := by
  have hu := mt endpointDensity_iff_bounded_strikePenalty.mpr h
  push_neg at hu
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨v,_,hv⟩ := hu c
  filter_upwards [eventually_ge_atTop v] with w hw
  exact hv.le.trans (endpointStrikePenalty_monotone hw)

#print axioms conreyBaluyotDensity_iff_subexponential_penalty
#print axioms endpointDensity_iff_bounded_strikePenalty
#print axioms endpointStrikePenalty_log_div_tendsto
#print axioms endpointStrikePenalty_tendsto_top_of_endpoint_failure

end RiemannResearch.Analysis.ActualZeroOrdinate
