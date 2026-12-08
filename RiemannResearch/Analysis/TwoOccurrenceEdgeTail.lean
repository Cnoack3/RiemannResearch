import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two exceptional observations under weak convergence

The reflected passage needs an arithmetic tail smaller than two occurrences.
For any target probability law on the real line and any varying levels, adding
two units above the level to a background of mass n yields a weakly convergent
sequence whose tail always contains at least those two units. The uniform
error bound applies to every measurable event and, in fact, every set.
-/

noncomputable section
open Filter Set
open scoped Topology NNReal ENNReal
namespace MeasureTheory.ProbabilityMeasure

private def twoOutlierLaw (μ : ProbabilityMeasure ℝ) (s : ℝ) (n : ℕ) : ProbabilityMeasure ℝ := by
  let c : ℝ≥0 := n / ((n:ℝ≥0) + 2)
  let p : ℝ≥0 := 2 / ((n:ℝ≥0) + 2)
  have hw : c + p = 1 := by
    dsimp [c,p]
    rw [← add_div, div_self]
    positivity
  refine ⟨c • (μ : Measure ℝ) + p • Measure.dirac (s+1), ⟨?_⟩⟩
  calc
    _ = (c : ℝ≥0∞) + (p : ℝ≥0∞) := by
      simp [Measure.add_apply]
    _ = 1 := by exact_mod_cast hw

private theorem twoOutlierLaw_real (μ : ProbabilityMeasure ℝ) (s : ℝ) (n : ℕ) (D : Set ℝ) :
    (twoOutlierLaw μ s n : Measure ℝ).real D =
      ((n:ℝ)/((n:ℝ)+2)) * (μ : Measure ℝ).real D +
        (2/((n:ℝ)+2)) * (Measure.dirac (s+1)).real D := by
  let c : ℝ≥0 := n / ((n:ℝ≥0) + 2)
  let p : ℝ≥0 := 2 / ((n:ℝ≥0) + 2)
  change (c • (μ : Measure ℝ) + p • Measure.dirac (s+1)).real D = _
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  simp [c, p]

private theorem twoOutlierLaw_dist (μ : ProbabilityMeasure ℝ) (s : ℝ) (n : ℕ) (D : Set ℝ) :
    |(twoOutlierLaw μ s n : Measure ℝ).real D - (μ : Measure ℝ).real D| ≤ 2/((n:ℝ)+2) := by
  have hden : 0 < (n:ℝ)+2 := by positivity
  have hw : (n:ℝ)/((n:ℝ)+2) = 1-2/((n:ℝ)+2)
      := by
    field_simp [hden.ne']
    ring
  have hm : (μ : Measure ℝ).real D ≤ 1 :=
    (measureReal_mono (subset_univ D)).trans_eq (by simp)
  have hd : (Measure.dirac (s+1)).real D ≤ 1 :=
    (measureReal_mono (subset_univ D)).trans_eq (by simp)
  have hdiff : |(Measure.dirac (s+1)).real D - (μ : Measure ℝ).real D| ≤ 1 :=
    abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := Measure.dirac (s+1)) (s := D)],
      by linarith [measureReal_nonneg (μ := (μ : Measure ℝ)) (s := D)]⟩
  have hp : 0 ≤ (2:ℝ)/((n:ℝ)+2) := by positivity
  rw [twoOutlierLaw_real, hw, show (1-2/((n:ℝ)+2))*(μ : Measure ℝ).real D +
    (2/((n:ℝ)+2))*(Measure.dirac (s+1)).real D - (μ : Measure ℝ).real D =
    (2/((n:ℝ)+2))*((Measure.dirac (s+1)).real D-(μ : Measure ℝ).real D) by ring,
    abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp hdiff

/-- A rate of two occurrences in uniform event error is compatible with
weak convergence to any law, even if the edge threshold is allowed to vary. -/
theorem exists_tendsto_with_two_occurrence_tail (μ : ProbabilityMeasure ℝ) (s : ℕ → ℝ) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ, Tendsto ν atTop (𝓝 μ) ∧
      (∀ n D, |(ν n : Measure ℝ).real D - (μ : Measure ℝ).real D| ≤ 2/((n:ℝ)+2)) ∧
      ∀ n : ℕ, 2/((n:ℝ)+2) ≤ (ν n : Measure ℝ).real (Ioi (s n)) := by
  refine ⟨fun n => twoOutlierLaw μ (s n) n, ?_, fun n D => twoOutlierLaw_dist μ (s n) n D, ?_⟩
  · apply tendsto_of_forall_isClosed_limsup_real_le'
    intro D _
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+2)
        tendsto_natCast_atTop_atTop
    have hp := (tendsto_const_nhds (x := (2:ℝ))).div_atTop ht
    have h : Tendsto (fun n => (twoOutlierLaw μ (s n) n : Measure ℝ).real D) atTop
        (𝓝 ((μ : Measure ℝ).real D)) := by
      have hc : Tendsto (fun _ : ℕ => (μ : Measure ℝ).real D) atTop
          (𝓝 ((μ : Measure ℝ).real D)) := tendsto_const_nhds
      have hlo := hc.sub hp
      have hhi := hc.add hp
      rw [sub_zero] at hlo
      rw [add_zero] at hhi
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      · filter_upwards with n
        linarith only [(abs_le.mp (twoOutlierLaw_dist μ (s n) n D)).1]
      · filter_upwards with n
        linarith only [(abs_le.mp (twoOutlierLaw_dist μ (s n) n D)).2]
    exact h.limsup_eq.le
  · intro n
    have he : s n + 1 ∈ Ioi (s n) := by simp
    have hdir : (Measure.dirac (s n+1)).real (Ioi (s n)) = 1 := by
      simp only [measureReal_def, Measure.dirac_apply_of_mem he, ENNReal.toReal_one]
    rw [twoOutlierLaw_real, hdir, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) measureReal_nonneg)

/-- info: 'MeasureTheory.ProbabilityMeasure.exists_tendsto_with_two_occurrence_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_with_two_occurrence_tail

end MeasureTheory.ProbabilityMeasure
