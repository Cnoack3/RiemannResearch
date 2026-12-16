import RiemannResearch.RH.PrimeAiryBrownianClock
import RiemannResearch.RH.PrimeAiryGrid

/-!
# Finite-rank prime barriers

A probability sandwich using unit-time passage CDFs, valid before taking
a scaling limit. The lower bound is the finite union estimate for successive
blocks. The upper bound retains the selected site's exact height.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def finiteCDF (s n r : ℕ) := cdf law (first r) s n 0

theorem grid_meas (s n r : ℕ) : MeasurableSet {ω | grid s n (first r ω) ≤ 0} := by
  simp only [grid_le_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (first_meas r _) measurable_const

/-- The scalar argument for a block whose duration is positive.
The distribution at which it is evaluated is that of the unit-time passage. -/
def scalarCDF (r k : ℕ) (z y : ℝ) :=
  law.real {ω | chi k ω ≤ (y + correction r k z) / slope r k z}

/-- No asymptotic law enters here. Retain a distinct term for each failed
continuation. The same rank condition works for every mesh and center. -/
theorem finite_sandwich (s : ℕ) {n r l : ℕ} (hn : 0 < n) (hr : 0 < r) (hl : 0 < l)
    (hroom : 2 * offset r 1 < ratio r l) (v : ℝ) :
    scalarCDF r (r+l) 0 (-(barrier s n + v)) -
      ∑ j ∈ Finset.range (n+1), scalarCDF r l (-((j:ℝ)/n)) (-v) ≤ finiteCDF s n r ∧
    ∀ j : ℕ, j ≤ n → finiteCDF s n r ≤
      scalarCDF r r ((j:ℝ)/n) (-(height s j / Real.sqrt n)) := by
  have hx (j : ℕ) (hj : j ≤ n) : 0 ≤ offset r ((j:ℝ)/n) ∧
      2 * offset r ((j:ℝ)/n) < ratio r l := by
    have hu : (j:ℝ)/n ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n)).mpr (Nat.cast_le.mpr hj)
    refine ⟨by unfold offset; positivity, lt_of_le_of_lt ?_ hroom⟩
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (sq_nonneg _)) (by norm_num)
  constructor
  · have hy : 0 < duration r (r+l) 0 := by
      simp only [duration,offset,zero_div,mul_zero,add_zero,ratio]
      positivity
    have he : scalarCDF r (r+l) 0 (-(barrier s n + v)) =
        law.real {ω | whole r l ω ≤ -(barrier s n + v)} :=
      (centered_cdf hr (show 0 < r+l by omega) 0 le_rfl hy _).symm
    have eb : (∑ j ∈ Finset.range (n+1), scalarCDF r l (-((j:ℝ)/n)) (-v)) =
        ∑ j ∈ Finset.range (n+1), law.real {ω | lastBlock r l ((j:ℝ)/n) ω ≤ -v} := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      obtain ⟨ha,hb⟩ := hx j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hc : 0 < duration r l (-((j:ℝ)/n)) := by
        rw [duration, show offset r (-((j:ℝ)/n)) = -offset r ((j:ℝ)/n) by exact neg_div _ _]
        linarith
      exact (centered_cdf hr hl r (show 0 ≤ 1 + 2 * offset r ((j:ℝ)/n) by linarith) hc _).symm
    rw [he,eb]
    refine composition_lower law (first r) s n (fun ω j => lastBlock r l ((j:ℝ)/n) ω)
      (whole r l) v ?_
    intro ω j hj
    obtain ⟨ha,hb⟩ := hx j hj
    exact finite_comparison hr hl (by linarith) hb.le ω
  · intro j hj
    have hc : 0 < duration r r ((j:ℝ)/n) := by
      rw [duration,ratio_self hr]
      linarith only [(hx j hj).1]
    unfold scalarCDF
    rw [← centered_cdf hr hr 0 (show (0:ℝ) ≤ 0 by exact le_rfl) hc]
    unfold finiteCDF cdf
    refine measureReal_mono ?_
    intro ω hw
    have hu := (grid_le_iff s n (first r ω) 0).mp hw j hj
    change centered r 0 r 0 ((j:ℝ)/n) ω ≤ _
    unfold first at hu
    linarith only [hu]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.grid_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_meas
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.finite_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_sandwich
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
