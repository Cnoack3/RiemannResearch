import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.FixedZeroContourEvenExpansion
import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.SparsePrimeCellMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-height upper estimate for the reflected four-prime origin

The coefficient in the upper bound is an explicit finite sum over the
modified prime array. The other factor is the sum of the quadratic
coefficients in the signed fixed-ordinate expansions, once per distinct
ordinate with multiplicity retained inside the coefficient. The size
of their product along unbounded heights remains an arithmetic obligation.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FixedZeroContourPassage
open ActualZeroOrdinate

private theorem fiber_eq_cutoff_filter {T t : ℝ} (ht : t ≤ T) :
    fiber t = (cutoff T).filter (fun z : ℂ => z.im = t) := by
  ext z
  simp only [fiber, Finset.mem_filter, mem_cutoff]
  constructor
  · rintro ⟨⟨hz,hp,hzt⟩,he⟩
    exact ⟨⟨hz,hp,hzt.trans ht⟩,he⟩
  · rintro ⟨⟨hz,hp,_⟩,he⟩
    exact ⟨⟨hz,hp,he.le⟩,he⟩

/-- Summing the quadratic coefficients over distinct ordinates counts every occurrence once. -/
theorem sum_twice_fiberMoment_one (T : ℝ) :
    (∑ t ∈ (cutoff T).image Complex.im, 2 * fiberMoment 1 t) = horizontalEnergy T := by
  calc
    _ = ∑ t ∈ (cutoff T).image Complex.im,
        ∑ z ∈ (cutoff T).filter (fun z : ℂ => z.im = t), mass z := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      rw [fiberMoment_one, show 2*(energy z.im/2) = energy z.im by ring, energy,
        fiber_eq_cutoff_filter (mem_cutoff.mp hz).2.2]
    _ = horizontalEnergy T :=
      Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem Complex.im hz) mass

/-- At a fixed sampling height, actual prime-contour readings recover the entire numerator. -/
theorem finite_contour_energy_limit (T : ℝ) :
    Tendsto (fun n => ∑ t ∈ (cutoff T).image Complex.im, 2*stripResidual n t/(width n)^2)
      atTop (𝓝 (horizontalEnergy T)) := by
  rw [← sum_twice_fiberMoment_one]
  apply tendsto_finsetSum
  intro t _
  rw [fiberMoment_one, show 2*(energy t/2) = energy t by ring]
  apply (difference_tendsto_energy (⟨0,t⟩ : ℂ)).congr'
  filter_upwards with n
  change difference n (⟨0,t⟩ : ℂ) = 2*stripResidual n (⟨0,t⟩ : ℂ).im/(width n)^2
  rw [stripResidual_eq n (⟨0,t⟩ : ℂ)]
  have hu : width n ≠ 0 := by unfold width; positivity
  field_simp [hu]

end RiemannResearch.Analysis.FixedZeroContourPassage

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate FixedZeroContourPassage

/-- Weight for one physical cell with prime logarithm L. -/
def reflectedCellWeight (L : ℝ) : ℝ := 4 * Real.sqrt 2 * (Real.cosh (|L|/2)-1)

private theorem reflectedCellWeight_nonneg (L : ℝ) : 0 ≤ reflectedCellWeight L :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))

/-- The upper coefficient uses the actual four replacements and the original background cells. -/
def reflectedPrimeCost (order : RowOrder) (T : ℝ) : ℝ :=
  (rows T : ℝ)^(1/6 : ℝ) *
    ((∑ i : Fin (rows T), ∑ r ∈ Finset.range (3*mesh T),
      reflectedCellWeight (replacedLog T (mesh T) (order.index i) r)) / Real.sqrt (mesh T : ℝ))

private theorem reflected_reward_difference (d γ L : ℝ) (hd : d ^ 2 ≤ 1 / 4) :
    |reward .pareto d γ L - reward .orbit d γ L| ≤ reflectedCellWeight L * d^2 := by
  have he : reward .pareto d γ L - reward .orbit d γ L =
      (Real.sqrt 2 * Real.cos (γ*L)) * (Real.cosh (L*d)-1) := by
    simp only [reward, View.amplitude, one_mul, mul_comm d L]
    ring
  have hc : |Real.sqrt 2 * Real.cos (γ*L)| ≤ Real.sqrt 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  calc
    _ ≤ Real.sqrt 2 * ((4*(Real.cosh (|L|/2)-1)) * d^2) :=
      mul_le_mul hc (Real.cosh_mul_sub_one_le_sharp L d hd)
        (sub_nonneg.mpr (Real.one_le_cosh _)) (Real.sqrt_nonneg _)
    _ = _ := by unfold reflectedCellWeight; ring

/-- Pointwise upper estimate before occurrence averaging. -/
theorem reflected_excess_le_primeCost (order : RowOrder) {T : ℝ} (hn : 0 < rows T)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    excess .pareto order T ρ ≤ (ρ.re-1/2)^2 * reflectedPrimeCost order T := by
  let d := ρ.re-1/2
  let X := @data .pareto order T d ρ.im (rows T) (mesh T)
  let Y := @data .orbit order T d ρ.im (rows T) (mesh T)
  let W (i : Fin (rows T)) (r : ℕ) :=
    reflectedCellWeight (replacedLog T (mesh T) (order.index i) r)
  let B := ∑ i : Fin (rows T), ∑ r ∈ Finset.range (3*mesh T), W i r
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun r _ => reflectedCellWeight_nonneg _))
  have hdabs := displacement_lt_half hρ
  have hd : d^2 ≤ 1/4 := by
    dsimp [d]
    nlinarith [sq_abs (ρ.re-1/2), abs_nonneg (ρ.re-1/2)]
  have hsum : (∑ i : Fin (rows T), ∑ r ∈ Finset.range (3*mesh T), |X i r-Y i r|)
        ≤ B*d^2 := by
    dsimp only [B]
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro r _
    exact reflected_reward_difference d ρ.im _ hd
  have hraw : rawOrigin .pareto order T ρ - rawOrigin .orbit order T ρ ≤
      B*d^2 / Real.sqrt (mesh T : ℝ) :=
    ((abs_le.mp (Cells.passage_cells_bound hn (mesh T) X Y 0 1)).2).trans
      (div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _))
  have hscale : 0 ≤ (rows T : ℝ)^(1/6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change max 0 (_ * _) ≤ d^2 * ((rows T : ℝ)^(1/6 : ℝ) * (B / Real.sqrt (mesh T : ℝ)))
  apply max_le (mul_nonneg (sq_nonneg _) (mul_nonneg hscale (div_nonneg hB (Real.sqrt_nonneg _))))
  exact (mul_le_mul_of_nonneg_left hraw hscale).trans_eq (by ring)

/-- An unconditional bound in terms of the actual finite prime cost and contour coefficients. -/
theorem reflected_mean_le_contour_majorant (order : RowOrder) {T : ℝ} (hn : 0 < rows T) :
    prefixMean T (excess .pareto order T) ≤ reflectedPrimeCost order T *
      ((∑ t ∈ (ActualZeroOrdinate.cutoff T).image Complex.im, 2*fiberMoment 1 t) /
        (Ncount 0 T : ℝ)) := by
  rw [sum_twice_fiberMoment_one]
  calc
    _ ≤ prefixMean T (fun z => (z.re-1/2)^2 * reflectedPrimeCost order T) :=
      mean_mono T (fun _ hz => reflected_excess_le_primeCost order hn hz)
    _ = _ := by rw [prefixMean, realSum_mul_const, horizontalEnergy]; ring

/-- A cofinal polynomial bound for the explicit contour majorant would bound either marked mean. -/
theorem cofinalMeanBound_of_contour_majorant (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (h : ∃ k : ℕ, ∃ C : ℝ, ∃ᶠ T : ℝ in atTop, reflectedPrimeCost order T *
      ((∑ t ∈ (ActualZeroOrdinate.cutoff T).image Complex.im, 2*fiberMoment 1 t) /
        (Ncount 0 T : ℝ)) ≤ C*T^k) : CofinalMeanBound (excess v order) := by
  obtain ⟨k,C,h⟩ := h
  have hn : ∀ᶠ T : ℝ in atTop, 0 < rows T :=
    eventual_dimensions.mono fun T hT => lt_of_lt_of_le (by decide : 0 < 5) hT.1
  have hview : View.pareto ≠ View.orbit := by intro he; cases he
  have hb := (excess_cofinalMeanBound_iff_polynomial .pareto hview order).mpr
    ⟨k,C,(h.and_eventually hn).mono fun T hT =>
      (reflected_mean_le_contour_majorant order hT.2).trans hT.1⟩
  exact (excess_cofinalMeanBound_iff_RH v hv order).mpr
    ((excess_cofinalMeanBound_iff_RH .pareto hview order).mp hb)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

open RiemannResearch.Analysis.FixedZeroContourPassage
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.finite_contour_energy_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_contour_energy_limit

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.reflected_mean_le_contour_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_mean_le_contour_majorant

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.cofinalMeanBound_of_contour_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalMeanBound_of_contour_majorant
