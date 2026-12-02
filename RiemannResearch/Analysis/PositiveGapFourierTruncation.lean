import RiemannResearch.Analysis.GaussianAbsoluteWindowMass
import RiemannResearch.Analysis.MarkedContinuousTail
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity

/-!
# Truncating the Fourier triangle for actual positive gaps

The frequency positions are (log T) γ, with one index per analytic copy.
A single physical triangle of fixed unfolded width dominates the cell
second moment in the Gaussian window estimate. It consequently bounds the
literal high-frequency integral uniformly in the tested triangle width.

For the actual zero count the requisite bounded normalized triangle follows
on paper from GLSS, Propositions 1 and 2, https://arxiv.org/abs/2503.15449.
The last declaration makes that arithmetic input explicit.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PositiveGapFourierTruncation
open GaussianCellGeometry GaussianSpectralWindows MarkedFourierTail MarkedContinuousTail
open ActualZeroOrdinate

/-- Pair count with triangular weight in the cell coordinates. -/
def cellTriangle {ι : Type*} (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, max (2 - |y i / Real.sqrt 2 - y j / Real.sqrt 2|) 0

theorem squareBudget_le_cellTriangle {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    squareBudget s y ≤ cellTriangle s y := by
  classical
  let cell : ι → ℤ := fun i => Int.floor (y i / Real.sqrt 2)
  have hcells : squareBudget s y =
      ∑ i ∈ s, ∑ j ∈ s, if cell i = cell j then (1 : ℝ) else 0 := by
    rw [pair_sum_by_cells s cell (fun a b => if a = b then (1 : ℝ) else 0)]
    unfold squareBudget
    apply Finset.sum_congr rfl
    intro a ha
    symm
    rw [Finset.sum_eq_single a]
    · simp [cell, pow_two]
    · intro b _ hba
      simp [Ne.symm hba]
    · exact fun hn => (hn ha).elim
  rw [hcells, cellTriangle]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · have hi := Int.floor_le (y i / Real.sqrt 2)
    have hi' := Int.lt_floor_add_one (y i / Real.sqrt 2)
    have hj := Int.floor_le (y j / Real.sqrt 2)
    have hj' := Int.lt_floor_add_one (y j / Real.sqrt 2)
    change Int.floor (y i / Real.sqrt 2) = Int.floor (y j / Real.sqrt 2) at hc
    rw [hc] at hi hi'
    have hdist : |y i / Real.sqrt 2 - y j / Real.sqrt 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (show 1 ≤ 2 - |y i / Real.sqrt 2 - y j / Real.sqrt 2| by linarith).trans
      (le_max_left _ _)
  · exact le_max_right _ _

/-- A uniform-in-width inverse-cutoff error for the full power spectrum.
This uses no separation of positions. -/
theorem triangle_frequency_tail {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (q : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    (∫ a in {a : ℝ | B ≤ |a|}, tentTransform q a * ‖amplitude s y 0 a‖ ^ 2) ≤
      4 * ((6 / windowFloor) * cellTriangle s y) / (Real.pi ^ 2 * B) := by
  let f : ℝ → ℂ := fun a => ((‖amplitude s y 0 a‖ ^ 2 : ℝ) : ℂ)
  have hc : Continuous f := by
    dsimp [f, amplitude, GaussianSpectralWindows.phase]
    fun_prop
  have hn (a : ℝ) : ‖f a‖ = ‖amplitude s y 0 a‖ ^ 2 := by
    calc
      ‖f a‖ = |(‖amplitude s y 0 a‖ ^ 2 : ℝ)| := Complex.norm_real _
      _ = _ := abs_of_nonneg (sq_nonneg _)
  have hC := (squareBudget_nonneg s y).trans (squareBudget_le_cellTriangle s y)
  have hpos : 0 ≤ (6 / windowFloor : ℝ) := div_nonneg (by norm_num) windowFloor_pos.le
  have hu (a : ℝ) : (∫ t in Ico a (a + 1), ‖f t‖) ≤ (6 / windowFloor) * cellTriangle s y := by
    simp only [hn]
    exact (unit_window_energy_Ico_le s y 0 a).trans
      (mul_le_mul_of_nonneg_left (squareBudget_le_cellTriangle s y) hpos)
  have h := (two_sided_tail_integrable_and_le f hc q hB (mul_nonneg hpos hC) hu).2
  simpa only [hn] using h

/-- Angular frequencies for the convention with Fourier phase exp(2π i α x),
where x = (log T)/(2π) times the ordinate. -/
def ordinateFrequency (T : ℝ) (i : Copies T) : ℝ := Real.log T * copyOrdinate T i

/-- All real cutoffs and all triangle widths share the same height threshold.
The hypothesis requires a single fixed unfolded width, independent of q and B. -/
theorem actual_triangle_frequency_tail_of_cell_bound {C : ℝ}
    (hC : ∀ᶠ T : ℝ in atTop,
      cellTriangle Finset.univ (ordinateFrequency T) ≤ C * (T * Real.log T / (2 * Real.pi))) :
    ∀ᶠ T : ℝ in atTop, ∀ q B : ℝ, 1 ≤ B →
      (∫ a in {a : ℝ | B ≤ |a|}, tentTransform q a *
        ‖amplitude Finset.univ (ordinateFrequency T) 0 a‖ ^ 2) /
        (T * Real.log T / (2 * Real.pi)) ≤ 4 * (6 / windowFloor) * C / (Real.pi ^ 2 * B) := by
  filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro q B hB
  have hD : 0 < T * Real.log T / (2 * Real.pi) :=
    div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hden : 0 < Real.pi ^ 2 * B := mul_pos (sq_pos_of_pos Real.pi_pos) (zero_lt_one.trans_le hB)
  have hcoef : 0 ≤ 4 * (6 / windowFloor : ℝ) :=
    mul_nonneg (by norm_num) (div_nonneg (by norm_num) windowFloor_pos.le)
  have htail := triangle_frequency_tail Finset.univ (ordinateFrequency T) q hB
  apply (div_le_iff₀ hD).mpr
  apply htail.trans
  rw [← mul_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hcoef

/-- The required cell count is bounded by an existing physical triangle at
any unfolded width at least one, including the equal-ordinate atom. -/
theorem cellTriangle_le_physical {T R : ℝ} (hT : 1 < T) (hR : 1 ≤ R) :
    cellTriangle Finset.univ (ordinateFrequency T) ≤
      (2 * (T * Real.log T / (2 * Real.pi))) *
        ActualZeroWindowVariance.actualPhysicalTriangleEnergy T (R / (Real.log T / (2 * Real.pi))) := by
  let L := Real.log T / (2 * Real.pi)
  have ht := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hL : 0 < L := div_pos hlog (by positivity)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hp : Real.sqrt 2 ≤ Real.pi := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.pi_gt_three]
  have hcoef : 2 * L ≤ Real.log T / Real.sqrt 2 := by
    calc
      2 * L = Real.log T / Real.pi := by dsimp [L]; field_simp [Real.pi_ne_zero] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left hlog.le hs hp
  have hpair (i j : Copies T) :
      max (2 - |ordinateFrequency T i / Real.sqrt 2 - ordinateFrequency T j / Real.sqrt 2|) 0 ≤
      (2 * L) * max (R / L - |i.1.1.im - j.1.1.im|) 0 := by
    have he : ordinateFrequency T i / Real.sqrt 2 - ordinateFrequency T j / Real.sqrt 2 =
        (Real.log T / Real.sqrt 2) * (i.1.1.im - j.1.1.im) := by
      unfold ordinateFrequency copyOrdinate
      ring
    rw [he, abs_mul, abs_of_pos (div_pos hlog hs)]
    apply max_le
    · calc
        _ ≤ 2 * R - (2 * L) * |i.1.1.im - j.1.1.im| := by
          linarith only [hR, mul_le_mul_of_nonneg_right hcoef (abs_nonneg (i.1.1.im - j.1.1.im))]
        _ = (2 * L) * (R / L - |i.1.1.im - j.1.1.im|) := by field_simp [hL.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · exact mul_nonneg (by positivity) (le_max_right _ _)
  calc
    _ ≤ (2 * L) * ∑ i : Copies T, ∑ j : Copies T, max (R / L - |i.1.1.im - j.1.1.im|) 0 := by
      unfold cellTriangle
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by
      unfold ActualZeroWindowVariance.actualPhysicalTriangleEnergy
      change (2 * L) * _ = (2 * (T * Real.log T / (2 * Real.pi))) * (_ / T)
      rw [show T * Real.log T / (2 * Real.pi) = T * L by dsimp [L]; ring]
      have cancel (v : ℝ) : (2 * L) * v = (2 * (T * L)) * (v / T) := by
        field_simp [ht.ne'] <;> ring
      exact cancel _

/-- One local second-moment estimate suffices to truncate all the physical
triangles, for every width, without any high-frequency pair-correlation law. -/
theorem actual_triangle_frequency_tail_of_shortWindow
    (hW : MontgomeryPositiveGap.ShortWindowSecondMomentUpper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q B : ℝ, 1 ≤ B →
      (∫ a in {a : ℝ | B ≤ |a|}, tentTransform q a *
        ‖amplitude Finset.univ (ordinateFrequency T) 0 a‖ ^ 2) /
        (T * Real.log T / (2 * Real.pi)) ≤ 4 * (6 / windowFloor) * C / (Real.pi ^ 2 * B) := by
  obtain ⟨R, hR, hmoment⟩ := hW 1 zero_lt_one
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨2 * (R ^ 2 + R), by positivity, actual_triangle_frequency_tail_of_cell_bound ?_⟩
  filter_upwards [hmoment, eventually_gt_atTop (1 : ℝ)] with T hmomentT hT
  have hlog := Real.log_pos hT
  have ht := zero_lt_one.trans hT
  have hD : 0 ≤ 2 * (T * Real.log T / (2 * Real.pi)) := by positivity
  calc
    _ ≤ _ := cellTriangle_le_physical hT hR
    _ ≤ (2 * (T * Real.log T / (2 * Real.pi))) * (R ^ 2 + R) :=
      mul_le_mul_of_nonneg_left (by simpa using hmomentT) hD
    _ = _ := by ring

#print axioms actual_triangle_frequency_tail_of_shortWindow
#print axioms squareBudget_le_cellTriangle
#print axioms triangle_frequency_tail
#print axioms actual_triangle_frequency_tail_of_cell_bound

end RiemannResearch.Analysis.PositiveGapFourierTruncation
