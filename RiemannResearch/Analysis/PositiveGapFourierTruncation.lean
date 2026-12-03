import RiemannResearch.Analysis.InghamCollisionStrip
import RiemannResearch.Analysis.SelbergCubicCollisionStrip
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.TentFourierInversion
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
The high-frequency estimate records that arithmetic input explicitly.
Whole-line inversion identifies the exact collision center. The strip estimates
in InghamCollisionStrip and SelbergCubicCollisionStrip bound the signed cost of
retaining the self-pairs and the distinct-label ties in a horizontal strip.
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
        ActualZeroWindowVariance.actualPhysicalTriangleEnergy T
          (R / (Real.log T / (2 * Real.pi))) := by
  let L := Real.log T / (2 * Real.pi)
  have ht := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hL : 0 < L := div_pos hlog (by positivity)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hp : Real.sqrt 2 ≤ Real.pi := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.pi_gt_three]
  have hcoef : 2 * L ≤ Real.log T / Real.sqrt 2 := by
    calc
      2 * L = Real.log T / Real.pi := by dsimp [L]; field_simp [Real.pi_ne_zero]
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
        _ = (2 * L) * (R / L - |i.1.1.im - j.1.1.im|) := by field_simp [hL.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · exact mul_nonneg (by positivity) (le_max_right _ _)
  calc
    _ ≤ (2 * L) * ∑ i : Copies T, ∑ j : Copies T, max (R / L - |i.1.1.im - j.1.1.im|) 0 := by
      unfold cellTriangle
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by
      unfold ActualZeroWindowVariance.actualPhysicalTriangleEnergy
      rw [show T * Real.log T / (2 * Real.pi) = T * L by dsimp [L]; ring]
      have cancel (v : ℝ) : (2 * L) * v = (2 * (T * L)) * (v / T) := by
        field_simp [ht.ne']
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

open TentFourierInversion TentFourierIntegral ActualZeroCollisionCertificate
open OrdinateCollisionCertificate PrimeCountingWindow MontgomeryPositiveGap
open ActualZeroWindowVariance Asymptotics

/-- The all-frequency power integral, with density normalization D = T log T / (2π)
and a frequency-independent center in the same units. -/
def centeredTriangle (T q c : ℝ) : ℝ :=
  ∫ a : ℝ, tentTransform q a *
    (‖amplitude Finset.univ (ordinateFrequency T) 0 a‖ ^ 2 /
      (T * Real.log T / (2 * Real.pi)) - c)

private theorem tent_mass {q : ℝ} (hq : 0 ≤ q) : (∫ a : ℝ, tentTransform q a) = q := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := volume) (f := tentTransform q)]
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    tent, abs_zero, sub_zero, max_eq_left hq] using integral_tentTransform_phase q hq 0

private theorem power_integrable {ι : Type*} (s : Finset ι) (y : ι → ℝ) (q : ℝ) :
    Integrable (fun a : ℝ => tentTransform q a * ‖amplitude s y 0 a‖^2) := by
  have hH : Integrable (tentTransform q) := (tentTransform_integrable_complex q).re
  apply (hH.mul_const ((s.card : ℝ)^2)).mono'
  · have hc : Continuous (fun a => ‖amplitude s y 0 a‖^2) := by
      unfold amplitude GaussianSpectralWindows.phase
      fun_prop
    exact ((tentTransform_measurable q).mul hc.measurable).aestronglyMeasurable
  · filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tentTransform_nonneg _ _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (amplitude_norm_le s y 0 a) 2) (tentTransform_nonneg _ _)

/-- Fourier inversion for the actual power spectrum, with all repeated positions. -/
theorem wholeLine_power_eq_tents {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    (∫ a : ℝ, tentTransform q a * ‖amplitude s y 0 a‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, tent q ((y i - y j) / (2 * Real.pi)) := by
  let F := fun (i j : ι) (a : ℝ) =>
    GaussianSpectralWindows.phase (y i - y j) a * (tentTransform q a : ℂ)
  have hfi (i j : ι) : Integrable (F i j) := by
    apply (tentTransform_integrable_complex q).norm.mono'
    · have hc : Continuous (GaussianSpectralWindows.phase (y i - y j)) := by
        unfold GaussianSpectralWindows.phase
        fun_prop
      have hw := Complex.measurable_ofReal.comp (tentTransform_measurable q)
      exact (hc.measurable.mul hw).aestronglyMeasurable
    · filter_upwards with a
      simp only [F, norm_mul, phase_norm, one_mul, le_refl]
  have hsum (a : ℝ) : ((tentTransform q a * ‖amplitude s y 0 a‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, F i j a := by
    have h := amplitude_mul_star s y 0 0 a
    have hz (v : ℝ) : GaussianSpectralWindows.phase 0 v = 1 := by
      simp [GaussianSpectralWindows.phase]
    simp only [zero_add, hz, one_mul] at h
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    rw [Complex.ofReal_mul, mul_comm, h]
    simp only [F, Finset.sum_mul]
  have hint (i j : ι) : (∫ a : ℝ, F i j a) = (tent q ((y i - y j)/(2*Real.pi)) : ℂ) := by
    convert integral_tentTransform_phase q hq ((y i - y j)/(2*Real.pi)) using 1
    apply integral_congr_ae
    filter_upwards with a
    have he : (y i - y j)*a = 2*Real.pi*a*((y i-y j)/(2*Real.pi)) := by
      field_simp [Real.pi_ne_zero]
    simp only [F, GaussianSpectralWindows.phase, he]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := volume)
    (f := fun a : ℝ => tentTransform q a * ‖amplitude s y 0 a‖ ^ 2)]
  simp_rw [hsum]
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hfi i j))]
  simp_rw [integral_finsetSum s (fun j _ => hfi _ j), hint]
  simp only [Complex.ofReal_sum]

/-- Changing the center subtracts its mass over the entire real line.
For a width q the integral of its Fourier weight is exactly q. -/
theorem centeredTriangle_eq_power_sub {T q : ℝ} (hq : 0 ≤ q) (c : ℝ) :
    centeredTriangle T q c =
      (∫ a : ℝ, tentTransform q a * ‖amplitude Finset.univ (ordinateFrequency T) 0 a‖ ^ 2) /
        (T * Real.log T / (2 * Real.pi)) - q * c := by
  have hH : Integrable (tentTransform q) := (tentTransform_integrable_complex q).re
  unfold centeredTriangle
  simp only [mul_sub, ← mul_div_assoc]
  rw [integral_sub ((power_integrable _ _ _).div_const _) (hH.mul_const _),
    integral_div, integral_mul_const, tent_mass hq]

/-- The full physical power integrates to the physical triangle before centering. -/
theorem full_power_physical {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    (∫ a : ℝ, tentTransform q a * ‖amplitude Finset.univ (ordinateFrequency T) 0 a‖^2) /
      (T * Real.log T / (2 * Real.pi)) =
        actualPhysicalTriangleEnergy T (q / (Real.log T / (2 * Real.pi))) := by
  let L := Real.log T / (2 * Real.pi)
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have ht : 0 < T := zero_lt_one.trans hT
  have he (i j : Copies T) :
      tent q ((ordinateFrequency T i - ordinateFrequency T j) / (2 * Real.pi)) =
      max (q/L - |i.1.1.im - j.1.1.im|) 0 * L := by
    have hfreq : (ordinateFrequency T i - ordinateFrequency T j) / (2 * Real.pi) =
        L * (i.1.1.im - j.1.1.im) := by unfold ordinateFrequency copyOrdinate; dsimp [L]; ring
    rw [tent, hfreq, abs_mul, abs_of_pos hL, max_mul_of_nonneg _ _ hL.le, sub_mul,
      div_mul_cancel₀ _ hL.ne', zero_mul, mul_comm L]
  rw [wholeLine_power_eq_tents _ _ hq]
  simp_rw [he, ← Finset.sum_mul]
  unfold actualPhysicalTriangleEnergy
  rw [show T * Real.log T / (2 * Real.pi) = T * L by dsimp [L]; ring]
  change _ * L / (T * L) = _ / T
  rw [mul_div_mul_right _ _ hL.ne']

/-- Removing all equal ordinates leaves exactly the two orientations of the
strict positive-gap triangle. The Fourier integral is over all real frequencies. -/
theorem centeredTriangle_exact {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    centeredTriangle T q ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) =
      2 * ∫ u in (0 : ℝ)..q, positiveGapMass T u := by
  rw [centeredTriangle_eq_power_sub hq, full_power_physical hT hq,
    physicalTriangle_eq_collision_add_positive_gaps hT hq]
  ring

/-- The strip center retains the self-pairs of every label and the ordered
distinct-label ties whose two endpoints both lie in the closed strip. -/
def stripCenter (T x : ℝ) : ℝ :=
  ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) *
    (1 + normalizedTiesOn T (centralStrip T x))

private theorem collision_eq_count_add_ordered_ties (T : ℝ) :
    (actualCollision T : ℝ) = (Ncount 0 T : ℝ) + occurrenceExcess (copyOrdinate T) := by
  exact_mod_cast (show actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T))

/-- Centering only the self-pairs retains the full distinct-label tie mass.
This is an exact finite identity; no multiplicity or pair-correlation
asymptotic hypothesis is used. -/
theorem diagonalCenteredTriangle_exact {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    centeredTriangle T q ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) =
      2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u) +
        q * ((occurrenceExcess (copyOrdinate T) : ℝ) /
          (T * Real.log T / (2 * Real.pi))) := by
  rw [← centeredTriangle_exact hT hq, centeredTriangle_eq_power_sub hq,
    centeredTriangle_eq_power_sub hq, collision_eq_count_add_ordered_ties]
  ring

/-- The diagonal-centered triangle in unordered-pair-per-occurrence units.
The equal-ordinate contribution is exactly `E/(2N)`, with analytic copies
retained. This identity makes no assumption that this contribution vanishes. -/
theorem diagonalCenteredTriangle_normalized {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) :
    (T * Real.log T / (2 * Real.pi)) / (2 * (Ncount 0 T : ℝ) * q) *
        centeredTriangle T q ((Ncount 0 T : ℝ) /
          (T * Real.log T / (2 * Real.pi))) =
      (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * (Ncount 0 T : ℝ)) +
        (T * Real.log T / (2 * Real.pi)) / ((Ncount 0 T : ℝ) * q) *
          (∫ u in (0 : ℝ)..q, positiveGapMass T u) := by
  have hD : T * Real.log T / (2 * Real.pi) ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT))
      (by positivity : 0 < 2 * Real.pi)).ne'
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [diagonalCenteredTriangle_exact hT hq.le]
  have halg (d n e v : ℝ) (hd : d ≠ 0) (hn' : n ≠ 0) :
      d / (2 * n * q) * (2 * v + q * (e / d)) =
        e / (2 * n) + d / (n * q) * v := by
    field_simp [hd, hn', hq.ne'] <;> ring
  exact halg _ _ _ _ hD hn

/-- The signed remainder is exactly the exterior tie mass times the width,
including ties with one endpoint on each side of the strip boundary. -/
theorem stripCenteredTriangle_remainder {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (x : ℝ) :
    centeredTriangle T q (stripCenter T x) - 2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u) =
      q * ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) *
        ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
          normalizedTiesOn T (centralStrip T x)) := by
  rw [← centeredTriangle_exact hT hq, centeredTriangle_eq_power_sub hq,
    centeredTriangle_eq_power_sub hq, stripCenter]
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [collision_eq_count_add_ordered_ties]
  have halg (v d n e s : ℝ) (hn' : n ≠ 0) :
      (v / d - q * (n / d * (1 + s))) - (v / d - q * ((n + e) / d)) =
        q * (n / d) * (e / n - s) := by
    simp only [div_eq_mul_inv]
    field_simp [hn']
    ring
  exact halg _ _ _ _ _ hn

private theorem transfer_strip_error {T q x e : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (hnorm : (Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi)) ≤ 2)
    (h : |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
      normalizedTiesOn T (centralStrip T x)| ≤ e) :
    |centeredTriangle T q (stripCenter T x) - 2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| ≤
      2 * q * e := by
  have hD : 0 ≤ (Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi)) :=
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le
      (Real.log_pos hT).le) (by positivity))
  rw [stripCenteredTriangle_remainder hT hN hq, abs_mul, abs_of_nonneg (mul_nonneg hq hD)]
  exact mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hnorm hq])
    h (abs_nonneg _) (by positivity)

/-- No frequency cutoff. The Ingham strip 3 log log T / log T leaves an
absolute O(q/log T) error, including the Fourier tails on both sides. -/
theorem wholeLine_triangle_ingham_slack :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      |centeredTriangle T q (stripCenter T (3 * Real.log (Real.log T))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| ≤ K * q / Real.log T := by
  obtain ⟨C,hC,h⟩ := eventually_ties_outside_three_loglog
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ), eventually_count_pos,
    tendsto_count_div_mainTerm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with T h hT hN hd
  intro q hq
  exact (transfer_strip_error hT hN hq hd.le h).trans_eq (by ring)

/-- With the Selberg fourth-moment and Conrey–Baluyot density inputs, the
same whole-line comparison has O(q exp(-c x)) slack for every 0 < c < 16/21. -/
theorem wholeLine_triangle_selberg_slack
    (hd : ConreyBaluyotDensityHypothesis) (hs : UnshiftedSelbergFourthMoment)
    {c : ℝ} (hc : 0 < c) (hc' : c < 16 / 21) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ q x : ℝ, 0 ≤ q → 0 ≤ x →
      |centeredTriangle T q (stripCenter T x) - 2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| ≤
        K * q * Real.exp (-(c*x)) := by
  obtain ⟨C,hC,h⟩ := eventually_ties_outside_strip_le_selberg_cubic hd hs hc hc'
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ), eventually_count_pos,
    tendsto_count_div_mainTerm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with T h hT hN hn
  intro q x hq hx
  exact (transfer_strip_error hT hN hq hn.le (h x hx)).trans_eq (by ring)

/-- Ingham gives room for every nonnegative moving width q(T) = o(log T). -/
theorem stripCenter_error_tendsto {q : ℝ → ℝ} (hq : ∀ᶠ T : ℝ in atTop, 0 ≤ q T)
    (hslow : Tendsto (fun T : ℝ => q T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => centeredTriangle T (q T) (stripCenter T (3 * Real.log (Real.log T))) -
      2 * (∫ u in (0 : ℝ)..q T, positiveGapMass T u)) atTop (𝓝 0) := by
  obtain ⟨K,_,h⟩ := wholeLine_triangle_ingham_slack
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hslow.const_mul K)
  filter_upwards [h,hq] with T h hp
  simpa only [Real.norm_eq_abs, mul_div_assoc] using h (q T) hp

/-- Under HMH the self-pair center alone has vanishing error uniformly over a
bounded interval of triangle widths. The full ordinate multiplicities enter HMH. -/
theorem diagonalCenter_of_horizontalMultiplicity
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) {Q ε : ℝ} (hQ : 0 ≤ Q) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc (0 : ℝ) Q,
      |centeredTriangle T q ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε := by
  let E := fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ)
  let D := fun T : ℝ => T * Real.log T / (2 * Real.pi)
  have he : Tendsto (fun T => E T / D T) atTop (𝓝 0) := by
    have h := (horizontalMultiplicity_iff_excess_ratio.mp hm).mul tendsto_count_div_mainTerm
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T hN
    change (E T / (Ncount 0 T : ℝ)) * ((Ncount 0 T : ℝ) / D T) = E T / D T
    rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  have hsmall := (he.const_mul Q).eventually
    (gt_mem_nhds (show Q * 0 < ε by simpa))
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with T hs hT
  intro q hq
  have hc : (actualCollision T : ℝ) = (Ncount 0 T : ℝ) + E T :=
    collision_eq_count_add_ordered_ties T
  have hpos : 0 ≤ E T / D T := div_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity))
  rw [← centeredTriangle_exact hT hq.1, centeredTriangle_eq_power_sub hq.1,
    centeredTriangle_eq_power_sub hq.1, hc]
  have hid (v n d e : ℝ) :
      (v / d - q * (n / d)) - (v / d - q * ((n + e) / d)) = q * (e / d) := by ring
  rw [hid, abs_of_nonneg (mul_nonneg hq.1 hpos)]
  exact (mul_le_mul_of_nonneg_right hq.2 hpos).trans_lt hs

/-- info: 'RiemannResearch.Analysis.PositiveGapFourierTruncation.wholeLine_triangle_ingham_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wholeLine_triangle_ingham_slack
/-- info: 'RiemannResearch.Analysis.PositiveGapFourierTruncation.wholeLine_triangle_selberg_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wholeLine_triangle_selberg_slack
#print axioms stripCenter_error_tendsto
#print axioms diagonalCenter_of_horizontalMultiplicity

#print axioms actual_triangle_frequency_tail_of_shortWindow
#print axioms squareBudget_le_cellTriangle
#print axioms triangle_frequency_tail
#print axioms actual_triangle_frequency_tail_of_cell_bound

/-- info: 'RiemannResearch.Analysis.PositiveGapFourierTruncation.diagonalCenteredTriangle_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonalCenteredTriangle_exact
/-- info: 'RiemannResearch.Analysis.PositiveGapFourierTruncation.diagonalCenteredTriangle_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonalCenteredTriangle_normalized

end RiemannResearch.Analysis.PositiveGapFourierTruncation
