import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.MicroscopicSquareTailCriteria
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryGapTailDensity
import RiemannResearch.Analysis.MicroscopicWindowSubdivision
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local square tails from long-window variance

The finite packing estimate uses the actual clipped count with all multiplicities.
At every fixed short width a relative long-window second-moment upper bound gives
uniform integrability of the square. This supplies the moment transfer used in
the physical convolution criterion in `CONTINUOUS_DPP_SPECTRAL_RIGIDITY.md`.
For the arithmetic variance input see Selberg's estimate as stated in Goldston,
Theorem 8 (10.5), https://arxiv.org/abs/math/0412313.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.MicroscopicWindowTailVariance
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open MicroscopicCountTail MicroscopicRankCover MicroscopicSquareTailCriteria
open MontgomeryPositiveGap ZeroDPPRankVacancy

private theorem pulse_split_below_ordinate {x T t a b : ℝ}
    (hx : x ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ x) :
    windowPulse T (a + b) x t = windowPulse T a x t + windowPulse T b x (t + a) := by
  have hax : a ≤ x := by linarith
  have hbx : b ≤ x := by linarith
  simp only [windowPulse, min_eq_right hx, max_eq_right (sub_nonneg.mpr hab),
    max_eq_right (sub_nonneg.mpr hax), max_eq_right (sub_nonneg.mpr hbx),
    pulse, Set.indicator, mem_Ioc]
  split_ifs <;> grind

/-- Pack disjoint translated cells inside their combined window below the first ordinate. -/
theorem sum_cells_le_window (T t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hfloor : ∀ c : Copies T, (k : ℝ) * h ≤ c.1.1.im) :
    (∑ i ∈ Finset.range k, actualWindowCount T h (t + (i : ℝ) * h)) ≤
      actualWindowCount T ((k : ℝ) * h) t := by
  induction k with
  | zero => simpa using actual_window_nonneg T 0 t
  | succ k ih =>
    simp only [Nat.cast_succ, add_mul, one_mul] at hfloor ⊢
    rw [Finset.sum_range_succ]
    have hk := ih (fun c => (le_add_of_nonneg_right hh).trans (hfloor c))
    apply (add_le_add hk (le_refl _)).trans_eq
    unfold actualWindowCount windowCount
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => (pulse_split_below_ordinate
      (mem_cutoff.mp c.1.2).2.2 (mul_nonneg (Nat.cast_nonneg _) hh) hh (hfloor c)).symm)

private theorem sum_crowded_sq_le {k J : ℕ} {y : ℕ → ℝ} {A c : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : (∑ i ∈ Finset.range k, y i) ≤ A)
    (hc : 2 * c ≤ (J : ℝ)) :
    (∑ i ∈ Finset.range k, if (J : ℝ) < y i then (y i) ^ 2 else 0) ≤ 4 * (A - c) ^ 2 := by
  have hA := (Finset.sum_nonneg (fun i _ => hy i)).trans hs
  have hle (i : ℕ) (hi : i ∈ Finset.range k) : y i ≤ A :=
    (Finset.single_le_sum (fun j _ => hy j) hi).trans hs
  by_cases hJ : A ≤ J
  · rw [Finset.sum_eq_zero (fun i hi => if_neg (not_lt.mpr ((hle i hi).trans hJ)))]
    positivity
  · have hb : (∑ i ∈ Finset.range k, if (J : ℝ) < y i then (y i) ^ 2 else 0) ≤
        ∑ i ∈ Finset.range k, A * y i := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · simpa only [pow_two] using mul_le_mul_of_nonneg_right (hle i hi) (hy i)
      · exact mul_nonneg hA (hy i)
    rw [← Finset.mul_sum] at hb
    have hA2 := hb.trans (mul_le_mul_of_nonneg_left hs hA)
    have hadd : A ≤ 2 * (A - c) := by linarith [lt_of_not_ge hJ]
    have hsquare := mul_self_le_mul_self hA hadd
    nlinarith only [hA2, hsquare]

private theorem centered_square_integrable (T h m : ℝ) :
    Integrable (fun t => actualCenteredCount T h m t ^ 2) := by
  unfold actualCenteredCount
  simp_rw [centeredCount_sq_expansion]
  exact ((windowCount_sq_integrable _ _ _ _).sub
    ((windowCount_integrable _ _ _ _).const_mul (2 * m))).add
    ((pulse_integrable 0 T).const_mul (m ^ 2))

/-- Pack k equal short windows inside one long window. Integrating over their
common origin keeps the exact finite-height mean and all multiplicities. -/
theorem packed_window_square_tail {T b R : ℝ} {k J : ℕ}
    (hT : 1 < T) (hb : 0 ≤ b) (hk : (k : ℝ) * b ≤ R)
    (hfloor : ∀ c : Copies T, R / (Real.log T / (2 * Real.pi)) ≤ c.1.1.im)
    (hJ : 2 * unfoldedWindowMean T R ≤ (J : ℝ)) :
    (k : ℝ) * truncatedWindowSecondMoment T b J ≤ 4 * unfoldedWindowVariance T R := by
  let L := Real.log T / (2 * Real.pi)
  let h := b / L
  let H := R / L
  let m := unfoldedWindowMean T R
  let g := fun t : ℝ => if (J : ℝ) < actualWindowCount T h t then (actualWindowCount T h t) ^ 2 else 0
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hh : 0 ≤ h := div_nonneg hb hL.le
  have hw : (k : ℝ) * h ≤ H := by
    simpa only [h, H, mul_div_assoc] using div_le_div_of_nonneg_right hk hL.le
  have hgi : Integrable g := truncatedSquare_integrable (fun c : Copies T => c.1.1.im) T h J
  have hshift (i : ℕ) : Integrable (fun t : ℝ => g (t + (i : ℝ) * h)) := hgi.comp_add_right _
  have hi := integrable_finsetSum (Finset.range k) (fun i _ => hshift i)
  have hi' := (centered_square_integrable T H m).const_mul 4
  have hbound := integral_mono hi hi' (fun t => by
    change (∑ i ∈ Finset.range k, g (t + (i : ℝ) * h)) ≤
      4 * (actualWindowCount T H t - m * pulse 0 T t) ^ 2
    apply sum_crowded_sq_le (fun i => actual_window_nonneg T h (t + (i : ℝ) * h))
    · exact (sum_cells_le_window T t hh k (fun c => hw.trans (hfloor c))).trans
        (actualWindowCount_mono_width T t hw)
    · simp only [pulse, Set.indicator]
      split_ifs
      · simpa [m] using hJ
      · simp)
  rw [integral_finsetSum (Finset.range k) (fun i _ => hshift i), integral_const_mul] at hbound
  simp_rw [integral_add_right_eq_self g] at hbound
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  change (k : ℝ) * ((∫ t : ℝ, g t) / T) ≤ 4 * ((∫ t : ℝ, actualCenteredCount T H m t ^ 2) / T)
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hbound (zero_lt_one.trans hT).le

private theorem width_supported (R : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ c : Copies T, R / (Real.log T / (2 * Real.pi)) ≤ c.1.1.im := by
  obtain ⟨d, hd, hfloor⟩ := exists_ordinate_floor
  have hw : Tendsto (fun T : ℝ => R / (Real.log T / (2 * Real.pi))) atTop (𝓝 0) := by
    simp_rw [div_div_eq_mul_div]
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (R * (2 * Real.pi))
  filter_upwards [hw.eventually (gt_mem_nhds hd)] with T hT c
  exact hT.le.trans (hfloor T c)

/-- The quadratic energy of an integer dilation is bounded by k squared
times that of the original window. -/
theorem eventually_window_energy_integer_dilation (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T ((k : ℝ) * R) ≤
      (k : ℝ) ^ 2 * unfoldedWindowEnergy T R := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), width_supported R, width_supported ((k : ℝ) * R)]
    with T hT hf hfk
  let L := Real.log T / (2 * Real.pi)
  let h := R / L
  let f := fun t : ℝ => (actualWindowCount T h t) ^ 2
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hh : 0 ≤ h := div_nonneg hR hL.le
  have he (t : ℝ) : (actualWindowCount T ((k : ℝ) * h) t) ^ 2 ≤
      (k : ℝ) * ∑ i ∈ Finset.range k, f (t + (i : ℝ) * h) := by
    let y := fun i : ℕ => actualWindowCount T h (t + (i : ℝ) * h)
    have hsub := MicroscopicWindowSubdivision.actualWindowCount_le_subdivided T t hh k
    have hsq := mul_self_le_mul_self (actual_window_nonneg T ((k : ℝ) * h) t) hsub
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ)) y
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hsq' : (actualWindowCount T ((k : ℝ) * h) t) ^ 2 ≤ (∑ i ∈ Finset.range k, y i) ^ 2 := by
      simpa only [y, pow_two] using hsq
    exact hsq'.trans hcs
  have hfi : Integrable f := windowCount_sq_integrable _ _ _ _
  have hshift (i : ℕ) : Integrable (fun t : ℝ => f (t + (i : ℝ) * h)) := hfi.comp_add_right _
  have hs := integrable_finsetSum (Finset.range k) (fun i _ => hshift i)
  have hI := integral_mono (windowCount_sq_integrable (Finset.univ : Finset (Copies T))
    (fun c => c.1.1.im) T ((k : ℝ) * h)) (hs.const_mul (k : ℝ)) he
  rw [integral_const_mul, integral_finsetSum (Finset.range k) (fun i _ => hshift i)] at hI
  simp_rw [integral_add_right_eq_self f] at hI
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hI
  have hkh : (k : ℝ) * h = ((k : ℝ) * R) / L := by simp [h, mul_div_assoc]
  have hI' := div_le_div_of_nonneg_right hI (zero_lt_one.trans hT).le
  change (∫ t : ℝ, actualWindowCount T ((k : ℝ) * h) t ^ 2) / T ≤
    ((k : ℝ) * ((k : ℝ) * (∫ t : ℝ, actualWindowCount T h t ^ 2))) / T at hI'
  rw [hkh, integral_actualWindowCount_sq T _ hfk, integral_actualWindowCount_sq T _ hf] at hI'
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  simpa only [h, L, pow_two, mul_assoc, mul_div_assoc] using hI'

/-- The relative second-moment error may be tested at cofinally large fixed
widths. Integer dilation upgrades the single-width version. -/
theorem cofinalShortWindowUpper_iff_shortWindowUpper :
    CofinalShortWindowSecondMomentUpper ↔ ShortWindowSecondMomentUpper := by
  constructor
  · intro h ε hε
    exact h ε hε 1
  · intro h ε hε B
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 B)
    have hkpos : 0 < (k : ℝ) := (le_max_left _ _).trans_lt hk
    obtain ⟨R, hR, hE⟩ := h (ε / k) (div_pos hε hkpos)
    have hB : B ≤ (k : ℝ) * R :=
      ((le_max_right _ _).trans hk.le).trans (le_mul_of_one_le_right hkpos.le hR)
    refine ⟨(k : ℝ) * R, hB, ?_⟩
    filter_upwards [hE, eventually_window_energy_integer_dilation k (zero_le_one.trans hR)]
      with T hT hd
    change unfoldedWindowEnergy T R ≤ R ^ 2 + (ε / k) * R at hT
    change unfoldedWindowEnergy T ((k : ℝ) * R) ≤ ((k : ℝ) * R) ^ 2 + ε * ((k : ℝ) * R)
    calc
      _ ≤ (k : ℝ) ^ 2 * (R ^ 2 + (ε / k) * R) := hd.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg _))
      _ = _ := by field_simp [hkpos.ne']

/-- A single short-window second-moment upper estimate suffices to transfer
squared counts at every fixed width. The local square tail can be made
arbitrarily small before the height is sent to infinity. -/
theorem vanishingTranslatedSquareTail_of_shortWindowUpper
    (hupper : ShortWindowSecondMomentUpper) {b : ℝ} (hb : 0 < b) :
    VanishingTranslatedSquareTail b := by
  intro ε hε
  let δ := ε / (32 * b)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, hR, hE⟩ := cofinalShortWindowUpper_iff_shortWindowUpper.mpr hupper δ hδ (2 * b)
  have hRpos : 0 < R := (mul_pos (by norm_num) hb).trans_le hR
  let k := ⌊R / b⌋₊
  have hkb : (k : ℝ) * b ≤ R := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg hRpos.le hb.le))
  have hnext : R < ((k : ℝ) + 1) * b := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (R / b))
  have hlarge : R ≤ 2 * ((k : ℝ) * b) := by nlinarith only [hnext, hR]
  have hkpos : 0 < (k : ℝ) := by
    by_contra! h
    have hx := mul_nonpos_of_nonpos_of_nonneg h hb.le
    linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (R + 1))
  refine ⟨J, ?_⟩
  have hm := unfoldedWindowMean_tendsto R
  have herr := (hm.pow 2).eventually_const_lt (show R ^ 2-δ * R < R ^ 2 by
    linarith [mul_pos hδ hRpos])
  filter_upwards [hE, eventually_gt_atTop (1 : ℝ), width_supported R, herr,
    hm.eventually_lt_const (show R < R + 1 by linarith),
    eventually_unfoldedWindowEnergy_eq_mean_sq_add_variance hRpos.le]
    with T hET hT hf hlow hmean he
  change unfoldedWindowEnergy T R ≤ R ^ 2 + δ * R at hET
  have htail := packed_window_square_tail hT hb.le hkb hf
    (show 2 * unfoldedWindowMean T R ≤ (J : ℝ) by linarith)
  have hv : unfoldedWindowVariance T R ≤ 2 * δ*R := by linarith only [he, hET, hlow]
  have hrate : 16 * δ*b = ε / 2 := by
    dsimp [δ]
    field_simp [hb.ne']
    ring
  have hbnd := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 8 * δ by positivity)
  have hmul : (k : ℝ) * truncatedWindowSecondMoment T b J ≤ (k : ℝ) * (ε / 2) := by
    calc
      _ ≤ 4 * unfoldedWindowVariance T R := htail
      _ ≤ 8 * δ*R := by linarith only [hv]
      _ ≤ 8 * δ*(2 * ((k : ℝ) * b)) := hbnd
      _ = (k : ℝ) * (ε / 2) := by rw [← hrate]; ring
  exact (le_of_mul_le_mul_left hmul hkpos).trans_lt (by linarith)

end RiemannResearch.Analysis.MicroscopicWindowTailVariance
