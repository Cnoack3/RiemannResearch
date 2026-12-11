import RiemannResearch.RH.SparseParetoMarkedSelection
import RiemannResearch.RH.SparseParetoZeroFredholm
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroHorizontalMomentRate
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import RiemannResearch.Analysis.ShiftedXiZeroCount
import RiemannResearch.RH.MellinDPPIntensity

/-! # An empty-selection criterion at arbitrary mode cutoffs

Source: user-provided argument for the higher-rank criterion. The positive
parameter partition functions describe selections from actual labelled
occurrences. The estimates are uniform in the number of sparse modes.
The unconditional normalized estimate leaves the absolute test open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open RiemannResearch.Analysis.MontgomeryFormFactor
open RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open MellinFrequency

/-- Any summable squared-feature majorant on the unit window suffices. -/
def featureBudget : ℝ := ∑' k, Classical.choose feature_majorant k

theorem featureBudget_nonneg : 0 ≤ featureBudget :=
  tsum_nonneg (Classical.choose_spec feature_majorant).2.1

/-- Uniform bound for both finite partition functions, independent of rank. -/
def partitionBound (u : ℝ) : ℝ :=
  Real.exp (Real.cosh (|u| / 2) * featureBudget / (2 * Real.pi))

theorem partitionBound_pos (u : ℝ) : 0 < partitionBound u := Real.exp_pos _

def rowEnergy (N : ℕ) (x : ℝ) : ℝ := ∑ j : Fin N, ‖feature j.val x‖ ^ 2

theorem rowEnergy_le (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rowEnergy N x ≤ featureBudget := by
  obtain ⟨hs, h0, hM⟩ := Classical.choose_spec feature_majorant
  unfold rowEnergy
  calc
    _ ≤ ∑ j : Fin N, Classical.choose feature_majorant j.val :=
      Finset.sum_le_sum fun j _ => hM j.val x hx
    _ = ∑ j ∈ Finset.range N, Classical.choose feature_majorant j :=
      Fin.sum_univ_eq_sum_range _ N
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => h0 j)

private theorem coordinate_mem {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    ρ.im / T ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, hp, hl⟩ := mem_cutoff.mp hρ
  have hT := hp.trans_le hl
  exact ⟨div_nonneg hp.le hT.le, (div_le_one hT).mpr hl⟩

/-- The unnormalized trace numerator counts all modes at every label. -/
def rankMass (N : ℕ) (T u : ℝ) : ℝ :=
  realSum T (fun ρ => coshDefect u ρ * rowEnergy N (ρ.im / T))

theorem rankMass_nonneg (N : ℕ) (T u : ℝ) : 0 ≤ rankMass N T u :=
  realSum_nonneg T _ (fun ρ _ => mul_nonneg (coshDefect_nonneg u ρ)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem first_le_row {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖feature 0 x‖ ^ 2 ≤ rowEnergy N x := by
  rw [rowEnergy, Fin.sum_univ_eq_sum_range (fun j => ‖feature j x‖ ^ 2) N]
  exact Finset.single_le_sum (f := fun j : ℕ => ‖feature j x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hN)

theorem markedMass_le_rankMass {N : ℕ} (hN : 0 < N) (T u : ℝ) :
    markedMass T u ≤ rankMass N T u := by
  unfold markedMass rankMass
  exact realSum_mono T _ _ fun ρ _ =>
    mul_le_mul_of_nonneg_left (first_le_row hN (ρ.im / T)) (coshDefect_nonneg u ρ)

theorem rankMass_le (N : ℕ) (T u : ℝ) :
    rankMass N T u ≤ featureBudget * coshMass T u := by
  rw [mul_comm, coshMass, ← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  exact mul_le_mul_of_nonneg_left (rowEnergy_le N (coordinate_mem hρ)) (coshDefect_nonneg u ρ)

theorem trace_sample_eq (N : ℕ) (T : ℝ) (a : ℂ → ℝ) :
    (occurrenceGram N T a).trace.re = sampleScale T *
      realSum T (fun ρ => a ρ * rowEnergy N (ρ.im / T)) := by
  rw [trace_weighted_gram, realSum_eq_copies, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [labelDiagonal_eq, mul_left_comm]
  rfl

theorem marked_trace_le (N : ℕ) (T u : ℝ) :
    (occurrenceGram N T (horizontalMark u)).trace.re ≤
      Real.cosh (|u| / 2) * featureBudget / (2 * Real.pi) := by
  let C := Real.cosh (|u| / 2) * featureBudget
  have hC : 0 ≤ C := mul_nonneg (Real.cosh_pos _).le featureBudget_nonneg
  rw [trace_sample_eq]
  have h : realSum T (fun ρ => horizontalMark u ρ * rowEnergy N (ρ.im / T)) ≤
      (Ncount 0 T : ℝ) * C := by
    rw [← realSum_one T, ← realSum_mul_const]
    apply realSum_mono
    intro ρ hρ
    rw [one_mul]
    have hb : horizontalMark u ρ ≤ Real.cosh (|u| / 2) := by
      rw [horizontalMark, Real.cosh_le_cosh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |u| / 2)]
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left (displacement_lt_half hρ).le (abs_nonneg u)
    exact mul_le_mul hb (rowEnergy_le N (coordinate_mem hρ))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.cosh_pos _).le
  refine (mul_le_mul_of_nonneg_left h (by unfold sampleScale; positivity)).trans ?_
  by_cases hn : (Ncount 0 T : ℝ) = 0
  · rw [hn, zero_mul, mul_zero]
    exact div_nonneg hC (by positivity)
  · exact le_of_eq (by unfold sampleScale C; field_simp)

theorem trace_defect_eq (N : ℕ) (T u : ℝ) :
    (occurrenceGram N T (horizontalMark u) - occurrenceGram N T 1).trace.re =
      sampleScale T * rankMass N T u := by
  rw [Matrix.trace_sub, Complex.sub_re, trace_sample_eq, trace_sample_eq, ← mul_sub,
    rankMass, realSum_eq_copies, realSum_eq_copies, realSum_eq_copies, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [← sub_mul]
  rfl

/-- Occurrence normalization, also valid for an empty cutoff. -/
def occurrenceScale (T : ℝ) : ℝ := 2 * Real.pi * (Ncount 0 T : ℝ)

theorem scaled_trace_defect (N : ℕ) (T u : ℝ) :
    occurrenceScale T *
      (occurrenceGram N T (horizontalMark u) - occurrenceGram N T 1).trace.re =
      rankMass N T u := by
  rw [trace_defect_eq]
  by_cases hn : Ncount 0 T = 0
  · have : IsEmpty (Copies T) := Fintype.card_eq_zero_iff.mp ((card_copies T).trans hn)
    simp [rankMass, realSum_eq_copies]
  · have hc : (Ncount 0 T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    unfold occurrenceScale sampleScale
    field_simp

/-- The unnormalized difference of the two empty-event probabilities. -/
def scaledEmptyGap (N : ℕ) (T u : ℝ) : ℝ := occurrenceScale T * emptyGap N T u

theorem emptyGap_nonneg (N : ℕ) (T u : ℝ) : 0 ≤ emptyGap N T u := by
  rw [emptyGap_eq]
  have ha := zero_le_one.trans (one_le_labelNormalizer N T)
  have hb := labelNormalizer_le_marked N T u
  exact div_nonneg (sub_nonneg.mpr hb) (mul_nonneg ha (ha.trans hb))

theorem scaledEmptyGap_nonneg (N : ℕ) (T u : ℝ) : 0 ≤ scaledEmptyGap N T u :=
  mul_nonneg (by unfold occurrenceScale; positivity) (emptyGap_nonneg N T u)

/-- Explicit rank-independent comparison. The lower estimate retains the
true product of the two normalizers before using the uniform bound. -/
theorem scaled_empty_bounds (N : ℕ) (T u : ℝ) :
    rankMass N T u ≤ partitionBound u ^ 2 * scaledEmptyGap N T u ∧
    scaledEmptyGap N T u ≤ partitionBound u * rankMass N T u := by
  obtain ⟨hz,hl,hh⟩ := marked_determinant_bounds N T u
  have ha := determinant_one N T
  have hb := marked_determinant N T u
  simp only [occurrenceDet, one_smul] at ha hb
  simp only [ha, hb, Complex.ofReal_re] at hz hl hh
  have hm : markedNormalizer N T u ≤ partitionBound u :=
    hz.trans (Real.exp_le_exp.mpr (marked_trace_le N T u))
  have h0 := one_le_labelNormalizer N T
  have h1 := labelNormalizer_le_marked N T u
  have h2 := zero_lt_one.trans_le h0
  have h3 := h2.trans_le h1
  have h4 : 1 ≤ labelNormalizer N T * markedNormalizer N T u :=
    one_le_mul_of_one_le_of_one_le h0 (h0.trans h1)
  have h5 : labelNormalizer N T * markedNormalizer N T u ≤ partitionBound u ^ 2 := by
    rw [sq]
    exact mul_le_mul (h1.trans hm) hm h3.le (partitionBound_pos u).le
  have hs : 0 ≤ occurrenceScale T := by unfold occurrenceScale; positivity
  have he : labelNormalizer N T * markedNormalizer N T u * scaledEmptyGap N T u =
      occurrenceScale T * (markedNormalizer N T u - labelNormalizer N T) := by
    rw [scaledEmptyGap, emptyGap_eq]
    field_simp
  constructor
  · have h := mul_le_mul_of_nonneg_left hl hs
    rw [scaled_trace_defect, ← he] at h
    exact h.trans (mul_le_mul_of_nonneg_right h5 (scaledEmptyGap_nonneg N T u))
  · have h := mul_le_mul_of_nonneg_left hh hs
    rw [mul_left_comm (occurrenceScale T), scaled_trace_defect, ← he] at h
    exact (le_mul_of_one_le_left (scaledEmptyGap_nonneg N T u) h4).trans
      (h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (marked_trace_le N T u))
        (rankMass_nonneg N T u)))

/-- The bound on the unnormalized gap has no dependence on the mode cutoff. -/
def energyFactor (u : ℝ) : ℝ :=
  partitionBound u * (featureBudget * (4 * (Real.cosh (|u|/2) - 1)))

theorem energyFactor_nonneg (u : ℝ) : 0 ≤ energyFactor u :=
  mul_nonneg (partitionBound_pos u).le (mul_nonneg featureBudget_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_cosh _))))

theorem scaledEmptyGap_le_energy (N : ℕ) (T u : ℝ) :
    scaledEmptyGap N T u ≤ energyFactor u * horizontalEnergy T := by
  rw [energyFactor, mul_assoc, mul_assoc]
  exact (scaled_empty_bounds N T u).2.trans (mul_le_mul_of_nonneg_left
    ((rankMass_le N T u).trans (mul_le_mul_of_nonneg_left
      (coshMass_le_horizontalEnergy_sharp T u) featureBudget_nonneg))
    (partitionBound_pos u).le)

/-- The full sampling window is below the first positive ordinate. Thus
the first mode has a strictly positive minimum on the *whole* window. -/
theorem first_feature_floor :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖feature 0 x‖ ^ 2 := by
  have hc : Continuous (fun x => ‖feature 0 x‖ ^ 2) :=
    (modeFeature_continuous (index 0)).norm.pow 2
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨‖feature 0 x‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr ?_), fun y hy => hm hy⟩
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]
    exact first_feature_at_origin_ne_zero
  have hz : riemannZeta (criticalPoint x) ≠ 0 := by
    intro hz
    have hmem : criticalPoint x ∈ cutoff 1 :=
      mem_cutoff_iff_zeta.mpr ⟨hz, by simpa [criticalPoint] using h,
        by simpa [criticalPoint] using hx.2⟩
    rw [RiemannResearch.Analysis.ShiftedXiZeroCount.cutoff_empty_through_twelve
      (by norm_num : (1 : ℝ) ≤ 12)] at hmem
    exact Finset.notMem_empty _ hmem
  have he : zetaEnvelope x ≠ 0 := div_ne_zero hz (criticalPoint_ne_zero x)
  rw [feature, index_zero, modeFeature_zero_formula]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne'))
    (mul_ne_zero he (residueSymbol_zero_ne_zero x))

/-- Pointwise reverse inequality for all heights. Even a zero very close
to the top of the window is detected. -/
theorem energy_le_scaledEmptyGap {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖feature 0 x‖ ^ 2)
    {N : ℕ} (hN : 0 < N) (T u : ℝ) :
    horizontalEnergy T * (u ^ 2 / 2 * m) ≤ partitionBound u ^ 2 * scaledEmptyGap N T u := by
  refine le_trans ?_ ((markedMass_le_rankMass hN T u).trans (scaled_empty_bounds N T u).1)
  rw [horizontalEnergy, ← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  calc
    _ = (u * (ρ.re - 1/2)) ^ 2 / 2 * m := by ring
    _ ≤ _ := mul_le_mul (Real.sq_div_two_le_cosh_sub_one _) (hf _ (coordinate_mem hρ))
      hm (coshDefect_nonneg u ρ)

/-- Signed prime-rectangle control of the absolute selection gap. The
reciprocal frequency here is distinct from the fixed horizontal mark. -/
theorem scaledEmptyGap_le_contour {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (N : ℕ) (u : ℝ) :
    scaledEmptyGap N T u ≤ 4 * energyFactor u * (T ^ 2 * contourResidual A T T⁻¹) := by
  have hT := hA.trans_le hAT
  have h := horizontalEnergy_mul_le hA hAT hb hreg (inv_nonneg.mpr hT.le)
    (show T⁻¹ * T ≤ 1 by simp [hT.ne'])
  have he : horizontalEnergy T ≤ 4 * (T ^ 2 * contourResidual A T T⁻¹) := by
    calc
      _ = 4 * (T ^ 2 * (horizontalEnergy T * (T⁻¹ ^ 2 / 4))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg T)) (by norm_num)
  rw [mul_comm 4, mul_assoc]
  exact (scaledEmptyGap_le_energy N T u).trans
    (mul_le_mul_of_nonneg_left he (energyFactor_nonneg u))

theorem scaledEmptyGap_eq_zero_of_RH (h : RiemannHypothesis) (N : ℕ) (T u : ℝ) :
    scaledEmptyGap N T u = 0 := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  have he := (horizontalEnergy_eq_zero_iff T).mpr (hcrit.mpr h T)
  exact le_antisymm ((scaledEmptyGap_le_energy N T u).trans_eq (by rw [he, mul_zero]))
    (scaledEmptyGap_nonneg N T u)

/-- No rate of growth or monotonicity is required. The first mode need
only be present eventually, so any fixed positive rank also works. -/
theorem cofinal_scaled_empty_iff_RH {u : ℝ} (hu : u ≠ 0)
    {rank : ℝ → ℕ} (hr : ∀ᶠ T in atTop, 0 < rank T) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T ≥ H, scaledEmptyGap (rank T) T u < ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_markedMass_iff_RH hu).mp
    intro ε hε H
    obtain ⟨B,hB⟩ := eventually_atTop.mp hr
    have hp := pow_pos (partitionBound_pos u) 2
    obtain ⟨T,hT,hs⟩ := h _ (div_pos hε hp) (max H B)
    refine ⟨T, (le_max_left _ _).trans hT, ?_⟩
    have hm := markedMass_le_rankMass (hB T ((le_max_right _ _).trans hT)) T u
    exact (hm.trans (scaled_empty_bounds _ _ _).1).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hs)
  · intro h ε hε H
    exact ⟨H, le_rfl, by rw [scaledEmptyGap_eq_zero_of_RH h]; exact hε⟩

theorem growing_rank_empty_iff_RH {u : ℝ} (hu : u ≠ 0)
    {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => scaledEmptyGap (rank T) T u) atTop (𝓝 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    have he : ∀ᶠ T in atTop, 0 < rank T := hr.eventually_ge_atTop 1
    apply (cofinal_scaled_empty_iff_RH hu he).mp
    intro ε hε H
    obtain ⟨T, hT, hs⟩ := ((eventually_ge_atTop H).and (h.eventually_lt_const hε)).exists
    exact ⟨T,hT,hs⟩
  · intro h
    simp only [scaledEmptyGap_eq_zero_of_RH h]
    exact tendsto_const_nhds

open RiemannResearch.Analysis in
/-- Exact limitation of dyadic phase estimates. Altering any test on an
initial segment changes neither its dyadic difference nor any finite
combination of those differences once the lower endpoint passes that
segment. The tests may be chosen separately at every height and frequency. -/
theorem dyadic_prefix_invariance {H T : ℝ} (hT : 0 ≤ T) (hH : H ≤ T)
    {f g : ℂ → ℂ} (h : ∀ ρ ∈ cutoff (2 * T), H < ρ.im → f ρ = g ρ) :
    ActualZeroOrdinate.sum (2 * T) f -
      ActualZeroOrdinate.sum T f =
    ActualZeroOrdinate.sum (2 * T) g -
      ActualZeroOrdinate.sum T g := by
  classical
  have he : ActualZeroOrdinate.sum T f -
      ActualZeroOrdinate.sum T g =
      ActualZeroOrdinate.sum (2 * T) f -
      ActualZeroOrdinate.sum (2 * T) g := by
    unfold ActualZeroOrdinate.sum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_subset (cutoff_subset_of_le (show T ≤ 2*T by linarith))
    intro ρ hρ hmiss
    have hl : T < ρ.im := by
      obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
      exact lt_of_not_ge (fun ht => hmiss (mem_cutoff.mpr ⟨hz,hp,ht⟩))
    rw [h ρ hρ (hH.trans_lt hl), sub_self]
  linear_combination -he

/-- The unconditional height-normalized rate for the absolute observable. -/
theorem scaledEmptyGap_div_height_isBigO (rank : ℝ → ℕ) (u : ℝ) :
    Asymptotics.IsBigO atTop (fun T : ℝ => scaledEmptyGap (rank T) T u / T)
      horizontalLogRate := by
  refine Asymptotics.IsBigO.trans ?_ horizontalEnergy_div_height_isBigO_loglog_sq_div_log
  apply Asymptotics.IsBigO.of_bound (energyFactor u)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.norm_of_nonneg (div_nonneg (scaledEmptyGap_nonneg _ _ _) hT.le),
    Real.norm_of_nonneg (div_nonneg (horizontalEnergy_nonneg T) hT.le), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (scaledEmptyGap_le_energy _ _ _) hT.le

private theorem emptyGap_of_scaled_rate (rank : ℝ → ℕ) (u : ℝ) (rate : ℝ → ℝ)
    (hrate : Asymptotics.IsBigO atTop (fun T : ℝ => scaledEmptyGap (rank T) T u / T) rate) :
    Asymptotics.IsBigO atTop (fun T : ℝ => emptyGap (rank T) T u)
      (fun T => rate T / Real.log T) := by
  have h := hrate.mul
    (Asymptotics.isBigO_refl (fun T : ℝ => (Real.log T)⁻¹) atTop)
  simp only [← div_eq_mul_inv] at h
  refine Asymptotics.IsBigO.trans ?_ h
  apply Asymptotics.IsBigO.of_bound 2
  have hc : 1 / (4 * Real.pi) < 1 / (2 * Real.pi) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [Real.pi_pos]
  filter_upwards [eventually_count_ge_log_of_lt hc, eventually_gt_atTop (1 : ℝ)] with T hn hT
  have ht : 0 < T := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hs : T * Real.log T ≤ 2 * occurrenceScale T := by
    have hr := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4 * Real.pi)
    unfold occurrenceScale
    calc
      _ = 4 * Real.pi * (1 / (4 * Real.pi) * T * Real.log T) := by field_simp
      _ ≤ _ := hr.trans_eq (by ring)
  have hd (x : ℝ) : x / T / Real.log T = x / (T * Real.log T) := by ring
  rw [Real.norm_of_nonneg (emptyGap_nonneg _ _ _), Real.norm_of_nonneg
    (div_nonneg (div_nonneg (scaledEmptyGap_nonneg _ _ _) ht.le) hl.le),
    hd, ← mul_div_assoc, le_div_iff₀ (mul_pos ht hl)]
  exact (mul_le_mul_of_nonneg_left hs (emptyGap_nonneg _ _ _)).trans_eq (by
    unfold scaledEmptyGap
    ring)

/-- Dividing by the actual occurrence count gains one more logarithm.
The estimate holds even if the rank oscillates or vanishes. -/
theorem emptyGap_isBigO (rank : ℝ → ℕ) (u : ℝ) :
    Asymptotics.IsBigO atTop (fun T : ℝ => emptyGap (rank T) T u)
      (fun T => horizontalLogRate T / Real.log T) :=
  emptyGap_of_scaled_rate rank u horizontalLogRate (scaledEmptyGap_div_height_isBigO rank u)

/-- Selberg's one-log zero-density estimate gives a squared inverse-log rate for the
empty-selection gap at every rank. The analytic estimate is an explicit input.
See A. Simonič, *Explicit zero density estimate for the Riemann zeta-function
near the critical line*, https://arxiv.org/abs/1910.08274. -/
theorem emptyGap_isBigO_inv_log_sq_of_selberg (rank : ℝ → ℕ) (u a : ℝ) (ha : 0 < a)
    (hD : UniformSelbergDensity a) :
    Asymptotics.IsBigO atTop (fun T : ℝ => emptyGap (rank T) T u)
      (fun T : ℝ => 1 / (Real.log T)^2) := by
  have hE := horizontalEnergy_div_height_isBigO_inv_log a ha hD
  have hb : Asymptotics.IsBigO atTop (fun T : ℝ => scaledEmptyGap (rank T) T u / T)
      (fun T : ℝ => horizontalEnergy T / T) := by
    apply Asymptotics.IsBigO.of_bound (energyFactor u)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_of_nonneg (div_nonneg (scaledEmptyGap_nonneg _ _ _) hT.le),
      Real.norm_of_nonneg (div_nonneg (horizontalEnergy_nonneg T) hT.le), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (scaledEmptyGap_le_energy _ _ _) hT.le
  simpa only [div_div, ← sq] using
    emptyGap_of_scaled_rate rank u (fun T : ℝ => 1 / Real.log T) (hb.trans hE)

#print axioms emptyGap_isBigO_inv_log_sq_of_selberg

theorem emptyGap_tendsto_zero (rank : ℝ → ℕ) (u : ℝ) :
    Tendsto (fun T : ℝ => emptyGap (rank T) T u) atTop (𝓝 0) := by
  apply (emptyGap_isBigO rank u).trans_tendsto
  simpa only [div_eq_mul_inv, Function.comp_def, zero_mul] using
    horizontalLogRate_tendsto_zero.mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

/-- The two empty probabilities have the same Fredholm limit unconditionally. -/
theorem marked_empty_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) (u : ℝ) :
    Tendsto (fun T => ((markedSubsetLaw (rank T) T u ∅).toReal : ℂ)) atTop
      (𝓝 (localFredholm (Set.Ioc 0 1) 1)⁻¹) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (emptyGap_tendsto_zero rank u)
  simpa only [Function.comp_def, emptyGap, Complex.ofReal_sub, Complex.ofReal_zero,
    sub_sub_cancel, sub_zero] using (emptySelection_tendsto hr).sub h

#print axioms marked_label_ensemble
#print axioms marked_determinant_bounds
#print axioms scaled_empty_bounds
#print axioms energy_le_scaledEmptyGap
#print axioms cofinal_scaled_empty_iff_RH
#print axioms growing_rank_empty_iff_RH
#print axioms emptyGap_isBigO
#print axioms scaledEmptyGap_le_contour
#print axioms marked_empty_tendsto

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
