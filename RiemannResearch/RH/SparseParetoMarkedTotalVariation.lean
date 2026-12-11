import RiemannResearch.RH.SparseParetoEmptyCriterion
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Total variation of horizontal marking on actual occurrence subsets

On the common finite space of subsets of the labelled occurrences, all marked
weights dominate the original weights. Normalization leaves a common part
whose mass is the ratio of the partition functions. The empty event gives a
lower bound on the event total variation, on the same scale up to a uniformly
bounded partition function.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open RiemannResearch.Analysis.MontgomeryFormFactor
open RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector

/-- Signed change in the probability of a finite event. Every event on this
finite sample space has this representation. -/
def labelEventGap (N : ℕ) (T u : ℝ) (A : Finset (Finset (Copies T))) : ℝ :=
  (∑ s ∈ A, (occurrenceSubsetLaw N T s).toReal) -
    ∑ s ∈ A, (markedSubsetLaw N T u s).toReal

open scoped Classical in
/-- Maximum absolute probability difference over all events of labelled subsets. -/
def markedLabelTV (N : ℕ) (T u : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun A => |labelEventGap N T u A|)

private theorem finite_event_bound {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    {r : ℝ} (hr : r ≤ 1) (hq : ∀ i, r * p i ≤ q i) (A : Finset ι) :
    |(∑ i ∈ A, p i) - ∑ i ∈ A, q i| ≤ 1 - r := by
  classical
  let d := fun i => q i - r * p i
  have h0 (i : ι) : 0 ≤ d i := sub_nonneg.mpr (hq i)
  have hd : ∑ i, d i = 1 - r := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hQ, mul_one]
  have hdp : 0 ≤ ∑ i ∈ A, d i := Finset.sum_nonneg fun i _ => h0 i
  have hdu : ∑ i ∈ A, d i ≤ 1-r := by
    rw [← hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => h0 i
  have hp0 : 0 ≤ ∑ i ∈ A, p i := Finset.sum_nonneg fun i _ => hp i
  have hp1 : ∑ i ∈ A, p i ≤ 1 := by
    rw [← hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => hp i
  have he : (∑ i ∈ A, p i) - ∑ i ∈ A, q i =
      (1 - r) * (∑ i ∈ A, p i) - ∑ i ∈ A, d i := by
    rw [show (∑ i ∈ A, d i) = (∑ i ∈ A, q i) - r * ∑ i ∈ A, p i by
      simp only [d, Finset.sum_sub_distrib, Finset.mul_sum]]
    ring
  have hprod := mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr hr)
  rw [mul_one] at hprod
  rw [he, abs_le]
  exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr hr) hp0, hdu],
    by linarith only [hprod, hdp]⟩

theorem labelEventGap_le (N : ℕ) (T u : ℝ) (A : Finset (Finset (Copies T))) :
    |labelEventGap N T u A| ≤ labelNormalizer N T * emptyGap N T u := by
  let P := labelNormalizer N T
  let Q := markedNormalizer N T u
  have hP : 0 < P := zero_lt_one.trans_le (one_le_labelNormalizer N T)
  have hPQ : P ≤ Q := labelNormalizer_le_marked N T u
  have hQ := hP.trans_le hPQ
  let p := labelProbability N T
  let q := fun s : Finset (Copies T) => markedWeight N T u s / Q
  have hq0 (s : Finset (Copies T)) : 0 ≤ q s :=
    div_nonneg ((labelWeight_spec N T s).1.trans (markedWeight_ge N T u s)) hQ.le
  have hq : ∑ s, q s = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hQ.ne'
  have hd (s : Finset (Copies T)) : (P / Q) * p s ≤ q s := by
    change (P / Q) * (labelWeight N T s / P) ≤ markedWeight N T u s / Q
    rw [show (P / Q) * (labelWeight N T s / P) = labelWeight N T s / Q by
      field_simp]
    exact div_le_div_of_nonneg_right (markedWeight_ge N T u s) hQ.le
  have he : labelEventGap N T u A = (∑ s ∈ A, p s) - ∑ s ∈ A, q s := by
    have hp' (s : Finset (Copies T)) : (ENNReal.ofReal (p s)).toReal = p s :=
      ENNReal.toReal_ofReal (labelProbability_nonneg N T s)
    have hq' (s : Finset (Copies T)) : (ENNReal.ofReal (q s)).toReal = q s :=
      ENNReal.toReal_ofReal (hq0 s)
    change (∑ s ∈ A, (ENNReal.ofReal (p s)).toReal) -
      (∑ s ∈ A, (ENNReal.ofReal (q s)).toReal) = _
    simp only [hp', hq']
  rw [he, emptyGap_eq]
  have hb := finite_event_bound p q (labelProbability_nonneg N T)
    (sum_labelProbability N T) hq ((div_le_one hQ).mpr hPQ) hd A
  convert hb using 1
  change P * ((Q-P)/(P*Q)) = 1-P/Q
  field_simp

theorem labelEventGap_le_TV (N : ℕ) (T u : ℝ) (A : Finset (Finset (Copies T))) :
    |labelEventGap N T u A| ≤ markedLabelTV N T u := by
  classical
  exact Finset.le_sup' (fun E => |labelEventGap N T u E|) (Finset.mem_univ A)

theorem markedLabelTV_bounds (N : ℕ) (T u : ℝ) :
    emptyGap N T u ≤ markedLabelTV N T u ∧
      markedLabelTV N T u ≤ labelNormalizer N T * emptyGap N T u := by
  classical
  constructor
  · have h := labelEventGap_le_TV N T u {∅}
    simp only [labelEventGap, Finset.sum_singleton] at h
    change |emptyGap N T u| ≤ _ at h
    simpa only [abs_of_nonneg (emptyGap_nonneg N T u)] using h
  · exact Finset.sup'_le _ _ fun A _ => labelEventGap_le N T u A

theorem markedLabelTV_le (N : ℕ) (T u : ℝ) :
    markedLabelTV N T u ≤ partitionBound u * emptyGap N T u := by
  obtain ⟨hz, _, _⟩ := marked_determinant_bounds N T u
  have hb := marked_determinant N T u
  simp only [occurrenceDet, one_smul] at hb
  simp only [hb, Complex.ofReal_re] at hz
  have h := (labelNormalizer_le_marked N T u).trans
    (hz.trans (Real.exp_le_exp.mpr (marked_trace_le N T u)))
  exact (markedLabelTV_bounds N T u).2.trans
    (mul_le_mul_of_nonneg_right h (emptyGap_nonneg N T u))

theorem markedLabelTV_isBigO (rank : ℝ → ℕ) (u : ℝ) :
    Asymptotics.IsBigO atTop (fun T : ℝ => markedLabelTV (rank T) T u)
      (fun T => horizontalLogRate T / Real.log T) := by
  refine Asymptotics.IsBigO.trans ?_ (emptyGap_isBigO rank u)
  apply Asymptotics.IsBigO.of_bound (partitionBound u)
  apply Eventually.of_forall
  intro T
  rw [Real.norm_of_nonneg ((emptyGap_nonneg _ _ _).trans (markedLabelTV_bounds _ _ _).1),
    Real.norm_of_nonneg (emptyGap_nonneg _ _ _)]
  exact markedLabelTV_le _ _ _

theorem markedLabelTV_tendsto_zero (rank : ℝ → ℕ) (u : ℝ) :
    Tendsto (fun T => markedLabelTV (rank T) T u) atTop (𝓝 0) := by
  apply (markedLabelTV_isBigO rank u).trans_tendsto
  simpa only [div_eq_mul_inv, Function.comp_def, zero_mul] using
    horizontalLogRate_tendsto_zero.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

/-- The event may vary with the cutoff and use the individual labels. -/
theorem labelEventGap_tendsto_zero (rank : ℝ → ℕ) (u : ℝ)
    (A : (T : ℝ) → Finset (Finset (Copies T))) :
    Tendsto (fun T => labelEventGap (rank T) T u (A T)) atTop (𝓝 0) := by
  have ht := markedLabelTV_tendsto_zero rank u
  have hn : Tendsto (fun T => -markedLabelTV (rank T) T u) atTop (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn ht
  · exact Eventually.of_forall fun T => (abs_le.mp (labelEventGap_le_TV (rank T) T u (A T))).1
  · exact Eventually.of_forall fun T => (abs_le.mp (labelEventGap_le_TV (rank T) T u (A T))).2

theorem cofinal_scaled_labelTV_iff_RH {u : ℝ} (hu : u ≠ 0)
    {rank : ℝ → ℕ} (hr : ∀ᶠ T in atTop, 0 < rank T) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T ≥ H,
      occurrenceScale T * markedLabelTV (rank T) T u < ε) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_scaled_empty_iff_RH hu hr).mp
    intro ε hε H
    obtain ⟨T, hT, hE⟩ := h ε hε H
    exact ⟨T, hT, (mul_le_mul_of_nonneg_left (markedLabelTV_bounds _ _ _).1
      (show 0 ≤ occurrenceScale T by unfold occurrenceScale; positivity)).trans_lt hE⟩
  · intro h ε hε H
    refine ⟨H, le_rfl, ?_⟩
    have hscale : 0 ≤ occurrenceScale H := by unfold occurrenceScale; positivity
    have hb := mul_le_mul_of_nonneg_left (markedLabelTV_le (rank H) H u) hscale
    rw [mul_left_comm (occurrenceScale H) (partitionBound u), ← scaledEmptyGap,
      scaledEmptyGap_eq_zero_of_RH h, mul_zero] at hb
    exact hb.trans_lt hε

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
