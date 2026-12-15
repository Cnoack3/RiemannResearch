import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.SignedCoverageTail
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.AriasRodgersDyadicFirstGap
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.PrimeTwoDyadicSine
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Height void probabilities and full dyadic gaps

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §5, (14). The interval for the ordinary height has length
T. Neither the successor nor the tested count is truncated at twice T.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.DyadicVoid
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersHeight AriasRodgersSpacing
open DyadicFirstGapContour MontgomeryPositiveGap SignedCoverageTail
open SignedCoverageRanks SignedOccurrenceSlidingDetector

def flat (h : ℝ) := {t : ℝ | Ncount 0 (t+h) = Ncount 0 t}

def voidAt (T s : ℝ) :=
  volume.real (flat (s / unfoldingScale T) ∩ Ico T (2 * T)) / T

def edge (T : ℝ) := ordinate (Ncount 0 T)

def call (T s : ℝ) :=
  (∑ j ∈ dyadicGapStarts T, max (gap T j - s) 0) / (Ncount T (2 * T) : ℝ)

private theorem count_mono (x y : ℝ) (h : x ≤ y) : Ncount 0 x ≤ Ncount 0 y :=
  Ncount_mono le_rfl h

private theorem ord_mono : Monotone ordinate := fun i j hij =>
  (ordinate_le_iff_count i _).mpr (hij.trans_lt ((ordinate_le_iff_count j _).mp le_rfl))

theorem flat_cells (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    flat h ∩ Ico (edge T) (edge (2 * T)) =
      ⋃ j ∈ dyadicGapStarts T, Ico (ordinate j) (ordinate (j+1) - h) := by
  ext t
  simp only [flat, edge, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_iUnion,
    dyadicGapStarts, Finset.mem_Ico, exists_prop, lt_sub_iff_add_lt]
  simp_rw [show ∀ x : ℝ, ∀ j, x < ordinate j ↔ Ncount 0 x ≤ j by
    intro x j; rw [← not_le, ordinate_le_iff_count, not_lt], ordinate_le_iff_count]
  have hc := count_mono t (t+h) (by linarith)
  constructor
  · rintro ⟨he,hl,hu⟩
    exact ⟨Ncount 0 t - 1,by omega⟩
  · rintro ⟨j,hj,hj'⟩
    omega

theorem flat_length {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    volume.real (flat (s / unfoldingScale T) ∩ Ico (edge T) (edge (2 * T))) =
      (∑ j ∈ dyadicGapStarts T, max (gap T j - s) 0) / unfoldingScale T := by
  have hl := DyadicAnchoredSinePairs.scale_pos ht
  let h := s / unfoldingScale T
  have hh : 0 ≤ h := div_nonneg hs hl.le
  let f := fun j => Ico (ordinate j) (ordinate (j+1)-h)
  have hd (i j : ℕ) (hij : i < j) : Disjoint (f i) (f j) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    linarith [hx.2,hx'.1,ord_mono (show i+1 ≤ j from hij)]
  have hdis : (dyadicGapStarts T : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with e|e
    · exact hd i j e
    · exact (hd j i e).symm
  rw [flat_cells _ hh, measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ico)
    (fun _ _ => by simp [f,Real.volume_Ico]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold f h gap
  rw [Real.volume_real_Ico, eq_div_iff hl.ne', max_mul_of_nonneg _ _ hl.le, zero_mul]
  congr 1
  field_simp
  ring

/-- Exact ratio on the interval with endpoints at the first ordinates
strictly above T and 2T. Zero-length gaps remain in both means. -/
theorem shifted_void_eq {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) (hn : 0 < Ncount T (2 * T)) :
    volume.real (flat (s / unfoldingScale T) ∩ Ico (edge T) (edge (2 * T))) /
      (edge (2 * T)-edge T) = call T s / meanGap T := by
  have hl := DyadicAnchoredSinePairs.scale_pos ht
  have hd : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [flat_length ht hs,call,meanGap,sum_gap_eq_span (zero_lt_one.trans ht).le,
    div_div_div_cancel_right₀ hd, div_div]
  rfl

theorem edge_bounds {T : ℝ} (hn : 0 < Ncount 0 T) : T < edge T ∧ edge T ≤ T + 8 := by
  unfold edge
  constructor
  · exact lt_of_not_ge (by rw [ordinate_le_iff_count]; exact lt_irrefl _)
  obtain ⟨j,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₁ : ordinate j ≤ T := (ordinate_le_iff_count j T).2 (by omega)
  have h₂ := (PrimeTwoDyadicSine.physical_bounds j).2
  simp only [PrimeTwoDyadicSine.physical, contourOrdinate_eq zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty] at h₂
  rw [he]
  change ordinate (j+1) ≤ T + 8
  linarith

private theorem shift_bound {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d)
    (h₁ : c ≤ a + 8) (h₂ : d ≤ b + 8) (E : Set ℝ) :
    |volume.real (E ∩ Ico a b) - volume.real (E ∩ Ico c d)| ≤ 8 := by
  have hu (x y : ℝ) : volume (E ∩ Ico x y) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ico]))
  have hlow : E ∩ Ico a b ⊆ (E ∩ Ico c d) ∪ Ico a c := by
    rintro t ⟨he,ht,ht'⟩
    rcases lt_or_ge t c with h|h
    · exact Or.inr ⟨ht,h⟩
    · exact Or.inl ⟨he,h,ht'.trans_le hb⟩
  have hhigh : E ∩ Ico c d ⊆ (E ∩ Ico a b) ∪ Ico b d := by
    rintro t ⟨he,ht,ht'⟩
    rcases lt_or_ge t b with h|h
    · exact Or.inl ⟨he,ha.trans ht,h⟩
    · exact Or.inr ⟨h,ht'⟩
  have h₃ := (measureReal_mono (μ := volume) hlow
    (measure_union_ne_top (hu _ _) (by simp [Real.volume_Ico]))).trans (measureReal_union_le _ _)
  have h₄ := (measureReal_mono (μ := volume) hhigh
    (measure_union_ne_top (hu _ _) (by simp [Real.volume_Ico]))).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Ico_of_le ha] at h₃
  rw [Real.volume_real_Ico_of_le hb] at h₄
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def intensity (T : ℝ) := (Ncount T (2 * T) : ℝ) / (T * unfoldingScale T)

theorem intensity_limit : Tendsto intensity atTop (𝓝 1) := by
  apply DyadicAnchoredSinePairs.anchor_intensity_one.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [DyadicAnchoredSinePairs.block_mass ht]; rfl

theorem void_error {T s : ℝ} (ht : 1 < T) (hn : 0 < Ncount 0 T)
    (hd : 0 < Ncount T (2 * T)) (hs : 0 ≤ s) :
    |voidAt T s - call T s * intensity T| ≤ 8/T := by
  have ht' := zero_lt_one.trans ht
  obtain ⟨ha,hb⟩ := edge_bounds hn
  obtain ⟨hc,he⟩ := edge_bounds (T := 2 * T) (hn.trans_le (count_mono _ _ (by linarith)))
  have h := shift_bound ha.le hc.le hb he (flat (s/unfoldingScale T))
  rw [flat_length ht hs] at h
  have heq : call T s * intensity T =
      ((∑ j ∈ dyadicGapStarts T, max (gap T j - s) 0) / unfoldingScale T) / T := by
    have hD : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold call intensity
    field_simp [hD, (DyadicAnchoredSinePairs.scale_pos ht).ne']
  rw [heq,voidAt,← sub_div,abs_div,abs_of_pos ht']
  exact div_le_div_of_nonneg_right h ht'.le

theorem eventually_pos : ∀ᶠ T : ℝ in atTop, 0 < Ncount T (2 * T) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), DyadicAnchoredSinePairs.block_mass_pos] with T ht hm
  rw [DyadicAnchoredSinePairs.block_mass ht.le] at hm
  exact_mod_cast hm

def loss (T s : ℝ) := coverageLoss 1 T (2 * T) (s / unfoldingScale T) / (Ncount T (2 * T) : ℝ)

def last (T s : ℝ) :=
  shortfall s (gap T (Ncount 0 (2 * T) - 1)) / (Ncount T (2 * T) : ℝ)

/-- The signed coverage statistic omits precisely the last crossing term. -/
theorem call_eq {T s : ℝ} (ht : 1 < T) (hd : 0 < Ncount T (2 * T)) (hs : 0 < s) :
    call T s = meanGap T - s + s * (loss T s + last T s) := by
  have ht' := zero_lt_one.trans ht
  have hD : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcard : (dyadicGapStarts T).card = Ncount T (2 * T) := by
    have he := Ncount_add (a := 0) (b := T) ht'.le (show T ≤ 2 * T by linarith)
    simp [dyadicGapStarts,he]
  have he (j : ℕ) : max (gap T j - s) 0 = gap T j - s + s*shortfall s (gap T j) := by
    rw [shortfall, ← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
    rcases le_total (gap T j) s with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  unfold call meanGap loss last
  rw [coverageLoss_eq_internalRoots zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht hs,
    ← add_div, ← global_eq_internal_add_last ht hd]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, hcard]
  field_simp

theorem last_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T => last T s) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => 1 / (Ncount T (2 * T) : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using dyadic_count_inv_tendsto_zero
  apply squeeze_zero' _ _ h
  · exact (eventually_gt_atTop (1:ℝ)).mono fun _ ht => (last_correction_bounds ht hs _).1
  · exact (eventually_gt_atTop (1:ℝ)).mono fun _ ht => (last_correction_bounds ht hs _).2

theorem boundary_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => voidAt T s - call T s * intensity T) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_id.const_div_atTop 8)
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_count_pos, eventually_pos]
    with T ht hn hd
  exact (Real.norm_eq_abs _).le.trans (void_error ht hn hd hs)

end RiemannResearch.Analysis.DyadicVoid
