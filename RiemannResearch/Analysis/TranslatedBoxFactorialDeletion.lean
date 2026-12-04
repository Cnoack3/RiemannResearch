/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualCriticalBoxLaplace
import RiemannResearch.Analysis.WeightedFactorialDeletion
import RiemannResearch.Analysis.TranslatedZeroWindow

/-!
# Factorial loss for translated disjoint boxes

A deleted label can meet at most one box at any center. Integration over the
full center interval clips the start interval of each deleted label at both
endpoints. The sublist estimate also applies to center-dependent marks.
Source: user-provided moving-band argument.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open WeightedFactorialTest TranslatedZeroWindow

/-- A nonnegative step test on disjoint closed intervals in a common hull. -/
structure DisjointBoxTest (m : ℕ) where
  left : Fin m → ℝ
  right : Fin m → ℝ
  level : Fin m → ℝ
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  left_ge_lower : ∀ i, lower ≤ left i
  right_le_upper : ∀ i, right i ≤ upper
  nonnegative : ∀ i, 0 ≤ level i
  disjoint : Pairwise (fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j)))

variable {ι : Type*} {m : ℕ}

/-- Center-averaged order-`k` coefficient on the specified finite population. -/
def boxCoefficientMean (p : ι → ℝ) (F : Finset ι) (V : ℝ) (B : DisjointBoxTest m) (k : ℕ) : ℝ :=
  ∫ z, coefficient (boxMarks B.level (fun i =>
    (windowLabels p F (B.left i) (B.right i) z).card)) k ∂boxCenterMeasure V

private theorem boxMarks_sublist {n n' : Fin m → ℕ} (t : Fin m → ℝ)
    (hn : ∀ i, n' i ≤ n i) : (boxMarks t n').Sublist (boxMarks t n) := by
  apply List.Sublist.map
  unfold boxLevels
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact ((List.replicate_sublist_replicate _).mpr (hn 0)).append
      (ih (fun i => t i.succ) (fun i => hn i.succ))

private theorem boxMarks_length (t : Fin m → ℝ) (n : Fin m → ℕ) :
    (boxMarks t n).length = ∑ i, n i := by
  simp [boxMarks, boxLevels, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem windowLabels_sdiff [DecidableEq ι] (p : ι → ℝ) (F K : Finset ι) (a b z : ℝ) :
    windowLabels p (F \ K) a b z = windowLabels p F a b z \ windowLabels p K a b z := by
  ext i
  simp only [windowLabels, Finset.mem_filter, Finset.mem_sdiff]
  tauto

theorem windowLabels_mono (p : ι → ℝ) {F K : Finset ι} (hK : K ⊆ F) (a b z : ℝ) :
    windowLabels p K a b z ⊆ windowLabels p F a b z := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨hK (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

private theorem sum_box_card_le (p : ι → ℝ) (F : Finset ι) (B : DisjointBoxTest m) (z : ℝ) :
    ∑ i, (windowLabels p F (B.left i) (B.right i) z).card ≤
      (windowLabels p F B.lower B.upper z).card := by
  classical
  let W (i : Fin m) := windowLabels p F (B.left i) (B.right i) z
  have hd : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint W := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hi := ((mem_windowLabels_iff ..).mp hxi).2
    have hj := ((mem_windowLabels_iff ..).mp hxj).2
    have hi' : p x - z ∈ Icc (B.left i) (B.right i) :=
      ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hj' : p x - z ∈ Icc (B.left j) (B.right j) :=
      ⟨by linarith [hj.1], by linarith [hj.2]⟩
    exact Set.disjoint_left.mp (B.disjoint hij) hi' hj'
  change (∑ i, (W i).card) ≤ _
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hx, hlo, hhi⟩ := (mem_windowLabels_iff ..).mp hi
  exact (mem_windowLabels_iff ..).mpr ⟨hx, by linarith [B.left_ge_lower i],
    by linarith [B.right_le_upper i]⟩

/-- The marks may depend on the center and on the occurrence. Only the
integrability of the displayed finite-order observables is required. -/
theorem mean_coefficient_sublist_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (full retained : Ω → List ℝ) (deleted : Ω → ℝ) {H : ℝ} (k : ℕ)
    (hsub : ∀ z, (retained z).Sublist (full z))
    (hmark : ∀ z w, w ∈ full z → w ∈ Icc (0 : ℝ) 1)
    (hlen : ∀ z, ((full z).length : ℝ) ≤ H)
    (hdel : ∀ z, ((full z).length : ℝ) - (retained z).length ≤ deleted z)
    (hf : Integrable (fun z => coefficient (full z) (k + 1)) μ)
    (hr : Integrable (fun z => coefficient (retained z) (k + 1)) μ) (hd : Integrable deleted μ) :
    0 ≤ (∫ z, coefficient (full z) (k + 1) ∂μ) - (∫ z, coefficient (retained z) (k + 1) ∂μ) ∧
    (∫ z, coefficient (full z) (k + 1) ∂μ) - (∫ z, coefficient (retained z) (k + 1) ∂μ) ≤
      (∫ z, deleted z ∂μ) * (H^k / k.factorial) := by
  rw [← integral_sub hf hr, ← integral_mul_const]
  have loss z := coefficient_sublist_deletion (hsub z) (hmark z) k
  refine ⟨integral_nonneg (fun z => (loss z).1), integral_mono (hf.sub hr) (hd.mul_const _) ?_⟩
  intro z
  have hz : ((retained z).length : ℝ) ≤ (full z).length := by exact_mod_cast (hsub z).length_le
  apply (loss z).2.trans
  exact mul_le_mul (hdel z) (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hlen z) k) (Nat.cast_nonneg _))
    (by positivity) ((sub_nonneg.mpr hz).trans (hdel z))

/-- Finite localization with the physical center normalization. The first
factor counts the lost labels and the second bounds the other selected marks. -/
theorem boxCoefficientMean_deletion_bound [DecidableEq ι] (p : ι → ℝ) {F K : Finset ι} (hK : K ⊆ F)
    {V H : ℝ} (hV : 0 < V) (hH : 0 ≤ H) (B : DisjointBoxTest m) (k : ℕ)
    (hrow : ∀ z, windowCount p F B.lower B.upper z ≤ H) :
    0 ≤ boxCoefficientMean p F V B (k + 1) - boxCoefficientMean p K V B (k + 1) ∧
    boxCoefficientMean p F V B (k + 1) - boxCoefficientMean p K V B (k + 1) ≤
      ((F \ K).card * (B.upper-B.lower) / V) * (H^k / k.factorial) := by
  let n (s : Finset ι) (z : ℝ) (i : Fin m) := (windowLabels p s (B.left i) (B.right i) z).card
  let marks (s : Finset ι) (z : ℝ) := boxMarks B.level (n s z)
  have length_bound s z : (marks s z).length ≤ (windowLabels p s B.lower B.upper z).card := by
    rw [show (marks s z).length = ∑ i, n s z i from boxMarks_length ..]
    exact sum_box_card_le p s B z
  have len_add z : (marks (F \ K) z).length + (marks K z).length = (marks F z).length := by
    change (boxMarks _ _).length + (boxMarks _ _).length = (boxMarks _ _).length
    simp only [boxMarks_length, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [n]
    rw [windowLabels_sdiff]
    exact Finset.card_sdiff_add_card_eq_card (windowLabels_mono p hK ..)
  have hi s : Integrable (fun z => coefficient (marks s z) (k + 1)) (boxCenterMeasure V) :=
    integrable_windowBoxFunction p V s B.left B.right
      (fun v => coefficient (boxMarks B.level v) (k + 1))
  have hd : Integrable (windowCount p (F \ K) B.lower B.upper) (boxCenterMeasure V) :=
    (windowCount_integrableOn ..).smul_measure ENNReal.ofReal_ne_top
  have h := mean_coefficient_sublist_bound (boxCenterMeasure V) (marks F) (marks K)
    (windowCount p (F \ K) B.lower B.upper) (H := H) k
    (fun z => boxMarks_sublist _ (fun i => Finset.card_le_card (windowLabels_mono p hK ..)))
    (fun z w hw => boxMarks_mem_unitInterval B.nonnegative _ hw)
    (fun z => (show ((marks F z).length : ℝ) ≤ windowCount p F B.lower B.upper z by
      rw [windowCount_eq_card]; exact_mod_cast length_bound F z).trans (hrow z))
    (fun z => by
      rw [← len_add z, Nat.cast_add, add_sub_cancel_right, windowCount_eq_card]
      exact_mod_cast length_bound (F \ K) z) (hi F) (hi K) hd
  rw [integral_boxCenterMeasure hV (windowCount p (F \ K) B.lower B.upper)] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (translatedWindow_integral_count_le p _ B.lower_le_upper hV)
    (div_nonneg (pow_nonneg hH k) (Nat.cast_nonneg _)))⟩

end RiemannResearch.Analysis.ActualDistinctWindowDensity
