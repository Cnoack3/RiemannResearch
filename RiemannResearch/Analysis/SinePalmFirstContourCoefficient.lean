import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.SinePalmGapBlockSieve
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.MontgomeryReconstructedGapTests
import RiemannResearch.Analysis.MontgomerySampledCountError
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ZeroCount.Y

/-!
# First factorial coefficient of the signed-contour gap comparison

One marked successor and zero sieve corrections count all later labels up
through the prescribed width. Distinct labels at the same ordinate contribute
half their ordered collision excess. The right-continuous signed contour
recovers the first coefficient and the squared character sum of actual zero
occurrences. Agreement with the reduced sine Palm coefficient at every fixed
positive width is equivalent to positive-gap PCC and vanishing normalized
tie mass. The fixed-width signed residual limit remains an arithmetic input.
-/

noncomputable section

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

open Zeta23 Finset ActualZeroOrdinate OrdinateCollisionCertificate
  MontgomeryPositiveGap PrimeCountingWindow
open scoped BigOperators

private theorem first_candidates_card (T h : ℝ) :
    (candidates T (fun _ : Fin 1 => h)).card =
      ∑ i ∈ range (Ncount 0 T), ∑ j ∈ range (Ncount 0 T),
        if i < j ∧ cutoffOrdinate T j ≤ cutoffOrdinate T i + h then (1 : ℕ) else 0 := by
  classical
  let n := Ncount 0 T
  let U := (range n ×ˢ range n).filter (fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ cutoffOrdinate T p.2 ≤ cutoffOrdinate T p.1 + h)
  have hI : Finset.Iic (0 : Fin 1) = univ := by
    ext k
    rw [Subsingleton.elim k 0]
    simp
  have hm (c : Plan T 1) :
      c ∈ candidates T (fun _ : Fin 1 => h) ↔
      c.1.val + 1 + (c.2 0).val < n ∧
      cutoffOrdinate T (c.1.val + 1 + (c.2 0).val) ≤ cutoffOrdinate T c.1.val + h := by
    have hs : skipped c = (c.2 0).val := by simp [skipped]
    have hmk : markedLabel c 0 = c.1.val + 1 + (c.2 0).val := by
      simp [markedLabel, hI]
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, hs, n]
    constructor
    · rintro ⟨hk, hw⟩
      exact ⟨hk, by simpa only [hmk, sub_le_iff_le_add, add_comm h] using hw 0⟩
    · rintro ⟨hk, hw⟩
      refine ⟨hk, fun k => ?_⟩
      rw [Subsingleton.elim k 0, hmk]
      linarith
  have hcard : (candidates T (fun _ : Fin 1 => h)).card = U.card := by
    apply Finset.card_bij (fun (c : Plan T 1) _ => (c.1.val, c.1.val + 1 + (c.2 0).val))
    · intro c hc
      obtain ⟨hk, hb⟩ := (hm c).mp hc
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr c.1.isLt, mem_range.mpr hk⟩,
        by dsimp; omega, hb⟩
    · intro c hc d hd he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp at h1 h2
      apply Prod.ext (Fin.ext h1)
      funext k
      rw [Subsingleton.elim k 0]
      apply Fin.ext
      omega
    · rintro ⟨i,j⟩ hp
      obtain ⟨hp, hij, hb⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      dsimp at hi' hj' hij hb
      let c : Plan T 1 := (⟨i, hi'⟩, fun _ => ⟨j - (i+1), by dsimp [n] at hj'; omega⟩)
      have he : i + 1 + (j - (i+1)) = j := by omega
      refine ⟨c, (hm c).mpr ?_, ?_⟩
      · simpa only [c, he] using And.intro hj' hb
      · exact Prod.ext rfl he
  rw [hcard]
  dsimp only [U]
  rw [Finset.card_filter, Finset.sum_product]

private theorem later_label_row (T b : ℝ) (i : ℕ) :
    (∑ j ∈ range (Ncount 0 T), if i < j ∧ cutoffOrdinate T j ≤ b then (1:ℕ) else 0) =
      Ncount 0 (min T b) - (i+1) := by
  classical
  have hK : Ncount 0 (min T b) ≤ Ncount 0 T := by
    rw [← cutoffPrefixCount_eq T b]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have hf : (range (Ncount 0 T)).filter (fun j => i < j ∧ cutoffOrdinate T j ≤ b) =
      Finset.Ico (i+1) (Ncount 0 (min T b)) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hj, hij, hb⟩
      exact ⟨by omega, (cutoffOrdinate_le_iff_lt_Ncount hj).mp hb⟩
    · rintro ⟨hij, hk⟩
      have hj := hk.trans_le hK
      exact ⟨hj, by omega, (cutoffOrdinate_le_iff_lt_Ncount hj).mpr hk⟩
  rw [← Finset.card_filter, hf, Nat.card_Ico]

/-- The one-mark zeroth sieve coefficient counts every later occurrence through
the inclusive threshold. This retains the copies tied with the anchor. -/
theorem firstCoeff_eq_prefixCounts (T h : ℝ) :
    actualCoeff T (fun _ : Fin 1 => h) 0 =
      (∑ i ∈ range (Ncount 0 T),
        ((Ncount 0 (min T (cutoffOrdinate T i+h)) - (i+1) : ℕ) : ℝ)) /
          (Ncount 0 T : ℝ) := by
  classical
  have hc := first_candidates_card T h
  simp_rw [later_label_row] at hc
  simp [actualCoeff, hc]

private theorem twice_chronological_ties (T : ℝ) :
    2 * (∑ i ∈ range (Ncount 0 T), ∑ j ∈ range (Ncount 0 T),
      if i < j ∧ cutoffOrdinate T i = cutoffOrdinate T j then (1 : ℕ) else 0) =
      occurrenceExcess (copyOrdinate T) := by
  classical
  let n := Ncount 0 T
  let x := cutoffOrdinate T
  let w (i j : ℕ) : ℕ := if i < j ∧ x i = x j then 1 else 0
  let e (a b : ℝ) : ℕ := if a = b then 1 else 0
  have hs : ∑ i ∈ range n, ∑ j ∈ range n, e (x i) (x j) = occurrenceCollision (copyOrdinate T) := by
    calc
      _ = ∑ i ∈ range n, ∑ c : Copies T, e (x i) (copyOrdinate T c) :=
        Finset.sum_congr rfl (fun i _ => cutoffOrdinate_sum T (e (x i)))
      _ = _ := cutoffOrdinate_sum T (fun y => ∑ c : Copies T, e y (copyOrdinate T c))
  have hp (i j : ℕ) : e (x i) (x j) = (if i = j then 1 else 0) + w i j + w j i := by
    rcases lt_trichotomy i j with h | h | h
    · by_cases z : x i = x j <;> simp [e,w,z,h,ne_of_lt h,not_lt_of_ge h.le]
    · subst j; simp [e,w]
    · by_cases z : x i = x j
      · simp [e,w,z,h,ne_of_gt h,not_lt_of_ge h.le]
      · simp [e,w,z,Ne.symm z,h,ne_of_gt h,not_lt_of_ge h.le]
  have hd : (∑ i ∈ range n, ∑ j ∈ range n, if i = j then (1:ℕ) else 0) = n := by
    calc
      _ = ∑ i ∈ range n, 1 := Finset.sum_congr rfl (fun i hi => by simp [hi])
      _ = n := by simp
  have hw : (∑ i ∈ range n, ∑ j ∈ range n, w j i) = ∑ i ∈ range n, ∑ j ∈ range n, w i j :=
    Finset.sum_comm
  simp_rw [hp, Finset.sum_add_distrib] at hs
  rw [hd, hw, occurrenceCollision_eq_card_add_excess, card_copies] at hs
  change 2 * (∑ i ∈ range n, ∑ j ∈ range n, w i j) = _
  dsimp only [n] at hs ⊢
  omega

theorem firstCoeff_tied_prefix (T : ℝ) :
    2 * (∑ i ∈ range (Ncount 0 T), (Ncount 0 (cutoffOrdinate T i) - (i+1))) =
      occurrenceExcess (copyOrdinate T) := by
  classical
  rw [← twice_chronological_ties T]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hh := later_label_row T (cutoffOrdinate T i) i
  rw [min_eq_right (cutoffOrdinate_le T i)] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i < j
  · have hx := cutoffOrdinate_monotone T hij.le
    by_cases z : cutoffOrdinate T i = cutoffOrdinate T j
    · simp [hij, z]
    · have hz : ¬cutoffOrdinate T j ≤ cutoffOrdinate T i := fun h => z (le_antisymm hx h)
      simp [hij, hz, z]
  · simp [hij]

theorem firstCoeff_eq_ties_add_positiveGapMass {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    actualCoeff T (fun _ : Fin 1 => q / unfoldingScale T) 0 =
      (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * (Ncount 0 T : ℝ)) +
        (unfoldedCutoff T / (Ncount 0 T : ℝ)) * positiveGapMass T q := by
  classical
  let h := q / unfoldingScale T
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hh : 0 < h := div_pos hq hL
  let x := cutoffOrdinate T
  let n := Ncount 0 T
  let ties := ∑ i ∈ range n, (Ncount 0 (x i) - (i+1))
  have hs (i : ℕ) (hi : i ∈ range n) :
      Ncount 0 (min T (x i+h)) - (i+1) =
      (Ncount 0 (x i) - (i+1)) + Ncount (x i) (min T (x i+h)) := by
    have hj := mem_range.mp hi
    have hx := cutoffOrdinate_bounds (T:=T) hj
    have hl : i < Ncount 0 (x i) := by
      have hl := (cutoffOrdinate_le_iff_lt_Ncount (b:=x i) hj).mp le_rfl
      rwa [min_eq_right hx.2] at hl
    have hu : x i ≤ min T (x i+h) := le_min hx.2 (by linarith)
    have ha : Ncount 0 (min T (x i+h)) = Ncount 0 (x i) + Ncount (x i) (min T (x i+h)) :=
      Ncount_add hx.1.le hu
    omega
  have hsum :
      (∑ i ∈ range n, ((Ncount 0 (min T (x i+h)) - (i+1) : ℕ) : ℝ)) =
      (ties : ℝ) + ∑ c : Copies T, (Ncount (copyOrdinate T c) (min T (copyOrdinate T c+h)) : ℝ) := by
    calc
      _ = ∑ i ∈ range n, (((Ncount 0 (x i) - (i+1) : ℕ) : ℝ) + (Ncount (x i) (min T (x i+h)) : ℝ)) :=
        sum_congr rfl fun i hi => by rw [hs i hi, Nat.cast_add]
      _ = _ := by
        rw [sum_add_distrib, cutoffOrdinate_sum T (fun y => (Ncount y (min T (y+h)) : ℝ))]
        simp [ties]
  have hties : (2:ℝ) * (ties:ℝ) = (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast firstCoeff_tied_prefix T
  have hp := positiveGapMass_eq_ordinate_window_counts hT hh
  have hd : 0 < unfoldedCutoff T := div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  rw [show h * unfoldingScale T = q from div_mul_cancel₀ _ hL.ne'] at hp
  rw [firstCoeff_eq_prefixCounts, hsum, ← hties, hp]
  by_cases hn : (Ncount 0 T : ℝ) = 0
  · simp [hn]
  · field_simp [hn,hd.ne'] <;> ring

end RiemannResearch.Analysis.SinePalmGapBlockSieve
open MeasureTheory Filter Set Zeta23
open scoped BigOperators Topology
open RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

/-- With one marked point and no skipped points, the reduced Palm determinant
integrates to the unit-density sine pair mass. -/
theorem firstPalmCoefficient {q : ℝ} (hq : 0 ≤ q) :
    palmCoeff (d := 0) q (fun _ => q) 0 = sineGapMass q := by
  classical
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hbox : Set.univ.pi (fun _ : Fin 1 => Ioc (0 : ℝ) q) = e ⁻¹' Ioc 0 q := by
    ext z
    constructor
    · intro hz
      exact hz default (Set.mem_univ _)
    · intro hz i _
      rw [Subsingleton.elim i (default : Fin 1)]
      exact hz
  have hchange := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding (fun u => reducedSineKernel u u) (Ioc (0 : ℝ) q)
  unfold palmCoeff
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← reducedSineKernel_diag_integral, intervalIntegral.integral_of_le hq, ← hchange, hbox]
  apply setIntegral_congr_fun (measurableSet_Ioc.preimage e.measurable)
  intro z hz
  let _ : Unique (Fin (1+0)) := inferInstanceAs (Unique (Fin 1))
  let _ : Unique (Fin (0+1+0)) := inferInstanceAs (Unique (Fin 1))
  have hm : StrictMono (fun i : Fin 1 => z (i.castAdd 0)) := by
    intro i j hij
    exact ((ne_of_lt hij) (Subsingleton.elim i j)).elim
  have hb : ∀ i : Fin 1, z (i.castAdd 0) ≤ q := by
    intro i
    rw [Subsingleton.elim (i.castAdd 0) (default : Fin 1)]
    exact hz.2
  have hv : ∀ i : Fin 0, z (i.natAdd 1) < z ((Fin.last 0).castAdd 0) := fun i => Fin.elim0 i
  dsimp only
  rw [if_pos ⟨hm, hb, hv⟩, Matrix.det_unique] <;> rfl

/-- The full, untruncated right edge at frequency zero is at most its physical
length times the absolute von Mangoldt mass on the vertical line Re s = 2. -/
theorem zeroFrequency_rightEdge_le {a b : ℝ} (hab : a ≤ b) :
    ‖rightLandauLine a b 0‖ ≤
      (1 / (2 * Real.pi)) * ((∑' k : ℕ, mangoldtSquareCoeff k) * (b - a)) := by
  have hk (ω : ℝ) : ‖finitePhaseKernel a b ω‖ ≤ b - a := by
    rw [← integral_phase_eq_finitePhaseKernel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => Complex.exp (((ω : ℂ) * Complex.I) * t)) (C := 1)
      (fun t _ => by simp [Complex.norm_exp])
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
  rw [rightLandauLine_eq_kernel_tsum, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs]
  simp only [mul_zero, zero_div, Real.exp_zero, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply tsum_of_norm_bounded (summable_mangoldtSquareCoeff.hasSum.mul_right (b - a))
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg k)]
  exact mul_le_mul_of_nonneg_left (hk _) (mangoldtSquareCoeff_nonneg k)

/-- Even when the centers are the sampled actual ordinates, their mean
absolute untruncated right-edge contribution tends to zero at fixed unfolded width. -/
theorem mean_zeroFrequency_rightEdge_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ =>
      (∑ i : Copies T, ‖rightLandauLine (copyOrdinate T i)
        (min T (copyOrdinate T i + q / unfoldingScale T)) 0‖) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  let c : ℝ := (1 / (2 * Real.pi)) * ∑' n : ℕ, mangoldtSquareCoeff n
  have hc : 0 ≤ c := mul_nonneg (by positivity) (tsum_nonneg mangoldtSquareCoeff_nonneg)
  have hh : Tendsto (fun T : ℝ => q / unfoldingScale T) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (q * (2 * Real.pi))
    simpa [unfoldingScale, div_div_eq_mul_div, div_eq_mul_inv, mul_assoc] using hi
  apply squeeze_zero' _ _ (by simpa using hh.const_mul c)
  · filter_upwards with T
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T ht hn
    have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
    have hwidth : 0 ≤ q / unfoldingScale T :=
      div_nonneg hq (div_nonneg (Real.log_pos ht).le (by positivity))
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ ∑ _ : Copies T, c * (q / unfoldingScale T) := by
        apply Finset.sum_le_sum
        intro i _
        let a := copyOrdinate T i
        have ha : a ≤ T := (mem_cutoff.mp i.1.property).2.2
        have hab : a ≤ min T (a + q / unfoldingScale T) := le_min ha (le_add_of_nonneg_right hwidth)
        have hb : min T (a + q / unfoldingScale T) - a ≤ q / unfoldingScale T := by
          linarith only [min_le_right T (a + q / unfoldingScale T)]
        calc
          _ ≤ (1 / (2 * Real.pi)) * ((∑' n : ℕ, mangoldtSquareCoeff n) *
              (min T (a + q / unfoldingScale T) - a)) := zeroFrequency_rightEdge_le hab
          _ = c * (min T (a + q / unfoldingScale T) - a) := by dsimp only [c]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hb hc
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_comm]

end RiemannResearch.Analysis.SinePalmGapBlockSieve

open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCollisionCertificate
open RiemannResearch.Analysis.OrdinateCollisionCertificate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.DyadicZeroWasserstein
open RiemannResearch.Analysis.PrimeCountingWindow
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

/-- The order-zero coefficient for one marked successor, with the physical
width obtained from its prescribed unfolded width. -/
def firstUnfoldedCoeff (T q : ℝ) : ℝ :=
  actualCoeff T (fun _ : Fin 1 => q / unfoldingScale T) 0

/-- One orientation of the coincident-label excess per occurrence. -/
def firstCoeffTieMass (T : ℝ) : ℝ :=
  (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * (Ncount 0 T : ℝ))

/-- Signed increments of the contour staircase after removing the smooth
count main term. The tied pairs at the left endpoint enter separately. -/
def firstCoeffContourResidual (A T q : ℝ) : ℝ :=
  firstCoeffTieMass T + (unfoldedCutoff T / (Ncount 0 T : ℝ)) *
    sampledHeightIncrement (fun t => primePrefix A t - countMain t) T q

private theorem firstCoeff_ratio_tendsto :
    Tendsto (fun T : ℝ => unfoldedCutoff T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  simpa only [unfoldedCutoff, inv_div, inv_one] using
    (tendsto_count_div_mainTerm.inv₀ (by norm_num : (1 : ℝ) ≠ 0))

private theorem firstCoeff_main_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => (unfoldedCutoff T / (Ncount 0 T : ℝ)) *
      sampledHeightIncrement countMain T q) atTop (𝓝 q) := by
  have hD : Tendsto unfoldedCutoff atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have hz : Tendsto (fun T : ℝ => q / unfoldedCutoff T) atTop (𝓝 0) :=
    hD.const_div_atTop q
  have hm := (sampled_main_increment_div_width_tendsto (R := fun _ => q)
    (Eventually.of_forall fun _ => hq) hz).mul_const q
  have hm' : Tendsto (fun T : ℝ => sampledHeightIncrement countMain T q)
      atTop (𝓝 q) := by simpa only [div_mul_cancel₀ _ hq.ne', one_mul] using hm
  simpa only [one_mul] using firstCoeff_ratio_tendsto.mul hm'

theorem firstCoeff_eq_main_add_contourResidual {A T q : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hT : 1 < T) (hq : 0 < q) :
    firstUnfoldedCoeff T q = (unfoldedCutoff T / (Ncount 0 T : ℝ)) *
      sampledHeightIncrement countMain T q + firstCoeffContourResidual A T q := by
  have herror : (fun t => primePrefix A t - countMain t) = countError := by
    funext t
    rw [primePrefix_eq_count hA hbase]
    rfl
  rw [firstUnfoldedCoeff, firstCoeff_eq_ties_add_positiveGapMass hT hq,
    firstCoeffContourResidual, herror, ← sampledRvMError,
    positiveGapMass_eq_sampled_main_add_RvMError hT hq, firstCoeffTieMass]
  ring

/-- Each fixed-width transfer is equivalent to the stated signed contour
increment limit. This theorem makes no assumption about multiplicities. -/
theorem firstCoeff_limit_iff_contourResidual {A q : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hq : 0 < q) :
    Tendsto (fun T : ℝ => firstUnfoldedCoeff T q) atTop (𝓝 (sineGapMass q)) ↔
    Tendsto (fun T : ℝ => firstCoeffContourResidual A T q) atTop
      (𝓝 (sineGapMass q - q)) := by
  have hm := firstCoeff_main_tendsto hq
  constructor
  · intro hc
    apply (hc.sub hm).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    rw [firstCoeff_eq_main_add_contourResidual hA hbase ht hq]
    ring
  · intro hr
    have hh := hm.add hr
    rw [show q + (sineGapMass q - q) = sineGapMass q by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact (firstCoeff_eq_main_add_contourResidual hA hbase ht hq).symm

def FirstCoeffTransfer : Prop :=
  ∀ q : ℝ, 0 < q →
    Tendsto (fun T : ℝ => firstUnfoldedCoeff T q) atTop (𝓝 (sineGapMass q))

/-- Vanishing of the tie term follows from transfer at arbitrarily small
fixed widths. No density estimate for tied heights is used here. -/
theorem firstCoeffTieMass_tendsto_of_transfer (h : FirstCoeffTransfer) :
    Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => lt_of_lt_of_le ha
      (show 0 ≤ firstCoeffTieMass T by unfold firstCoeffTieMass; positivity)
  · intro b hb
    let q := b / 2
    have hq : 0 < q := half_pos hb
    have hG : sineGapMass q < b := by
      have hs := (sineGapMass_increment_bounds (a := 0) (b := q) hq.le).2
      have h0 : sineGapMass 0 = 0 := by simp [sineGapMass]
      rw [h0] at hs
      dsimp [q] at hs
      linarith
    filter_upwards [(h q hq).eventually_lt_const hG,
      eventually_gt_atTop (1:ℝ)] with T hsmall hT
    have hc : 0 ≤ (unfoldedCutoff T / (Ncount 0 T : ℝ)) * positiveGapMass T q := by
      have hd : 0 ≤ unfoldedCutoff T := by
        unfold unfoldedCutoff
        exact div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)
      exact mul_nonneg (div_nonneg hd (Nat.cast_nonneg _)) (positiveGapMass_nonneg hT q)
    rw [firstUnfoldedCoeff, firstCoeff_eq_ties_add_positiveGapMass hT hq] at hsmall
    unfold firstCoeffTieMass
    linarith

theorem firstCoeff_transfer_iff_positiveGapPCC_and_ties :
    FirstCoeffTransfer ↔ PositiveGapPCC ∧ Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  constructor
  · intro h
    have ht := firstCoeffTieMass_tendsto_of_transfer h
    refine ⟨positiveGapPCC_of_pointwise (fun q hq => ?_), ht⟩
    have hlim := ((h q hq).sub ht).div firstCoeff_ratio_tendsto (by norm_num : (1 : ℝ) ≠ 0)
    simp only [sub_zero, div_one] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),
      firstCoeff_ratio_tendsto.eventually_const_lt zero_lt_one] with T hT hpos
    change (firstUnfoldedCoeff T q - firstCoeffTieMass T) /
      (unfoldedCutoff T / (Ncount 0 T : ℝ)) = positiveGapMass T q
    rw [firstUnfoldedCoeff, firstCoeff_eq_ties_add_positiveGapMass hT hq, firstCoeffTieMass]
    apply (div_eq_iff hpos.ne').2
    ring
  · rintro ⟨hp, ht⟩ q hq
    have hq' : Tendsto (fun T : ℝ => positiveGapMass T q) atTop (𝓝 (sineGapMass q)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hp q q hq le_rfl (ε/2) (half_pos hε)] with T he
      rw [Real.dist_eq]
      exact (he q ⟨le_rfl,le_rfl⟩).trans_lt (half_lt_self hε)
    have hh := ht.add (firstCoeff_ratio_tendsto.mul hq')
    simp only [zero_add, one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    exact (firstCoeff_eq_ties_add_positiveGapMass hT hq).symm

/-- With the usual short-window estimate from Fujii/GLSS, strict PCC supplies
the tied-ordinate limit and is therefore equivalent to first-order transfer. -/
theorem firstCoeff_transfer_iff_positiveGapPCC_of_shortWindow
    (hshort : ShortWindowSecondMomentUpper) :
    FirstCoeffTransfer ↔ PositiveGapPCC := by
  constructor
  · intro h
    exact (firstCoeff_transfer_iff_positiveGapPCC_and_ties.mp h).1
  · intro hp
    apply firstCoeff_transfer_iff_positiveGapPCC_and_ties.mpr
    refine ⟨hp, ?_⟩
    have hC := collision_limit_of_positiveGapPCC hp hshort
    have he := (hC.sub tendsto_count_div_mainTerm).mul firstCoeff_ratio_tendsto
    have he' := he.div_const 2
    simp only [sub_self, zero_mul, zero_div] at he'
    apply he'.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hd : unfoldedCutoff T ≠ 0 := (div_pos
      (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)).ne'
    have hc : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
      simpa only [actualCollision, card_copies] using
        occurrenceCollision_eq_card_add_excess (copyOrdinate T)
    change (((actualCollision T : ℝ) / unfoldedCutoff T - (Ncount 0 T : ℝ) / unfoldedCutoff T) *
      (unfoldedCutoff T / (Ncount 0 T : ℝ))) / 2 = firstCoeffTieMass T
    rw [hc, Nat.cast_add]
    unfold firstCoeffTieMass
    by_cases hn : (Ncount 0 T : ℝ) = 0
    · simp [hn]
    · field_simp [hn, hd]
      ring

end RiemannResearch.Analysis.SinePalmGapBlockSieve
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

/-- RH puts each nontrivial zero on the line. Global analytic simplicity then
makes each projected height a singleton at every finite cutoff. -/
theorem firstCoeffTieMass_eq_zero_of_rh_simple (hRH : RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) (T : ℝ) :
    firstCoeffTieMass T = 0 := by
  have hc : actualCollision T = Ncount 0 T := by
    apply (actualCollision_eq_count_iff T).mpr
    intro ρ hρ
    have hz := (mem_cutoff.mp hρ).1
    exact ⟨RH_implies_on_line hRH hz, hsimple ρ hz⟩
  have he : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  have hz : occurrenceExcess (copyOrdinate T) = 0 := by omega
  simp [firstCoeffTieMass, hz]

/-- With RH and simplicity assumed, the inclusive first-coefficient transfer
is exactly positive-gap PCC. No short-window moment premise is needed. -/
theorem firstCoeff_transfer_iff_positiveGapPCC_of_rh_simple (hRH : RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) :
    FirstCoeffTransfer ↔ PositiveGapPCC := by
  have hz : firstCoeffTieMass = (fun _ : ℝ => (0 : ℝ)) :=
    funext (firstCoeffTieMass_eq_zero_of_rh_simple hRH hsimple)
  rw [firstCoeff_transfer_iff_positiveGapPCC_and_ties, hz]
  exact ⟨And.left, fun h => ⟨h, tendsto_const_nhds⟩⟩

end RiemannResearch.Analysis.SinePalmGapBlockSieve
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

open ActualZeroOrdinate PrimeCountingWindow MeasureTheory Zeta23
open scoped BigOperators

/-- The inverse signed counting contour gives the unmarked character sum,
with one summand per actual zero occurrence. -/
theorem primeLabel_phase_sum_eq_ordinateSum {A T : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (u : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), ZeroOrdinate.phase u (primeLabelHeight A T j) =
      ordinateSum T u := by
  rw [← cutoffOrdinate_phase_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [primeLabelHeight_eq_cutoffOrdinate hA hbase (Finset.mem_range.mp hj)]

/-- The complete contour reconstructs factorial pair tests exactly. The
subtracted scalar removes each occurrence paired with itself. -/
theorem factorialCosineGapTest_eq_primeLabelPower {A T : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hN : 0 < Ncount 0 T) (L : ℝ)
    {w : ℝ → ℝ} (hw : Integrable w) :
    factorialCosineGapTest T L w =
      (∫ h : ℝ, (‖∑ j ∈ Finset.range (Ncount 0 T),
        ZeroOrdinate.phase (2 * Real.pi * h * L) (primeLabelHeight A T j)‖ ^ 2 /
        (Ncount 0 T : ℝ)) * w h) - cosineGapProbe w 0 := by
  rw [factorialCosineGapTest_eq T L w hN, ← (fullGapSpectrum_cosine_pairing T L hw).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with h
  rw [primeLabel_phase_sum_eq_ordinateSum hA hbase]
  unfold fullGapSpectrum
  rw [← OrdinateCollisionCertificate.occurrenceAmplitude_normSq,
    ActualZeroCollisionCertificate.actual_occurrenceAmplitude, Complex.normSq_eq_norm_sq]

/-- On RH the horizontal mark in the Landau sum is one at every zero.
Consequently the signed prime rectangle at a regular top recovers the
unmarked zero sum at every real frequency. -/
theorem primeRectangle_eq_ordinateSum_of_rh (hRH : RiemannHypothesis)
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hbase : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    primeRectangleAmplitude A T u = ordinateSum T u := by
  rw [primeRectangleAmplitude_eq_raw hA hAT hbase hreg, landauSum_eq_cosh, ordinateSum]
  unfold ActualZeroOrdinate.sum
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp [RH_implies_on_line hRH (mem_cutoff.mp hρ).1]

/-- Direct pairing with the squared modulus of the signed prime rectangle
under RH, at a regular top. The inverse-staircase version holds at every top. -/
theorem factorialCosineGapTest_eq_rectanglePower_of_rh (hRH : RiemannHypothesis)
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hbase : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hN : 0 < Ncount 0 T)
    (L : ℝ) {w : ℝ → ℝ} (hw : Integrable w) :
    factorialCosineGapTest T L w =
      (∫ h : ℝ, (‖primeRectangleAmplitude A T (2 * Real.pi * h * L)‖ ^ 2 /
        (Ncount 0 T : ℝ)) * w h) - cosineGapProbe w 0 := by
  rw [factorialCosineGapTest_eq_primeLabelPower hA hbase hN L hw]
  simp_rw [primeLabel_phase_sum_eq_ordinateSum hA hbase,
    primeRectangle_eq_ordinateSum_of_rh hRH hA hAT hbase hreg]

/-- Exact first coefficient from the right-continuous contour, with integer
rank subtraction before counting. This applies also to width zero. -/
theorem firstCoeff_eq_signedPrimePrefix {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (T h : ℝ) :
    actualCoeff T (fun _ : Fin 1 => h) 0 =
      (∑ j ∈ Finset.range ⌊primePrefix A T⌋₊,
        ((⌊primePrefix A (min T (primeLabelHeight A T j + h))⌋₊ - (j + 1) : ℕ) : ℝ)) /
        primePrefix A T := by
  simp_rw [primePrefix_eq_count hA hbase, Nat.floor_natCast]
  rw [firstCoeff_eq_prefixCounts]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [primeLabelHeight_eq_cutoffOrdinate hA hbase (Finset.mem_range.mp hj)]

/-- The transfer hypothesis for the first coefficient expressed directly
using the reduced Palm determinant on the model side. -/
theorem firstCoeffTransfer_iff_palm :
    FirstCoeffTransfer ↔ ∀ q : ℝ, 0 < q →
      Filter.Tendsto (fun T : ℝ => actualCoeff T (fun _ : Fin 1 => q / unfoldingScale T) 0)
        Filter.atTop (nhds (palmCoeff (d := 0) q (fun _ => q) 0)) := by
  unfold FirstCoeffTransfer firstUnfoldedCoeff
  exact forall_congr' fun q => forall_congr' fun hq => by rw [firstPalmCoefficient hq.le]

#print axioms firstCoeff_transfer_iff_positiveGapPCC_of_rh_simple
#print axioms factorialCosineGapTest_eq_rectanglePower_of_rh
#print axioms firstCoeff_eq_signedPrimePrefix
#print axioms factorialCosineGapTest_eq_primeLabelPower
#print axioms firstCoeff_limit_iff_contourResidual
#print axioms firstCoeff_transfer_iff_positiveGapPCC_of_shortWindow
#print axioms firstCoeffTransfer_iff_palm
#print axioms mean_zeroFrequency_rightEdge_tendsto

end RiemannResearch.Analysis.SinePalmGapBlockSieve
