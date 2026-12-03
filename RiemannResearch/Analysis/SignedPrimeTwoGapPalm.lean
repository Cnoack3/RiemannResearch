import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Signed prime windows rooted at a zero occurrence and its two adjacent gaps

All sums sample occurrence labels in (0,T] with their analytic multiplicities.
The two flanks partition other labels by chronological order, including labels
at the anchor height. Rectangular survival uses strict gap thresholds. At a
cutoff only the first and last labels can lack a genuine observed neighbor.

The reduced sine kernel and its factorial densities are the classical Palm
model of Shirai and Takahashi, JFA 205 (2003), https://doi.org/10.1016/S0022-1236(03)00171-X.
For occurrence sampling and the GUE spacing conjecture see Arias de Reyna and
Rodgers, Theorem 2, https://arxiv.org/abs/2311.13441. The fixed-order prime
moment comparisons below are explicit arithmetic hypotheses.
-/

noncomputable section
open Finset Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate SinePalmGapBlockSieve SinePalmRankTail MontgomeryPositiveGap
open OrdinateCollisionCertificate
open RiemannResearch.RH.Pareto.ResidueMellin

def earlierLabels (T a : ℝ) (j : ℕ) : Finset ℕ :=
  (range (Ncount 0 T)).filter (fun i => i < j ∧ cutoffOrdinate T j ≤ cutoffOrdinate T i + a)

def laterLabels (T b : ℝ) (j : ℕ) : Finset ℕ :=
  (range (Ncount 0 T)).filter (fun i => j < i ∧ cutoffOrdinate T i ≤ cutoffOrdinate T j + b)

/-- Count every other occurrence in the closed physical window about label j. -/
def rootedOtherCount (T a b : ℝ) (j : ℕ) : ℕ :=
  (earlierLabels T a j).card + (laterLabels T b j).card

/-- The inclusion tests use only right-continuous signed contour ranks, even
at the left endpoint. For a predecessor, test the anchor rank at its height plus a. -/
def primeRootedOtherCount (A T a b : ℝ) (j : ℕ) : ℕ :=
  let rows := range ⌊primePrefix A T⌋₊
  let hit (w : ℝ) (i k : ℕ) := i < k ∧
    (k : ℝ) < primePrefix A (min T (primeLabelHeight A T i + w))
  (rows.filter (fun i => hit a i j)).card + (rows.filter (fun i => hit b j i)).card

theorem primeRootedOtherCount_eq {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (a b : ℝ) {j : ℕ} (hj : j < Ncount 0 T) :
    primeRootedOtherCount A T a b j = rootedOtherCount T a b j := by
  classical
  have hit (w : ℝ) {i k : ℕ} (hi : i < Ncount 0 T) (hk : k < Ncount 0 T) :
      ((k : ℝ) < primePrefix A (min T (primeLabelHeight A T i + w))) ↔
      cutoffOrdinate T k ≤ cutoffOrdinate T i + w := by
    rw [primeLabelHeight_eq_cutoffOrdinate hA hb hi, primePrefix_eq_count hA hb]
    exact_mod_cast (cutoffOrdinate_le_iff_lt_Ncount hk).symm
  unfold primeRootedOtherCount rootedOtherCount earlierLabels laterLabels
  rw [primePrefix_eq_count hA hb T, Nat.floor_natCast]
  dsimp only
  apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext i <;>
    simp only [mem_filter, Finset.mem_range] <;> apply and_congr_right <;> intro hi
  · rw [hit a hi hj]
  · rw [hit b hj hi]

/-- At interior labels an empty reduced window detects both genuine gaps. -/
theorem rootedOtherCount_zero_iff_twoGaps {T a b : ℝ} {j : ℕ} (hj : 0 < j)
    (hn : j + 1 < Ncount 0 T) :
    rootedOtherCount T a b j = 0 ↔ a < cutoffGap T (j-1) ∧ b < cutoffGap T j := by
  have hs : j - 1 + 1 = j := by omega
  simp only [rootedOtherCount, Nat.add_eq_zero_iff, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, cutoffGap, hs]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · by_contra! h
      apply hl (j-1)
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by linarith⟩
    · by_contra! h
      apply hr (j+1)
      exact mem_filter.mpr ⟨Finset.mem_range.mpr hn, by omega, by linarith⟩
  · rintro ⟨ha, hb⟩
    constructor
    · intro i hi
      obtain ⟨_, hij, hx⟩ := mem_filter.mp (show i ∈ earlierLabels T a j from hi)
      have hm := cutoffOrdinate_monotone T (by omega : i ≤ j - 1)
      linarith
    · intro i hi
      obtain ⟨_, hij, hx⟩ := mem_filter.mp (show i ∈ laterLabels T b j from hi)
      have hm := cutoffOrdinate_monotone T (by omega : j + 1 ≤ i)
      linarith

def rootedVoidLabels (T a b : ℝ) : Finset ℕ :=
  (range (Ncount 0 T)).filter (fun j => rootedOtherCount T a b j = 0)

def twoGapLabels (T a b : ℝ) : Finset ℕ :=
  (range (Ncount 0 T)).filter (fun j =>
    0 < j ∧ j+1 < Ncount 0 T ∧ a < cutoffGap T (j-1) ∧ b < cutoffGap T j)

def boundaryVoidLabels (T a b : ℝ) : Finset ℕ :=
  (rootedVoidLabels T a b).filter (fun j => j = 0 ∨ j+1 = Ncount 0 T)

theorem rootedVoid_card_exact (T a b : ℝ) :
    (rootedVoidLabels T a b).card =
    (twoGapLabels T a b).card + (boundaryVoidLabels T a b).card := by
  have he : rootedVoidLabels T a b = twoGapLabels T a b ∪ boundaryVoidLabels T a b := by
    ext j
    simp only [rootedVoidLabels, twoGapLabels, boundaryVoidLabels, mem_filter,
      Finset.mem_range, Finset.mem_union]
    by_cases h : j < Ncount 0 T
    · by_cases hj : 0 < j ∧ j+1 < Ncount 0 T
      · have hn : ¬ (j = 0 ∨ j+1 = Ncount 0 T) := by omega
        simp [h, hj.1, hj.2, hn, rootedOtherCount_zero_iff_twoGaps hj.1 hj.2]
      · have hend : j = 0 ∨ j+1 = Ncount 0 T := by omega
        simp [h, hend, ← and_assoc, hj]
    · simp [h]
  have hd : Disjoint (twoGapLabels T a b) (boundaryVoidLabels T a b) := by
    apply Finset.disjoint_left.mpr
    intro j hm hp
    obtain ⟨_, hj, hn, _⟩ := mem_filter.mp (show j ∈ twoGapLabels T a b from hm)
    have hb := (mem_filter.mp (show j ∈ boundaryVoidLabels T a b from hp)).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

theorem boundaryVoidLabels_card_le (T a b : ℝ) : (boundaryVoidLabels T a b).card ≤ 2 := by
  have h : boundaryVoidLabels T a b ⊆ ({0, Ncount 0 T - 1} : Finset ℕ) := by
    intro j hj
    rcases (mem_filter.mp (show j ∈ boundaryVoidLabels T a b from hj)).2 with h | h
    · simp [h]
    · have he : j = Ncount 0 T - 1 := by omega
      simp [he]
  exact (Finset.card_le_card h).trans (by calc
    _ ≤ ({Ncount 0 T - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp)

def rootedMoment (T a b : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ range (Ncount 0 T), ((rootedOtherCount T a b j).choose k : ℝ)) / (Ncount 0 T : ℝ)

def primeRootedMoment (A T a b : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ range ⌊primePrefix A T⌋₊, ((primeRootedOtherCount A T a b j).choose k : ℝ)) /
    primePrefix A T

theorem primeRootedMoment_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (T a b : ℝ) (k : ℕ) :
    primeRootedMoment A T a b k = rootedMoment T a b k := by
  unfold primeRootedMoment rootedMoment
  rw [primePrefix_eq_count hA hb T, Nat.floor_natCast]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [primeRootedOtherCount_eq hA hb a b (Finset.mem_range.mp hj)]

theorem rootedMoment_zero {T : ℝ} (hT : 0 < Ncount 0 T) (a b : ℝ) :
    rootedMoment T a b 0 = 1 := by simp [rootedMoment, Nat.ne_of_gt hT]

/-- Each positive separation is counted from its upper endpoint at width a
and from its lower endpoint at width b. A tied unordered pair occurs twice. -/
theorem rootedMoment_one (T a b : ℝ) :
    rootedMoment T a b 1 =
      actualCoeff T (fun _ : Fin 1 => a) 0 + actualCoeff T (fun _ : Fin 1 => b) 0 := by
  classical
  have left : (∑ j ∈ range (Ncount 0 T), (earlierLabels T a j).card) =
      (candidates T (fun _ : Fin 1 => a)).card := by
    simp only [earlierLabels, Finset.card_filter, first_candidates_card]
    exact Finset.sum_comm
  have right : (∑ j ∈ range (Ncount 0 T), (laterLabels T b j).card) =
      (candidates T (fun _ : Fin 1 => b)).card := by
    simp only [laterLabels, Finset.card_filter, first_candidates_card]
  unfold rootedMoment
  simp only [Nat.choose_one_right, rootedOtherCount, Nat.cast_add, Finset.sum_add_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, left, right, add_div]
  simp [actualCoeff]

/-- The first two-flank term has one predecessor and one successor, counted
by their labels even when all three ordinates coincide. -/
theorem rootedMoment_two (T a b : ℝ) :
    rootedMoment T a b 2 = (∑ j ∈ range (Ncount 0 T),
      let l := (earlierLabels T a j).card
      let r := (laterLabels T b j).card
      ((l.choose 2 : ℝ) + (l : ℝ) * (r : ℝ) + (r.choose 2 : ℝ))) / (Ncount 0 T : ℝ) := by
  unfold rootedMoment
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [rootedOtherCount]
  generalize (earlierLabels T a j).card = l
  generalize (laterLabels T b j).card = r
  have h (m : ℕ) : (l+m).choose 2 = l.choose 2 + l * m + m.choose 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Nat.choose_succ_succ' (l+m) 1, Nat.choose_succ_succ' m 1, ih]
      simp only [Nat.choose_one_right, Nat.mul_succ, show 1 + 1 = (2 : ℕ) by decide]
      omega
  exact_mod_cast h r

/-- The first coefficient retains the whole ordered tie excess and both
positive-separation contributions in the repository's unfolding. -/
theorem primeRootedMoment_one_split {A T a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hT : 1 < T) (ha : 0 < a) (hb : 0 < b) :
    primeRootedMoment A T (a / unfoldingScale T) (b / unfoldingScale T) 1 =
      (occurrenceExcess (copyOrdinate T) : ℝ) /
        (Ncount 0 T : ℝ) + (unfoldedCutoff T / (Ncount 0 T : ℝ)) *
          (positiveGapMass T a + positiveGapMass T b) := by
  rw [primeRootedMoment_eq hA hbase, rootedMoment_one,
    firstCoeff_eq_ties_add_positiveGapMass hT ha, firstCoeff_eq_ties_add_positiveGapMass hT hb]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def rootedVoidMass (T a b : ℝ) : ℝ := (rootedVoidLabels T a b).card / (Ncount 0 T : ℝ)

theorem rootedVoid_sieve_error (T a b : ℝ) (r : ℕ) :
    |rootedVoidMass T a b - ∑ k ∈ range r, (-1 : ℝ)^k * rootedMoment T a b k| ≤
      rootedMoment T a b r := by
  classical
  have hv : ((rootedVoidLabels T a b).card : ℝ) =
      ∑ j ∈ range (Ncount 0 T), if rootedOtherCount T a b j = 0 then (1 : ℝ) else 0 := by
    simp only [rootedVoidLabels, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero]
  unfold rootedVoidMass rootedMoment
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [← sub_div, abs_div, Nat.abs_cast, hv]
  exact div_le_div_of_nonneg_right (marked_sieve_error _ _ r) (Nat.cast_nonneg _)

private theorem rootedOtherCount_lt {T : ℝ} (a b : ℝ) {j : ℕ} (hj : j < Ncount 0 T) :
    rootedOtherCount T a b j < Ncount 0 T := by
  let l := earlierLabels T a j
  let r := laterLabels T b j
  have hd : Disjoint l r := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    have hx := (mem_filter.mp (show i ∈ earlierLabels T a j from hi)).2.1
    have hy := (mem_filter.mp (show i ∈ laterLabels T b j from hr)).2.1
    omega
  have hsub : l ∪ r ⊆ (range (Ncount 0 T)).erase j := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hm, hx, _⟩ := mem_filter.mp (show i ∈ earlierLabels T a j from hi)
      exact Finset.mem_erase.mpr ⟨ne_of_lt hx, hm⟩
    · obtain ⟨hm, hx, _⟩ := mem_filter.mp (show i ∈ laterLabels T b j from hi)
      exact Finset.mem_erase.mpr ⟨ne_of_gt hx, hm⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
    Finset.card_range] at hh
  change l.card + r.card < Ncount 0 T
  omega

/-- Finite signed expansion at the exact occurrence cutoff. -/
theorem rootedVoidMass_exact (T a b : ℝ) :
    rootedVoidMass T a b =
      ∑ k ∈ range (Ncount 0 T), (-1 : ℝ)^k * rootedMoment T a b k := by
  have hz : rootedMoment T a b (Ncount 0 T) = 0 := by
    unfold rootedMoment
    rw [Finset.sum_eq_zero, zero_div]
    intro j hj
    rw [Nat.choose_eq_zero_of_lt (rootedOtherCount_lt a b (Finset.mem_range.mp hj)), Nat.cast_zero]
  have he := rootedVoid_sieve_error T a b (Ncount 0 T)
  rw [hz] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

def palmWindowMoment (a b : ℝ) (k : ℕ) : ℝ :=
  (∫ x in (Set.univ.pi fun _ : Fin k => Ioc (-a) b),
    (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det) / k.factorial

/-- Fredholm series for the empty reduced Palm window about a typical point. -/
def palmTwoGapVoid (a b : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * palmWindowMoment a b k

theorem palmWindowMoment_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ palmWindowMoment a b k ∧ palmWindowMoment a b k ≤ (a+b)^k / k.factorial := by
  let B := Set.univ.pi (fun _ : Fin k => Ioc (-a) b)
  have hB : (volume B).toReal = (a+b)^k := by
    simpa [B, sub_neg_eq_add, add_comm b a] using Real.volume_pi_Ioc_toReal
      (a := fun _ : Fin k => -a) (b := fun _ => b) (fun _ => by linarith)
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) B :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B)
    (f := fun x => (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det) hi
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef x).det_nonneg]
      exact reducedSineKernel_det_le_one x)
  unfold palmWindowMoment
  constructor
  · exact div_nonneg (integral_nonneg fun x => (reducedSineKernel_posSemidef x).det_nonneg)
      (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, mul_one] at h
    exact (le_abs_self _).trans (h.trans_eq hB)

private theorem summable_palmWindowMoment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (palmWindowMoment a b) := by
  apply (NormedSpace.expSeries_div_hasSum_exp (a+b)).summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (palmWindowMoment_bounds ha hb k).1]
  exact (palmWindowMoment_bounds ha hb k).2

/-- Model-side identification. For a reduced point process with the sine
factorial moment formula on this window, the Fredholm series equals the
probability of no other points. -/
theorem palmTwoGapVoid_eq_empty_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (hn : Measurable n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ k, Integrable (fun w => ((n w).choose k : ℝ)) μ)
    (hm : ∀ k, (∫ w, ((n w).choose k : ℝ) ∂μ) = palmWindowMoment a b k) :
    palmTwoGapVoid a b = μ.real {w | n w = 0} := by
  classical
  let W := {w | n w = 0}
  have hW : MeasurableSet W := hn (measurableSet_singleton (0 : ℕ))
  let V := W.indicator (fun _ => (1 : ℝ))
  have hV : Integrable V μ := (integrable_const (1 : ℝ)).indicator hW
  have hv : (∫ w, V w ∂μ) = μ.real W := integral_indicator_one hW
  let P (r : ℕ) (w : Ω) := ∑ k ∈ range r, (-1 : ℝ)^k * ((n w).choose k : ℝ)
  have hP (r : ℕ) : Integrable (P r) μ :=
    integrable_finsetSum _ fun k _ => (hi k).const_mul _
  have hInt (r : ℕ) : (∫ w, P r w ∂μ) =
      ∑ k ∈ range r, (-1 : ℝ)^k * palmWindowMoment a b k := by
    simp only [P, integral_finsetSum _ (fun k _ => (hi k).const_mul ((-1 : ℝ)^k)),
      integral_const_mul, hm]
  have herr (r : ℕ) : ‖μ.real W - ∑ k ∈ range r, (-1 : ℝ)^k * palmWindowMoment a b k‖ ≤
      palmWindowMoment a b r := by
    rw [← hv, ← hInt, ← integral_sub hV (hP r), ← hm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hV.sub (hP r)).norm (hi r) ?_)
    intro w
    have h := marked_sieve_error ({()} : Finset Unit) (fun _ => n w) r
    by_cases hz : n w = 0 <;>
      simpa [Real.norm_eq_abs, V, W, Set.indicator, P, Pi.sub_apply, hz] using h
  have hs := summable_palmWindowMoment ha hb
  have hsign : Summable (fun k : ℕ => (-1 : ℝ)^k * palmWindowMoment a b k) := by
    apply hs.norm.of_norm_bounded
    intro k
    simp [norm_mul]
  have hzero := squeeze_zero_norm herr hs.tendsto_atTop_zero
  have hlim := (tendsto_const_nhds (x := μ.real W) (f := atTop)).sub hsign.hasSum.tendsto_sum_nat
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)).symm

theorem palmWindowMoment_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    palmWindowMoment a b 1 = sineGapMass a + sineGapMass b := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let f (x : ℝ) := reducedSineKernel x x
  have hf : Continuous f := by
    simp only [f, reducedSineKernel_diag]
    exact continuous_const.sub
      ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
  have hbox : Set.univ.pi (fun _ : Fin 1 => Ioc (-a) b) = e ⁻¹' Ioc (-a) b := by
    ext z
    constructor
    · intro hz
      exact hz default (Set.mem_univ _)
    · intro hz i _
      rw [Subsingleton.elim i (default : Fin 1)]
      exact hz
  have hchange := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding f (Ioc (-a) b)
  have he : palmWindowMoment a b 1 = ∫ x in (-a)..b, f x := by
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ b), ← hchange]
    unfold palmWindowMoment
    simp only [Nat.factorial_one, Nat.cast_one, div_one, hbox, Matrix.det_unique]
    rfl
  have hneg : (∫ x in (-a)..0, f x) = ∫ x in (0 : ℝ)..a, f x := by
    simpa only [f, reducedSineKernel_diag, neg_zero, mul_neg, Real.sinc_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) f).symm
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (a := -a) (b := (0 : ℝ)) (c := b) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), hneg]
  exact congrArg₂ (· + ·) (reducedSineKernel_diag_integral a) (reducedSineKernel_diag_integral b)

/-- Even the order-one arithmetic premise on symmetric windows, for every
positive width, is precisely positive-gap PCC and vanishing normalized tie mass. -/
theorem symmetric_primeRootedMoment_one_iff {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) :
    (∀ q : ℝ, 0 < q → Tendsto (fun T => primeRootedMoment A T
      (q / unfoldingScale T) (q / unfoldingScale T) 1) atTop (𝓝 (palmWindowMoment q q 1))) ↔
      PositiveGapPCC ∧ Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  rw [← firstCoeff_transfer_iff_positiveGapPCC_and_ties]
  have hex (T q : ℝ) : primeRootedMoment A T (q / unfoldingScale T) (q / unfoldingScale T) 1 =
      2 * firstUnfoldedCoeff T q := by
    rw [primeRootedMoment_eq hA hbase, rootedMoment_one, two_mul]
    rfl
  have hmodel {q : ℝ} (hq : 0 < q) : palmWindowMoment q q 1 = 2 * sineGapMass q := by
    rw [palmWindowMoment_one hq.le hq.le, two_mul]
  constructor
  · intro h q hq
    simpa only [hex, hmodel hq, ← mul_assoc, show (1/2 : ℝ) * 2 = 1 by norm_num, one_mul]
      using (h q hq).const_mul (1/2 : ℝ)
  · intro h q hq
    simpa only [hex, hmodel hq] using (h q hq).const_mul 2

/-- Genuine interior pairs divided by all sampled occurrences. -/
def unfoldedTwoGapSurvival (T a b : ℝ) : ℝ :=
  (twoGapLabels T (a / unfoldingScale T) (b / unfoldingScale T)).card / (Ncount 0 T : ℝ)

/-- Joint survival from the full signed prime contour at finite height.
The two possible endpoint contributions remain in the equality. -/
theorem unfoldedTwoGapSurvival_exact {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (T a b : ℝ) :
    unfoldedTwoGapSurvival T a b =
      (∑ k ∈ range ⌊primePrefix A T⌋₊, (-1 : ℝ)^k * primeRootedMoment A T
        (a / unfoldingScale T) (b / unfoldingScale T) k) -
      (boundaryVoidLabels T (a / unfoldingScale T) (b / unfoldingScale T)).card /
        primePrefix A T := by
  rw [primePrefix_eq_count hA hbase T, Nat.floor_natCast]
  simp_rw [primeRootedMoment_eq hA hbase]
  rw [← rootedVoidMass_exact, rootedVoidMass, rootedVoid_card_exact, Nat.cast_add, add_div,
    add_sub_cancel_right]
  rfl

/-- Number of genuine two-gap observations outside the compact square [0,q]^2. -/
def largeTwoGapCount (T q : ℝ) : ℕ :=
  ((range (Ncount 0 T - 2)).filter (fun i =>
    q < unfoldingScale T * max (cutoffGap T i) (cutoffGap T (i+1)))).card

/-- Summing the span of the two flanks telescopes. -/
theorem genuineTwoGapSpanSum (T : ℝ) :
    let n := Ncount 0 T - 2
    ∑ i ∈ range n, (cutoffGap T i + cutoffGap T (i+1)) =
      (cutoffOrdinate T n - cutoffOrdinate T 0) +
        (cutoffOrdinate T (n+1) - cutoffOrdinate T 1) := by
  dsimp only
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_range_sub (cutoffOrdinate T) _)
    (Finset.sum_range_sub (fun i => cutoffOrdinate T (i+1)) _)

theorem largeTwoGapCount_bound {T : ℝ} (hT : 1 < T) (q : ℝ) :
    q * (largeTwoGapCount T q : ℝ) ≤ 2 * (T * unfoldingScale T) := by
  let n := Ncount 0 T - 2
  let rows := (range n).filter (fun i =>
    q < unfoldingScale T * max (cutoffGap T i) (cutoffGap T (i+1)))
  have hs : 0 ≤ unfoldingScale T := div_nonneg (Real.log_nonneg hT.le) (by positivity)
  have hn (i : ℕ) : 0 ≤ cutoffOrdinate T i := by
    by_cases hi : i < Ncount 0 T
    · exact (cutoffOrdinate_bounds hi).1.le
    · rw [cutoffOrdinate_of_count_le (le_of_not_gt hi)]
      linarith
  calc
    _ = ∑ i ∈ rows, q := by simp [largeTwoGapCount, rows, n, mul_comm]
    _ ≤ ∑ i ∈ rows, unfoldingScale T * (cutoffGap T i + cutoffGap T (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hw := (mem_filter.mp hi).2
      exact hw.le.trans (mul_le_mul_of_nonneg_left (max_le
        (by linarith [cutoffGap_nonneg T (i+1)]) (by linarith [cutoffGap_nonneg T i])) hs)
    _ ≤ ∑ i ∈ range n, unfoldingScale T * (cutoffGap T i + cutoffGap T (i+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun i _ _ => mul_nonneg hs ((cutoffGap_nonneg T i).trans
        (le_add_of_nonneg_right (cutoffGap_nonneg T (i+1))))
    _ ≤ _ := by
      rw [← Finset.mul_sum, genuineTwoGapSpanSum]
      have h : cutoffOrdinate T n - cutoffOrdinate T 0 +
          (cutoffOrdinate T (n+1) - cutoffOrdinate T 1) ≤ 2*T := by
        linarith only [cutoffOrdinate_le T n, cutoffOrdinate_le T (n+1), hn 0, hn 1]
      exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

/-- Unconditional asymptotic tightness of the actual two-gap distributions,
with every occurrence retained in the normalizing count. -/
theorem eventually_largeTwoGapFraction_lt {q c : ℝ} (hq : 0 < q) (hc : 2 / q < c) :
    ∀ᶠ T : ℝ in atTop, (largeTwoGapCount T q : ℝ) / (Ncount 0 T : ℝ) < c := by
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hR : Tendsto (fun T : ℝ => T * unfoldingScale T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hN.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hb := (hR.const_mul (2 / q))
  rw [mul_one] at hb
  filter_upwards [hb.eventually_lt_const hc, eventually_gt_atTop (1 : ℝ)] with T htime hT
  have he : (largeTwoGapCount T q : ℝ) ≤ 2 * (T * unfoldingScale T) / q :=
    (le_div_iff₀ hq).mpr (by simpa only [mul_comm q] using largeTwoGapCount_bound hT q)
  apply lt_of_le_of_lt _ htime
  convert div_le_div_of_nonneg_right he
    (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ)) using 1
  ring

/-- The contribution of at most two endpoint labels vanishes at large height. -/
theorem two_div_count_tendsto : Tendsto (fun T : ℝ => 2 / (Ncount 0 T : ℝ))
    atTop (𝓝 0) := by
  obtain ⟨c, hc, hlarge⟩ := exists_count_normalization
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [hlarge, eventually_gt_atTop (|x|/c),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hT hlog
    have hx : |x| < c * T := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hT
    exact (le_abs_self x).trans (hx.le.trans
      ((le_mul_of_one_le_right ((abs_nonneg x).trans hx.le) hlog).trans h))
  exact hn.const_div_atTop 2

/-- Matching the factorial moments of an occurrence-rooted signed contour
at fixed orders suffices for joint survival at this rectangle. The proof
takes the height limit at fixed order and uses the sine determinant bound
only on the model side. It never assumes a zeta process limit. -/
theorem twoGapSurvival_of_primeRootedMoments {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ k : ℕ, Tendsto (fun T => primeRootedMoment A T
      (a / unfoldingScale T) (b / unfoldingScale T) k) atTop (𝓝 (palmWindowMoment a b k))) :
    Tendsto (fun T => unfoldedTwoGapSurvival T a b) atTop (𝓝 (palmTwoGapVoid a b)) := by
  let m := palmWindowMoment a b
  let M (T : ℝ) := rootedMoment T (a / unfoldingScale T) (b / unfoldingScale T)
  let V (T : ℝ) := rootedVoidMass T (a / unfoldingScale T) (b / unfoldingScale T)
  let cutSum (c : ℕ → ℝ) (r : ℕ) := ∑ k ∈ range r, (-1 : ℝ)^k * c k
  have hM (k : ℕ) : Tendsto (fun T => M T k) atTop (𝓝 (m k)) := by
    simpa only [M, m, primeRootedMoment_eq hA hbase] using hm k
  have hs : Summable m := summable_palmWindowMoment ha hb
  have hsign : Summable (fun k : ℕ => (-1 : ℝ)^k * m k) := by
    apply hs.norm.of_norm_bounded
    intro k
    simp [norm_mul]
  have hpartial : Tendsto (cutSum m) atTop (𝓝 (palmTwoGapVoid a b)) :=
    hsign.hasSum.tendsto_sum_nat
  have hp (r : ℕ) : Tendsto (fun T => cutSum (M T) r) atTop (𝓝 (cutSum m r)) :=
    tendsto_finsetSum _ fun k _ => (hM k).const_mul _
  have hV : Tendsto V atTop (𝓝 (palmTwoGapVoid a b)) := by
    apply tendsto_order.2
    constructor
    · intro z hz
      have hlow := hpartial.sub hs.tendsto_atTop_zero
      rw [sub_zero] at hlow
      obtain ⟨r, hr⟩ := (hlow.eventually_const_lt hz).exists
      filter_upwards [((hp r).sub (hM r)).eventually_const_lt hr] with T hT
      have h := (abs_le.mp (rootedVoid_sieve_error T
        (a / unfoldingScale T) (b / unfoldingScale T) r)).1
      change -(M T r) ≤ V T - cutSum (M T) r at h
      change z < cutSum (M T) r - M T r at hT
      linarith
    · intro z hz
      have hhigh := hpartial.add hs.tendsto_atTop_zero
      rw [add_zero] at hhigh
      obtain ⟨r, hr⟩ := (hhigh.eventually_lt_const hz).exists
      filter_upwards [((hp r).add (hM r)).eventually_lt_const hr] with T hT
      have h := (abs_le.mp (rootedVoid_sieve_error T
        (a / unfoldingScale T) (b / unfoldingScale T) r)).2
      change V T - cutSum (M T) r ≤ M T r at h
      change cutSum (M T) r + M T r < z at hT
      linarith
  let e (T : ℝ) := ((boundaryVoidLabels T (a / unfoldingScale T) (b / unfoldingScale T)).card : ℝ) /
    (Ncount 0 T : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero _ _ two_div_count_tendsto
    · intro T
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro T
      exact div_le_div_of_nonneg_right (by exact_mod_cast boundaryVoidLabels_card_le T _ _)
        (Nat.cast_nonneg _)
  have hx (T : ℝ) : V T = unfoldedTwoGapSurvival T a b + e T := by
    dsimp only [V, rootedVoidMass, unfoldedTwoGapSurvival, e]
    rw [rootedVoid_card_exact, Nat.cast_add, add_div]
  have hout := hV.sub he
  simpa only [hx, add_sub_cancel_right, sub_zero] using hout

#print axioms palmTwoGapVoid_eq_empty_probability
#print axioms primeRootedOtherCount_eq
#print axioms rootedOtherCount_zero_iff_twoGaps
#print axioms rootedVoid_card_exact
#print axioms primeRootedMoment_one_split
#print axioms symmetric_primeRootedMoment_one_iff
#print axioms rootedMoment_two
#print axioms unfoldedTwoGapSurvival_exact
#print axioms rootedVoidMass_exact
#print axioms eventually_largeTwoGapFraction_lt
#print axioms twoGapSurvival_of_primeRootedMoments

end RiemannResearch.Analysis.PrimeCountingWindow
