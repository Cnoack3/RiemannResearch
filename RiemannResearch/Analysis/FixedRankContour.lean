import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# Fixed-rank spacings from the signed occurrence contour

The height integration is on the whole real line, with the list of zeros
clipped to (T,2T]. This retains the two boundary triangles exactly.
The conventions for ordered Palm positions follow Arias de Reyna and Rodgers,
arXiv:2311.13441, §5.2. No joint spacing hypothesis is used.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour

open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersHeight MontgomeryPositiveGap
open SignedOccurrenceSlidingDetector SignedCoverageRanks

/-- Zero-based global labels with both endpoints in the dyadic block. -/
def roots (T : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.Ico (Ncount 0 T) (Ncount 0 (2 * T) - k)

/-- Distance to the k-th successor, including a possible zero distance. -/
def distance (T : ℝ) (k j : ℕ) : ℝ :=
  unfoldingScale T * (ordinate (j + k) - ordinate j)

theorem ord_mono : Monotone ordinate := fun _ _ hij =>
  (ordinate_le_iff_count _ _).2 (hij.trans_lt ((ordinate_le_iff_count _ _).1 le_rfl))

private theorem rank_filter (T h t : ℝ) (k : ℕ) :
    (roots T k).filter (fun j => t ∈ Ico (ordinate (j + k)-h) (ordinate j)) =
    Finset.Ico (Ncount 0 (max t T)) (Ncount 0 (max (max t T) (min (t+h) (2 * T))) - k) := by
  ext j
  have lo (x : ℝ) : Ncount 0 x ≤ j ↔ x < ordinate j := by
    simpa only [not_le, Nat.not_lt] using (not_congr (ordinate_le_iff_count j x)).symm
  have hi (x : ℝ) : j < Ncount 0 x - k ↔ ordinate (j + k) ≤ x := by
    rw [ordinate_le_iff_count]
    omega
  simp only [roots, Finset.mem_filter, Finset.mem_Ico, Set.mem_Ico, lo, hi,
    max_lt_iff, le_max_iff, le_min_iff, sub_le_iff_le_add]
  have hm := ord_mono (Nat.le_add_right j k)
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨hd,ha⟩,Or.inr ⟨hc,hb⟩⟩
  · rintro ⟨⟨ha,hb⟩,(hc|hc)|⟨hc,hd⟩⟩
    · exact ((ha.trans_le hm).not_ge hc).elim
    · exact ((hb.trans_le hm).not_ge hc).elim
    · exact ⟨⟨hb,hd⟩,hc,ha⟩

/-- At each height a run of m occurrences contains exactly (m-k)₊ pairs
of rank difference k. The count comes from the signed zero-mode jumps. -/
theorem contour_hinge {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 0 ≤ T)
    (h t : ℝ) (k : ℕ) :
    max (count A T (2 * T) h t - k) 0 =
      ∑ j ∈ roots T k, (Ico (ordinate (j + k)-h) (ordinate j)).indicator
        (fun _ : ℝ => (1 : ℝ)) t := by
  classical
  rw [count_eq_clipped_counts hA hb hT]
  simp only [Set.indicator, ← Finset.sum_filter, rank_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Nat.card_Ico]
  generalize Ncount 0 (max t T) = a
  generalize Ncount 0 (max (max t T) (min (t+h) (2 * T))) = b
  rw [Nat.sub_right_comm, Nat.sub_sub]
  by_cases hab : a + k ≤ b
  · rw [Nat.cast_sub hab, Nat.cast_add, max_eq_left] <;>
      linarith [show (a : ℝ) + k ≤ b by exact_mod_cast hab]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hab), Nat.cast_zero, max_eq_right]
    linarith [show (b : ℝ) < a + k by exact_mod_cast lt_of_not_ge hab]

/-- Normalization by the number of actual occurrences, with q in unfolded units. -/
def potential (A T : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (unfoldingScale T * ∫ t : ℝ, max (count A T (2 * T) (q / unfoldingScale T) t - k) 0) /
    (Ncount T (2 * T) : ℝ)

/-- Exact stop-loss integral for every strike, including zero and ranks
larger than the number of occurrences. No endpoint or tie errors. -/
theorem potential_eq {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 1 < T)
    (k : ℕ) (q : ℝ) :
    potential A T k q =
      (∑ j ∈ roots T k, max (q - distance T k j) 0) / (Ncount T (2 * T) : ℝ) := by
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have ht0 := (zero_lt_one.trans ht).le
  have hi (j : ℕ) : Integrable ((Ico (ordinate (j + k) - q / unfoldingScale T)
      (ordinate j)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  unfold potential
  simp_rw [contour_hinge hA hb ht0]
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
    smul_eq_mul, mul_one, mul_max_of_nonneg _ _ hs.le, mul_zero]
  unfold distance
  congr 1
  field_simp
  ring

/-- Includes pairs at the same ordinate. Subtracting the value at zero leaves
exactly the strictly positive spacing statistic. -/
def inclusive (T : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ roots T k, if distance T k j ≤ q then (1 : ℝ) else 0) /
    (Ncount T (2 * T) : ℝ)

def positive (T : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ roots T k, if 0 < distance T k j ∧ distance T k j ≤ q then (1 : ℝ) else 0) /
    (Ncount T (2 * T) : ℝ)

theorem positive_eq (T : ℝ) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    positive T k q = inclusive T k q - inclusive T k 0 := by
  unfold positive inclusive
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : distance T k j ≤ 0
  · simp [h, h.trans hq, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

private theorem single_secant (x a b : ℝ) (hab : a < b) :
    (if x ≤ a then (1 : ℝ) else 0) * (b-a) ≤ max (b-x) 0 - max (a-x) 0 ∧
    max (b-x) 0 - max (a-x) 0 ≤ (if x ≤ b then (1 : ℝ) else 0) * (b-a) := by
  by_cases h : x ≤ a
  · rw [if_pos h, if_pos (h.trans hab.le), max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (h.trans hab.le))]
    constructor <;> linarith
  rw [if_neg h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  by_cases h' : x ≤ b
  · rw [if_pos h', max_eq_left (sub_nonneg.mpr h')]
    constructor <;> linarith
  · rw [if_neg h', max_eq_right (sub_nonpos.mpr (le_of_not_ge h'))]
    simp

/-- The actual distribution is bracketed by adjacent contour secants. -/
theorem contour_secant {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 1 < T)
    (k : ℕ) {a b : ℝ} (hab : a < b) :
    inclusive T k a ≤ (potential A T k b - potential A T k a) / (b-a) ∧
    (potential A T k b - potential A T k a) / (b-a) ≤ inclusive T k b := by
  rw [le_div_iff₀ (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab),
    potential_eq hA hb ht, potential_eq hA hb ht]
  unfold inclusive
  rw [← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
      (single_secant _ _ _ hab).1) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
      (single_secant _ _ _ hab).2) (Nat.cast_nonneg _)

private theorem integrable_hinge {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (ht : 0 ≤ T) (k : ℕ) (h : ℝ) :
    Integrable (fun t => max (count A T (2 * T) h t - k) 0) := by
  simp_rw [contour_hinge hA hb ht]
  refine integrable_finsetSum _ fun j _ => ?_
  exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

/-- Difference of adjacent strikes is a bounded, binary contour test. -/
theorem layer_eq {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 0 ≤ T)
    (j : ℕ) (q : ℝ) :
    potential A T j q - potential A T (j + 1) q =
      (unfoldingScale T * ∫ t : ℝ,
        if (j : ℝ) < count A T (2 * T) (q / unfoldingScale T) t then (1 : ℝ) else 0) /
        (Ncount T (2 * T) : ℝ) := by
  unfold potential
  rw [← sub_div, ← mul_sub, ← integral_sub (integrable_hinge hA hb ht j _)
    (integrable_hinge hA hb ht (j + 1) _)]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [count_eq_clipped_counts hA hb ht, Nat.cast_add, Nat.cast_one]
  generalize Ncount 0 (max t T) = a
  generalize Ncount 0 (max (max t T) (min (t + q / unfoldingScale T) (2 * T))) = b
  split_ifs with h
  · have hh : (j : ℝ) + a < b := by linarith
    have hn : j + a < b := by exact_mod_cast hh
    have hs : (j : ℝ) + a + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hn)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

theorem potential_zeroStrike {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 1 < T)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) {q : ℝ} (hq : 0 ≤ q) :
    potential A T 0 q = q := by
  have ht0 := (zero_lt_one.trans ht).le
  have he := Ncount_add (a := 0) (b := T) ht0 (show T ≤ 2 * T by linarith)
  rw [potential_eq hA hb ht]
  simp only [distance, Nat.add_zero, sub_self, mul_zero, sub_zero, max_eq_left hq,
    Finset.sum_const, nsmul_eq_mul, roots, Nat.sub_zero, Nat.card_Ico, he, Nat.add_sub_cancel_left]
  field_simp

theorem potential_nonneg (A T : ℝ) (k : ℕ) (q : ℝ) (ht : 1 < T) :
    0 ≤ potential A T k q :=
  div_nonneg (mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
    (integral_nonneg fun _ => le_max_right _ _)) (Nat.cast_nonneg _)

theorem potential_mono {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 1 < T)
    (k : ℕ) : Monotone (potential A T k) := by
  intro a b hab
  rw [potential_eq hA hb ht, potential_eq hA hb ht]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    max_le_max (sub_le_sub hab le_rfl) le_rfl) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.FixedRankContour.potential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potential_eq

/-- info: 'RiemannResearch.Analysis.FixedRankContour.layer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layer_eq

end RiemannResearch.Analysis.FixedRankContour
