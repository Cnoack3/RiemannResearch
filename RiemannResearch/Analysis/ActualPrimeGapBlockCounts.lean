import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.PrimeRectangleTruncation
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Consecutive actual zeta gaps from the signed Landau count

The cumulative spacings in Arias de Reyna and Rodgers, arXiv:2311.13441,
Theorem 2(iv), are measured from one occurrence anchor. The finite identities
below express their joint distribution functions in terms of the signed Landau
rectangle with right-continuous counts. At zero frequency the finite truncation
of its right edge suffices for every rank comparison. The limiting joint
threshold probabilities at the microscopic scale remain open.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Counting chronological labels below an inclusive threshold gives the actual
zero count up to that threshold, clipped to the finite cutoff. -/
theorem cutoffPrefixCount_eq (T b : ℝ) :
    ((Finset.range (Ncount 0 T)).filter (fun i => cutoffOrdinate T i ≤ b)).card =
      Ncount 0 (min T b) := by
  classical
  have hcut : (cutoff T).filter (fun ρ => ρ.im ≤ b) = cutoff (min T b) := by
    ext ρ
    simp [mem_cutoff, and_assoc]
  rw [Finset.card_filter]
  rw [cutoffOrdinate_sum T (fun x => if x ≤ b then (1 : ℕ) else 0)]
  calc
    _ = ∑ ρ ∈ cutoff T, if ρ.im ≤ b then zeroMult ρ else 0 := by
      rw [← Finset.sum_attach (cutoff T) (fun ρ => if ρ.im ≤ b then zeroMult ρ else 0)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : ρ.val.im ≤ b <;> simp [copyOrdinate, h]
    _ = _ := by rw [← Finset.sum_filter, hcut, ← count_eq_sum]

/-- Inversion of the clipped actual zero-counting staircase at a genuine
occurrence. This includes equality at a jump of any multiplicity. -/
theorem cutoffOrdinate_le_iff_lt_Ncount {T b : ℝ} {i : ℕ} (hi : i < Ncount 0 T) :
    cutoffOrdinate T i ≤ b ↔ i < Ncount 0 (min T b) := by
  classical
  rw [← cutoffPrefixCount_eq]
  constructor
  · intro h
    have hsub : Finset.range (i + 1) ⊆
        (Finset.range (Ncount 0 T)).filter (fun k => cutoffOrdinate T k ≤ b) := by
      intro k hk
      have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hki.trans_lt hi),
        (cutoffOrdinate_monotone T hki).trans h⟩
    simpa using Finset.card_le_card hsub
  · intro h
    by_contra! hbad
    have hsub : (Finset.range (Ncount 0 T)).filter (fun k => cutoffOrdinate T k ≤ b)
        ⊆ Finset.range i := by
      intro k hk
      apply Finset.mem_range.mpr
      by_contra! hik
      exact (not_lt_of_ge (Finset.mem_filter.mp hk).2)
        (hbad.trans_le (cutoffOrdinate_monotone T hik))
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_range] at hle
    omega

/-- The successors within the physical width consist of the copies at the
anchor still to its right in label order, plus the open-left window count. -/
theorem cutoff_successor_window_iff {T h : ℝ} {j k : ℕ}
    (hj : j + k < Ncount 0 T) (hh : 0 ≤ h) :
    cutoffOrdinate T (j + k) - cutoffOrdinate T j ≤ h ↔
      k ≤ (Ncount 0 (cutoffOrdinate T j) - (j + 1)) +
        Ncount (cutoffOrdinate T j) (min T (cutoffOrdinate T j + h)) := by
  let τ := cutoffOrdinate T j
  have hj' : j < Ncount 0 T := by omega
  have hτ : 0 < τ ∧ τ ≤ T := cutoffOrdinate_bounds hj'
  have hbefore : j < Ncount 0 τ := by
    have hx := (cutoffOrdinate_le_iff_lt_Ncount (b := τ) hj').mp le_rfl
    simpa [min_eq_right hτ.2] using hx
  have hupper : τ ≤ min T (τ + h) := le_min hτ.2 (by linarith)
  have hsplit : Ncount 0 (min T (τ + h)) = Ncount 0 τ + Ncount τ (min T (τ + h)) :=
    Ncount_add hτ.1.le hupper
  change cutoffOrdinate T (j + k) - τ ≤ h ↔
    k ≤ (Ncount 0 τ - (j + 1)) + Ncount τ (min T (τ + h))
  rw [sub_le_iff_le_add, add_comm h τ, cutoffOrdinate_le_iff_lt_Ncount hj, hsplit]
  omega

/-- Exact joint lower-orthant event for the cumulative gaps of any fixed
block, expressed using actual counts. The genuine anchor range discards the
padded endpoint; the count at the anchor retains any remaining tied labels.
Arias de Reyna and Rodgers, arXiv:2311.13441, Theorem 2(iv), gives the
limiting Palm target for these cumulative gaps. -/
theorem cutoff_gapBlock_anchors_eq_countWindows (T : ℝ) {d : ℕ} (h : Fin d → ℝ)
    (hh : ∀ r, 0 ≤ h r) :
    (Finset.range (Ncount 0 T - d)).filter (fun j => ∀ r : Fin d,
      cutoffOrdinate T (j + (r.val + 1)) - cutoffOrdinate T j ≤ h r) =
    (Finset.range (Ncount 0 T - d)).filter (fun j => ∀ r : Fin d,
      r.val + 1 ≤ (Ncount 0 (cutoffOrdinate T j) - (j + 1)) +
        Ncount (cutoffOrdinate T j) (min T (cutoffOrdinate T j + h r))) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hj
  apply forall_congr'
  intro r
  have hr := r.isLt
  exact cutoff_successor_window_iff (by omega) (hh r)

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate

/-- The first height at which the right-continuous signed Landau count
exceeds a zero-based label, restricted to the observation cutoff. -/
def primeLabelHeight (A T : ℝ) (j : ℕ) : ℝ :=
  sInf {b : ℝ | (j : ℝ) < primePrefix A (min T b)}

theorem primeLabelHeight_eq_cutoffOrdinate {A T : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) {j : ℕ} (hj : j < Ncount 0 T) :
    primeLabelHeight A T j = cutoffOrdinate T j := by
  have hs : {b : ℝ | (j : ℝ) < primePrefix A (min T b)} = Set.Ici (cutoffOrdinate T j) := by
    ext b
    change (j : ℝ) < primePrefix A (min T b) ↔ cutoffOrdinate T j ≤ b
    rw [primePrefix_eq_count hA hbase]
    exact_mod_cast (cutoffOrdinate_le_iff_lt_Ncount (b := b) hj).symm
  rw [primeLabelHeight, hs, csInf_Ici]

/-- The complete signed prime contour selects exactly the genuine anchors of
a cumulative gap block, using only its own prefix on the right. The widths
may depend on the cutoff, and repeated heights retain every occurrence. -/
theorem actual_gapBlock_anchors_eq_primePrefix {A : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (T : ℝ) {d : ℕ} (h : Fin d → ℝ) :
    (Finset.range (Ncount 0 T - d)).filter (fun j => ∀ r : Fin d,
      cutoffOrdinate T (j + (r.val + 1)) - cutoffOrdinate T j ≤ h r) =
    (Finset.range (⌊primePrefix A T⌋₊ - d)).filter (fun j => ∀ r : Fin d,
      ((j + (r.val + 1) : ℕ) : ℝ) < primePrefix A
        (min T (primeLabelHeight A T j + h r))) := by
  classical
  rw [primePrefix_eq_count hA hbase T, Nat.floor_natCast]
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hj
  rw [primeLabelHeight_eq_cutoffOrdinate hA hbase (by omega : j < Ncount 0 T)]
  apply forall_congr'
  intro r
  have hr := r.isLt
  have hlabel : j + (r.val + 1) < Ncount 0 T := by omega
  rw [sub_le_iff_le_add, add_comm (h r), primePrefix_eq_count hA hbase]
  exact_mod_cast cutoffOrdinate_le_iff_lt_Ncount hlabel

/-- At frequency zero the truncation error is independent of the height.
Only the prime series on the right edge is truncated. The other three
contour terms retain their signs and exact values. -/
theorem zeroFrequency_primeRectangle_error {A B : ℝ} (hAB : A ≤ B)
    {X : ℕ} (hX : 2 ≤ X) :
    ‖primeRectangleAmplitude A B 0 - truncatedPrimeRectangle X A B 0‖ ≤
      3 / (Real.pi * X) := by
  let c (k : ℕ) := ZeroOrdinate.mangoldtSquareCoeff (k + (X + 1))
  let f (k : ℕ) := (c k : ℂ) * ZeroOrdinate.finitePhaseKernel A B
    (0 - Real.log ((k + (X + 1) : ℕ) : ℝ))
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hxpos : (0 : ℝ) < X := by linarith
  have hl : 1 / 2 ≤ Real.log X := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
    norm_num at h2
    linarith
  have hlpos : 0 < Real.log X := by linarith
  have hs : Summable c := (summable_nat_add_iff (X + 1)).2 ZeroOrdinate.summable_mangoldtSquareCoeff
  have hb := hs.mul_right (2 / Real.log X)
  have H (k : ℕ) : ‖f k‖ ≤ c k * (2 / Real.log X) := by
    have hk : (X : ℝ) ≤ ((k + (X + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ k + (X + 1))
    have hlog := Real.log_le_log hxpos hk
    have hpos := hlpos.trans_le hlog
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ZeroOrdinate.mangoldtSquareCoeff_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (ZeroOrdinate.mangoldtSquareCoeff_nonneg _)
    have hker := ZeroOrdinate.norm_finitePhaseKernel_le (sub_ne_zero.mpr hpos.ne) A B
    rw [zero_sub, abs_neg, abs_of_pos hpos] at hker
    rw [zero_sub]
    exact hker.trans (div_le_div_of_nonneg_left (by norm_num) hlpos hlog)
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) H hb
  have hsum : ‖∑' k, f k‖ ≤ (1 + Real.log X) / X * (2 / Real.log X) := calc
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, c k * (2 / Real.log X) := hn.tsum_le_tsum H hb
    _ ≤ _ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (ZeroOrdinate.mangoldtSquareCoeff_tail_le hX) (by positivity)
  rw [primeRectangle_sub_truncated hAB, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_zero, zero_div, Real.exp_zero, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  change 1 / (2 * Real.pi) * ‖∑' k, f k‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  calc
    _ = ((1 + Real.log X) / Real.log X) / (Real.pi * X) := by
      field_simp [hxpos.ne', hlpos.ne', Real.pi_pos.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hlpos).mpr (by linarith)) (by positivity)

/-- Half-integer comparison of a finite right-edge prime sum recovers each
inclusive rank test, even if the query height is itself a zero. -/
theorem label_lt_count_iff_truncated_right {A b : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hb : A ≤ b) {X : ℕ} (hX : 2 ≤ X) (k : ℕ) :
    k < Ncount 0 b ↔ ∀ᶠ s in 𝓝[>] b,
      (k : ℝ) + 1 / 2 < (truncatedPrimeRectangle X A s 0).re := by
  have small : 3 / (Real.pi * X) < 1 / 2 := by
    have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hbig : 6 < Real.pi * X := calc
      6 < Real.pi * 2 := by linarith [Real.pi_gt_three]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have he : ∀ᶠ s in 𝓝[>] b,
      |(Ncount 0 b : ℝ) - (truncatedPrimeRectangle X A s 0).re| < 1 / 2 := by
    filter_upwards [eventually_primeRectangle_eq_count_right hA hbase hb, self_mem_nhdsWithin]
      with s hs hsb
    have hAs : A ≤ s := hb.trans (show b < s from hsb).le
    have he := (Complex.abs_re_le_norm (primeRectangleAmplitude A s 0 -
      truncatedPrimeRectangle X A s 0)).trans (zeroFrequency_primeRectangle_error hAs hX)
    simpa only [Complex.sub_re, hs] using he.trans_lt small
  constructor
  · intro hk
    have hs : (k : ℝ) + 1 ≤ (Ncount 0 b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    filter_upwards [he] with s h
    linarith [(abs_lt.mp h).2]
  · intro h
    by_contra! hn
    have hc : (Ncount 0 b : ℝ) ≤ k := by exact_mod_cast hn
    obtain ⟨s, hs, ht⟩ := (he.and h).exists
    linarith [(abs_lt.mp hs).1]

/-- All cumulative-gap inequalities in a genuine block can be read from
half-integer tests of the same finite right-edge prime sum. -/
theorem actual_gapBlock_iff_truncated_right {A T : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) {X : ℕ} (hX : 2 ≤ X) {j d : ℕ}
    (hj : j + d < Ncount 0 T) (h : Fin d → ℝ) (hh : ∀ r, 0 ≤ h r) :
    (∀ r : Fin d, cutoffOrdinate T (j + (r.val + 1)) - cutoffOrdinate T j ≤ h r) ↔
    ∀ r : Fin d, ∀ᶠ s in 𝓝[>] (min T (primeLabelHeight A T j + h r)),
      ((j + (r.val + 1) : ℕ) : ℝ) + 1 / 2 < (truncatedPrimeRectangle X A s 0).re := by
  classical
  have hj' : j < Ncount 0 T := by omega
  have hτ := cutoffOrdinate_bounds hj'
  have hzero : A < cutoffOrdinate T j := by
    by_contra! hz
    obtain ⟨c, hc⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem hj')
    obtain ⟨hzeta, hp, _⟩ := mem_cutoff.mp c.1.property
    have hmem : c.1.val ∈ cutoff A := mem_cutoff.mpr ⟨hzeta, hp, hc.trans_le hz⟩
    simp [hbase] at hmem
  rw [primeLabelHeight_eq_cutoffOrdinate hA hbase hj']
  apply forall_congr'
  intro r
  have hr := r.isLt
  have hlabel : j + (r.val + 1) < Ncount 0 T := by omega
  rw [sub_le_iff_le_add, add_comm (h r), cutoffOrdinate_le_iff_lt_Ncount hlabel]
  apply label_lt_count_iff_truncated_right hA hbase _ hX
  exact le_min (hzero.le.trans hτ.2) (le_trans hzero.le (le_add_of_nonneg_right (hh r)))

end RiemannResearch.Analysis.PrimeCountingWindow
