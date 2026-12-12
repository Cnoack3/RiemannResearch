import RiemannResearch.Analysis.OccupiedWindowSignComparison

/-!
# Isolated occurrences give a quantitative one-sided sign bound

The two-neighbor isolation criterion is motivated by Y. Lamzouri,
https://arxiv.org/abs/2610.26841, Theorem 1.1. Here only ranks inside
the block are tested. The analytic lower proportion is an external
input on paper. The finite transfer below holds at every depth.
-/

noncomputable section
open MeasureTheory Set Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap SineParity

open Classical in
def isolatedRanks (T q : ℝ) : Finset ℕ :=
  (roots T 0).filter fun i =>
    ∀ j ∈ roots T 0, j ≠ i → q / unfoldingScale T ≤ |ordinate j - ordinate i|

private theorem single_detect {T h t : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (he : population T h t = 1) (n : ℕ) : 1 ≤ grid n T h t := by
  induction n generalizing h t with
  | zero => norm_num [grid, he, parityPulse]
  | succ n ih =>
    have hu := div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)
    rw [population_split T t hh] at he
    obtain ⟨a,ha⟩ := population_nat ht (h/2) t
    obtain ⟨b,hb⟩ := population_nat ht (h/2) (t+h/2)
    rw [ha,hb] at he
    have hsum : a+b = 1 := by exact_mod_cast he
    rw [grid]
    rcases (show a = 1 ∨ b = 1 by omega) with e|e
    · exact le_max_of_le_left (ih hu (ha.trans (by simp [e])))
    · exact le_max_of_le_right (ih hu (hb.trans (by simp [e])))

private theorem isolated_detect {T q : ℝ} (ht : 1 < T) (hq : 0 < q)
    (n : ℕ) (t : ℝ) :
    ∑ j ∈ isolatedRanks T q, (Ico (ordinate j - q / unfoldingScale T) (ordinate j)).indicator
      (fun _ => (1:ℝ)) t ≤ grid n T (q / unfoldingScale T) t := by
  classical
  have ht' := (zero_lt_one.trans ht).le
  let h := q / unfoldingScale T
  have hh : 0 ≤ h := (div_pos hq (DyadicAnchoredSinePairs.scale_pos ht)).le
  let f (i : ℕ) := (Ico (ordinate i - h) (ordinate i)).indicator (fun _ => (1:ℝ)) t
  change ∑ i ∈ isolatedRanks T q, f i ≤ grid n T h t
  by_cases hx : ∃ i ∈ isolatedRanks T q, t ∈ Ico (ordinate i - h) (ordinate i)
  · obtain ⟨i,hi,hi'⟩ := hx
    obtain ⟨hr,hsep⟩ := Finset.mem_filter.mp hi
    have he (j : ℕ) (hj : j ∈ roots T 0) (hne : j ≠ i) : f j = 0 := by
      refine indicator_of_notMem (fun hmem => ?_) _
      have hs : h ≤ |ordinate j - ordinate i| := hsep j hj hne
      have hlt : |ordinate j - ordinate i| < h := by
        rcases hi' with ⟨ha,hb⟩
        rcases hmem with ⟨hc,hd⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hlt.not_ge hs
    have hone : f i = 1 := indicator_of_mem hi' _
    have htot := contour_hinge zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht' h t 0
    simp only [Nat.cast_zero, sub_zero, Nat.add_zero] at htot
    change max (population T h t) 0 = ∑ j ∈ roots T 0, f j at htot
    rw [Finset.sum_eq_single_of_mem i hr he, hone] at htot
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj => he j (Finset.mem_filter.mp hj).1), hone]
    exact single_detect ht' hh ((max_eq_left ((hit_bounds ht' h t).1.trans
      (hit_bounds ht' h t).2)).symm.trans htot) n
  · push Not at hx
    rw [Finset.sum_eq_zero (fun i hi => show f i = 0 from indicator_of_notMem (hx i hi) _)]
    exact (grid_bounds n ht' hh t).1

/-- Each isolated occurrence contributes exactly one full interval of starts.
These contributions are disjoint and every one is detected. -/
theorem parityMass_isolated {T q : ℝ} (ht : 1 < T) (hq : 0 < q) (n : ℕ) :
    q * ((isolatedRanks T q).card : ℝ) / (Ncount T (2*T) : ℝ) ≤ parityMass T q n := by
  classical
  let h := q / unfoldingScale T
  let f (i : ℕ) := (Ico (ordinate i - h) (ordinate i)).indicator (fun _ => (1:ℝ))
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have hh : 0 < h := div_pos hq hs
  have hi (i : ℕ) (_ : i ∈ isolatedRanks T q) : Integrable (f i) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have he (i : ℕ) : (∫ t, f i t) = h := by
    unfold f
    rw [integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico, smul_eq_mul, mul_one, sub_sub_cancel, max_eq_left hh.le]
  have hg : Integrable (grid n T h) := by
    have ht' := (zero_lt_one.trans ht).le
    have hp : 0 ≤ h / (2:ℝ)^n := by positivity
    have e (t : ℝ) := grid_eq_signGrid ht' hp n t
    simp_rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0), signGrid_expand] at e
    rw [funext e]
    exact (integrable_finsetSum _ fun A ha =>
      integrable_jointSign_defect ht' hp (n := n) (Finset.mem_powerset.mp ha)).div_const _
  have hv := integral_mono (integrable_finsetSum _ hi) hg (fun t => isolated_detect ht hq n t)
  rw [integral_finsetSum _ hi] at hv
  simp only [he, Finset.sum_const, nsmul_eq_mul] at hv
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hs.le)
  unfold h
  field_simp
  exact le_rfl

theorem signError_isolated {T q : ℝ} (ht : 1 < T) (hq : 0 < q) (n : ℕ) :
    signError T q n ≤ gridMass (2^n) (q/2^n) -
      q * ((isolatedRanks T q).card : ℝ) / (Ncount T (2*T) : ℝ) := by
  rw [signError_eq ht hq.le]
  exact sub_le_sub_left (parityMass_isolated ht hq n) _

/-- info: 'RiemannResearch.Analysis.FixedRankContour.signError_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signError_isolated

end RiemannResearch.Analysis.FixedRankContour
