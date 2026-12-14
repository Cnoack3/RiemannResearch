import RiemannResearch.RH.ParetoProjectedTailUniform
import RiemannResearch.RH.ParetoProjectedTailDrop
import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoOrdinateCosineCompleteness
import RiemannResearch.RH.ParetoCompactHead
import RiemannResearch.RH.ParetoGibbsTailBasis
import RiemannResearch.RH.ParetoWeights
import RiemannResearch.RH.ExactHeadResidualTail
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.Analysis.ProjectionTailSummability
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations
import RiemannResearch.RH.MobiusCoefficientStabilization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar optimization of the first-site block criterion

Source: user-provided argument, 14 December 2026, for extracting a single
interval and constructing a singleton block. No rate of convergence of
the finite residual energies is assumed in the finite inequalities.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis.ProjectionTailSummability

def firstSiteWindow (k N : ℕ) : ℝ :=
  8 * ((k + 1 : ℕ) : ℝ) ^ 3 / ((N : ℝ) + 1)

def firstSiteDrop (k r : ℕ) : ℝ :=
  ‖finiteSiteResidual k‖ ^ 2 - ‖finiteSiteResidual r‖ ^ 2

def firstSiteIntervalCost (k r N : ℕ) : ℝ :=
  (Real.sqrt (firstSiteWindow k N) + Real.sqrt (firstSiteDrop k r)) ^ 2

def firstSiteProduct (k r N : ℕ) : ℝ :=
  firstSiteIntervalCost k r N * ‖firstSiteMobiusError N‖ ^ 2

/-- The exact hypothesis at one tolerance in `rh_of_weighted_first_site_blocks`. -/
def FirstSiteBlockAt (ε : ℝ) : Prop :=
  ∃ (k r N : ℕ → ℕ) (w : ℕ → ℝ) (J : ℕ),
    RankIntervals k r ∧ (∀ j < J, 0 < N j) ∧ (∀ j < J, 2 * N j + 1 ≤ r j) ∧
    (∀ j < J, 0 ≤ w j ∧ w j * ‖firstSiteMobiusError (N j)‖ ^ 2 ≤ 1) ∧
    firstSiteBlockCost k N J < ε * (∑ j ∈ Finset.range J, w j)

def FirstSiteScalarAt (ε : ℝ) : Prop :=
  ∃ N > 0, ∃ r ≥ 2 * N + 1, ∃ k ≤ r, firstSiteProduct k r N < ε

theorem firstSiteDrop_nonneg {k r : ℕ} (h : k ≤ r) : 0 ≤ firstSiteDrop k r := by
  have hd : ‖finiteSiteResidual k‖ ^ 2 = ‖finiteSiteResidual r‖ ^ 2 +
      ‖finiteSiteResidual k - finiteSiteResidual r‖ ^ 2 :=
    rankResidual_drop h (paretoPointHilbert 0)
  unfold firstSiteDrop
  linarith only [hd, sq_nonneg ‖finiteSiteResidual k - finiteSiteResidual r‖]

/-- Gaps between intervals account for the entire unused drop. -/
theorem firstSiteDrop_split {k r : ℕ → ℕ} (J : ℕ) :
    (∑ j ∈ Finset.range J, firstSiteDrop (k j) (r j)) +
      (∑ j ∈ Finset.range J, firstSiteDrop (r j) (k (j + 1))) =
        firstSiteDrop (k 0) (k J) := by
  induction J with
  | zero => simp [firstSiteDrop]
  | succ J ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_add_add_comm, ih]
    unfold firstSiteDrop
    ring

/-- Cauchy–Schwarz costs nothing on a single interval. -/
theorem firstSiteIntervalCost_sum_le {k r : ℕ → ℕ} (h : RankIntervals k r)
    (N : ℕ → ℕ) (J : ℕ) :
    (∑ j ∈ Finset.range J, firstSiteIntervalCost (k j) (r j) (N j)) ≤
      firstSiteBlockCost k N J := by
  have hd : (∑ j ∈ Finset.range J, firstSiteDrop (k j) (r j)) ≤
      firstSiteDrop (k 0) (k J) := by
    rw [← firstSiteDrop_split (r := r)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => firstSiteDrop_nonneg (h j).2)
  refine (sum_sq_add_le (Finset.range J) (fun j => Real.sqrt (firstSiteWindow (k j) (N j)))
    (fun j => Real.sqrt (firstSiteDrop (k j) (r j)))).trans ?_
  change _ ≤ (Real.sqrt (∑ j ∈ Finset.range J, firstSiteWindow (k j) (N j)) +
    Real.sqrt (firstSiteDrop (k 0) (k J))) ^ 2
  refine pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)) 2
  · apply Finset.sum_le_sum
    intro j _
    exact (Real.sq_sqrt (show 0 ≤ firstSiteWindow (k j) (N j) by
      unfold firstSiteWindow; positivity)).le
  · refine le_trans ?_ hd
    apply Finset.sum_le_sum
    intro j _
    exact (Real.sq_sqrt (firstSiteDrop_nonneg (h j).1)).le

/-- The strictly successful interval comes from the given block. -/
theorem firstSiteProduct_extract {k r N : ℕ → ℕ} (h : RankIntervals k r)
    (J : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j < J, w j * ‖firstSiteMobiusError (N j)‖ ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε)
    (hlt : firstSiteBlockCost k N J < ε * (∑ j ∈ Finset.range J, w j)) :
    ∃ j < J, firstSiteIntervalCost (k j) (r j) (N j) < ε * w j ∧
      firstSiteProduct (k j) (r j) (N j) < ε := by
  have he : ∃ j < J, firstSiteIntervalCost (k j) (r j) (N j) < ε * w j := by
    by_contra! hf
    apply hlt.not_ge
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)).trans
      (firstSiteIntervalCost_sum_le h N J)
  obtain ⟨j, hj, hcost⟩ := he
  refine ⟨j, hj, hcost, ?_⟩
  unfold firstSiteProduct
  rcases (sq_nonneg ‖firstSiteMobiusError (N j)‖).eq_or_lt with hz | hp
  · rwa [← hz, mul_zero]
  · refine (mul_lt_mul_of_pos_right hcost hp).trans_le ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hε.le (hw j hj)

/-- Exact threshold equivalence, including zero error energy. The singleton
uses the later rank at every subsequent endpoint so that there is no gap. -/
theorem weighted_first_site_iff_scalar {ε : ℝ} (hε : 0 < ε) :
    FirstSiteBlockAt ε ↔ FirstSiteScalarAt ε := by
  constructor
  · rintro ⟨k, r, N, w, J, h, hN, hr, hw, hlt⟩
    obtain ⟨j, hj, _, hp⟩ := firstSiteProduct_extract h J w (fun i hi => (hw i hi).2) hε hlt
    exact ⟨N j, hN j hj, r j, hr j hj, k j, (h j).1, hp⟩
  · rintro ⟨N, hN, r, hr, k, hk, hp⟩
    have he : ∃ w : ℝ, 0 ≤ w ∧ w * ‖firstSiteMobiusError N‖ ^ 2 ≤ 1 ∧
        firstSiteIntervalCost k r N < ε * w := by
      unfold firstSiteProduct at hp
      rcases (sq_nonneg ‖firstSiteMobiusError N‖).eq_or_lt with hz | hpos
      · refine ⟨(firstSiteIntervalCost k r N + 1) / ε, ?_, ?_, ?_⟩
        · unfold firstSiteIntervalCost
          positivity
        · rw [← hz, mul_zero]
          exact zero_le_one
        · rw [mul_div_cancel₀ _ hε.ne']
          exact lt_add_one _
      · refine ⟨1 / ‖firstSiteMobiusError N‖ ^ 2, by positivity, ?_, ?_⟩
        · rw [div_mul_cancel₀ _ hpos.ne']
        · rw [← mul_div_assoc, mul_one]
          exact (lt_div_iff₀ hpos).mpr hp
    obtain ⟨w, hw, hcap, hs⟩ := he
    refine ⟨(fun j => if j = 0 then k else r), (fun _ => r), (fun _ => N),
      (fun _ => w), 1, ?_, fun _ _ => hN, fun _ _ => hr, fun _ _ => ⟨hw, hcap⟩, ?_⟩
    · intro j
      cases j <;> simp [hk]
    · simpa [firstSiteBlockCost, firstSiteIntervalCost, firstSiteWindow, firstSiteDrop] using hs

/-- The numerical right hand side of `first_site_two_rank`. -/
def firstSiteTwoRankCost (k r N : ℕ) : ℝ :=
  2 * firstSiteDrop k r * ‖firstSiteMobiusError N‖ ^ 2 +
    16 * ((k + 1 : ℕ) : ℝ) ^ 3 * firstSiteLoadBound N ^ 2

theorem firstSiteWindow_mul (k N : ℕ) :
    firstSiteWindow k N * ‖firstSiteMobiusError N‖ ^ 2 =
      8 * ((k + 1 : ℕ) : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 := by
  rw [firstSiteWindow, firstSiteLoadBound, Real.sq_sqrt (by positivity)]
  ring

/-- The full saving over the doubled estimate is a square. -/
theorem firstSiteTwoRankCost_eq {k r : ℕ} (h : k ≤ r) (N : ℕ) :
    firstSiteTwoRankCost k r N = firstSiteProduct k r N +
      (Real.sqrt (firstSiteWindow k N) - Real.sqrt (firstSiteDrop k r)) ^ 2 *
        ‖firstSiteMobiusError N‖ ^ 2 := by
  have ha : 0 ≤ firstSiteWindow k N := by unfold firstSiteWindow; positivity
  rw [firstSiteTwoRankCost, firstSiteProduct, firstSiteIntervalCost, ← add_mul,
    show ∀ x y : ℝ, (x+y) ^ 2 + (x-y) ^ 2 = 2*y ^ 2 + 2*x ^ 2 by intros; ring,
    Real.sq_sqrt ha, Real.sq_sqrt (firstSiteDrop_nonneg h)]
  linarith only [firstSiteWindow_mul k N]

theorem firstSiteProduct_comparison {k r : ℕ} (h : k ≤ r) (N : ℕ) :
    firstSiteProduct k r N ≤ firstSiteTwoRankCost k r N ∧
    firstSiteTwoRankCost k r N ≤ 2 * firstSiteProduct k r N := by
  rw [firstSiteTwoRankCost_eq h]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [two_mul]
  apply add_le_add le_rfl
  unfold firstSiteProduct firstSiteIntervalCost
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_nonneg (Real.sqrt_nonneg (firstSiteWindow k N))
    (Real.sqrt_nonneg (firstSiteDrop k r))]

theorem firstSiteWindow_mul_tendsto (k : ℕ) :
    Tendsto (fun N => firstSiteWindow k N * ‖firstSiteMobiusError N‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [firstSiteWindow_mul]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    (firstSiteLoadBound_tendsto.pow 2).const_mul (8 * ((k + 1 : ℕ) : ℝ) ^ 3)

/-- At a fixed cutoff it suffices to take the smallest admissible later rank. -/
theorem firstSiteProduct_min_rank {k r N : ℕ} (h : k ≤ r) (hr : 2 * N + 1 ≤ r) :
    firstSiteProduct (min k (2 * N + 1)) (2 * N + 1) N ≤ firstSiteProduct k r N := by
  unfold firstSiteProduct firstSiteIntervalCost
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    unfold firstSiteWindow
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right (min_le_left k (2 * N + 1)) 1
  · apply Real.sqrt_le_sqrt
    rcases le_total k (2 * N + 1) with h₁ | h₁
    · rw [min_eq_left h₁]
      have hd := firstSiteDrop_nonneg hr
      unfold firstSiteDrop at *
      linarith only [hd]
    · rw [min_eq_right h₁]
      simpa only [firstSiteDrop, sub_self] using firstSiteDrop_nonneg h

/-- No cofinality assumption is needed. If an error vanishes, freeze the
earlier rank where its residual vanishes and let the cutoff grow. -/
theorem firstSiteScalar_cofinal (hs : ∀ ε : ℝ, 0 < ε → FirstSiteScalarAt ε)
    (M : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ N ≥ M, 0 < N ∧ ∃ k ≤ 2 * N + 1,
      firstSiteProduct k (2 * N + 1) N < ε := by
  induction M with
  | zero =>
    intro ε hε
    obtain ⟨N, hN, r, hr, k, hk, hlt⟩ := hs ε hε
    exact ⟨N, Nat.zero_le _, hN, min k (2 * N + 1), min_le_right _ _,
      (firstSiteProduct_min_rank hk hr).trans_lt hlt⟩
  | succ M ih =>
    intro ε hε
    by_cases hz : firstSiteMobiusError M = 0
    · have he := residual_mobius_error (N := M) (r := 2*M + 1) le_rfl
      rw [hz, map_zero] at he
      obtain ⟨N, hN, ht⟩ := ((eventually_ge_atTop (M + 1)).and
        ((firstSiteWindow_mul_tendsto (2*M + 1)).eventually_lt_const hε)).exists
      refine ⟨N, hN, by omega, 2*M + 1, by omega, ?_⟩
      have hb : firstSiteDrop (2*M + 1) (2 * N + 1) ≤ 0 := by
        rw [firstSiteDrop, ← he, norm_zero]
        linarith only [sq_nonneg ‖finiteSiteResidual (2 * N + 1)‖]
      rw [firstSiteProduct, firstSiteIntervalCost, Real.sqrt_eq_zero_of_nonpos hb, add_zero,
        Real.sq_sqrt (by unfold firstSiteWindow; positivity)]
      exact ht
    · have hf : 0 < firstSiteWindow 0 M * ‖firstSiteMobiusError M‖ ^ 2 :=
        mul_pos (by unfold firstSiteWindow; positivity) (pow_pos (norm_pos_iff.mpr hz) _)
      obtain ⟨N, hN, hp, k, hk, ht⟩ := ih _ (lt_min hε hf)
      obtain ⟨ht', ht''⟩ := lt_min_iff.mp ht
      refine ⟨N, ?_, hp, k, hk, ht'⟩
      by_contra! hsmall
      have hEq : N = M := by omega
      subst N
      apply ht''.not_ge
      unfold firstSiteProduct firstSiteIntervalCost
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ firstSiteWindow k M := by
          unfold firstSiteWindow
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast Nat.add_le_add_right (Nat.zero_le k) 1
        _ = (Real.sqrt (firstSiteWindow k M)) ^ 2 :=
          (Real.sq_sqrt (by unfold firstSiteWindow; positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)) 2

/-- The hypothesis of `rh_of_cofinal_two_rank` and the entire weighted
block hypothesis have the same qualitative strength. -/
theorem weighted_first_site_iff_cofinal_two_rank :
    (∀ ε : ℝ, 0 < ε → FirstSiteBlockAt ε) ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M, ∃ r ≥ 2 * N + 1, ∃ k ≤ r,
        firstSiteTwoRankCost k r N < ε := by
  constructor
  · intro h ε hε M
    have hs : ∀ t : ℝ, 0 < t → FirstSiteScalarAt t :=
      fun t ht => (weighted_first_site_iff_scalar ht).mp (h t ht)
    obtain ⟨N, hN, _, k, hk, hlt⟩ := firstSiteScalar_cofinal hs M (ε/2) (by positivity)
    exact ⟨N, hN, 2 * N + 1, le_rfl, k, hk, (firstSiteProduct_comparison hk N).2.trans_lt
      (by linarith only [hlt])⟩
  · intro h ε hε
    obtain ⟨N, hN, r, hr, k, hk, hlt⟩ := h ε hε 1
    exact (weighted_first_site_iff_scalar hε).mpr
      ⟨N, hN, r, hr, k, hk, (firstSiteProduct_comparison hk N).1.trans_lt hlt⟩

/-- The centered vector from the determinant, without division. -/
def firstSiteCenter (k r : ℕ) : ThresholdHilbert :=
  ‖finiteSiteResidual k‖ ^ 2 • finiteSiteResidual r -
    ‖finiteSiteResidual r‖ ^ 2 • finiteSiteResidual k

/-- The full remainder, including the head, at every physical cutoff. -/
theorem firstSiteCenter_split {k r : ℕ} (h : k ≤ r) (N : ℕ) :
    ‖hilbertTailShift (firstSiteCenter k r) N‖ ^ 2 + ‖compactHead N (firstSiteCenter k r)‖ ^ 2 =
      ‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2 * firstSiteDrop k r :=
  projected_tail_determinant h (paretoPointHilbert 0) N

/-- Determinant bound in the scale d_k². The subtracted head is kept
inside the square root. -/
def firstSiteCenteredCost (k r N : ℕ) : ℝ :=
  (‖finiteSiteResidual r‖ ^ 2 * Real.sqrt (firstSiteWindow k N) +
    Real.sqrt (‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2 * firstSiteDrop k r -
      ‖compactHead N (firstSiteCenter k r)‖ ^ 2)) ^ 2 * ‖firstSiteMobiusError N‖ ^ 2

theorem firstSiteCenteredCost_bound {k r N : ℕ} (h : k ≤ r) (hN : 0 < N) :
    (‖finiteSiteResidual k‖ ^ 2) ^ 2 *
        (‖hilbertTailShift (finiteSiteResidual r) N‖ ^ 2 * ‖firstSiteMobiusError N‖ ^ 2) ≤
      firstSiteCenteredCost k r N := by
  let e := paretoPointHilbert 0
  have he : ‖e‖ ^ 2 = 1/2 := by
    unfold e
    rw [← real_inner_self_eq_norm_sq, inner_paretoPoint]
    norm_num [paretoWeight]
  have hu : ‖hilbertTailShift (finiteSiteResidual k) N‖ ≤ Real.sqrt (firstSiteWindow k N) := by
    have hp := earlier_tail_sq_le N k e
    rw [he] at hp
    rw [first_site_tail_eq hN, norm_neg]
    apply (Real.le_sqrt (norm_nonneg _) (by unfold firstSiteWindow; positivity)).mpr
    apply hp.trans_eq
    unfold firstSiteWindow
    ring
  rw [firstSiteCenteredCost, ← mul_assoc, ← mul_pow,
    ← firstSiteCenter_split h N, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have hz : ‖finiteSiteResidual k‖ ^ 2 • hilbertTailShift (finiteSiteResidual r) N =
      ‖finiteSiteResidual r‖ ^ 2 • hilbertTailShift (finiteSiteResidual k) N +
        hilbertTailShift (firstSiteCenter k r) N := by
    rw [firstSiteCenter, shift_sub, shift_smul, shift_smul]
    abel
  have ht := (congrArg norm hz).le.trans (norm_add_le _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) le_rfl)

/-- The centered cost improves the scalar bound by at least a factor
d_r / d_k when d_k is positive. This formulation also covers d_k = 0. -/
theorem firstSiteCenteredCost_le {k r : ℕ} (h : k ≤ r) (N : ℕ) :
    firstSiteCenteredCost k r N ≤
      ‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2 * firstSiteProduct k r N := by
  have hd : ‖finiteSiteResidual r‖ ^ 2 ≤ ‖finiteSiteResidual k‖ ^ 2 :=
    sub_nonneg.mp (firstSiteDrop_nonneg h)
  have hm : ‖finiteSiteResidual r‖ ^ 2 ≤
      Real.sqrt (‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2) := by
    apply (Real.le_sqrt (sq_nonneg _) (by positivity)).mpr
    rw [sq (‖finiteSiteResidual r‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  unfold firstSiteCenteredCost firstSiteProduct firstSiteIntervalCost
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (Real.sqrt (‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2) *
        (Real.sqrt (firstSiteWindow k N) + Real.sqrt (firstSiteDrop k r))) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)) ?_
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Unconditional lower obstruction for each interval, with d_k d_r in
place of d_r². The input to the RH implication is still open. -/
theorem firstSiteProduct_lower {k r N : ℕ} (h : k ≤ r) (hN : 0 < N)
    (hr : 2 * N + 1 ≤ r) :
    ‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2 ≤ firstSiteProduct k r N := by
  let D := ‖finiteSiteResidual k‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  rcases hD.eq_or_lt with hz | hp
  · change D ≤ _
    rw [← hz]
    unfold firstSiteProduct firstSiteIntervalCost
    positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (‖finiteSiteResidual k‖ ^ 2) ^ 2 * ‖finiteSiteResidual r‖ ^ 4 := by unfold D; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (first_site_tail_product hr) (sq_nonneg _)).trans
      ((firstSiteCenteredCost_bound h hN).trans (firstSiteCenteredCost_le h N))

/-- Direct comparison on the left hand side of `first_site_two_rank`.
The middle inequality is tighter if the two residual energies differ. -/
theorem first_site_two_rank_sharp {k r N : ℕ} (h : k ≤ r) (hN : 0 < N) :
    let X := ‖hilbertTailShift (finiteSiteResidual r) N‖ ^ 2 * ‖firstSiteMobiusError N‖ ^ 2
    X ≤ firstSiteProduct k r N ∧
      ‖finiteSiteResidual k‖ ^ 2 * X ≤ ‖finiteSiteResidual r‖ ^ 2 * firstSiteProduct k r N := by
  let X := ‖hilbertTailShift (finiteSiteResidual r) N‖ ^ 2 * ‖firstSiteMobiusError N‖ ^ 2
  have hd : ‖finiteSiteResidual r‖ ^ 2 ≤ ‖finiteSiteResidual k‖ ^ 2 :=
    sub_nonneg.mp (firstSiteDrop_nonneg h)
  have hp : 0 ≤ firstSiteProduct k r N := by
    unfold firstSiteProduct firstSiteIntervalCost
    positivity
  rcases (sq_nonneg ‖finiteSiteResidual k‖).eq_or_lt with hz | hk
  · have hr := hd.trans_eq hz.symm
    have ht := (pow_le_pow_left₀ (norm_nonneg _) (shift_norm_le N (finiteSiteResidual r)) 2).trans hr
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)).trans hp, by
      rw [← hz, zero_mul]
      exact mul_nonneg (sq_nonneg _) hp⟩
  have hu : ‖finiteSiteResidual k‖ ^ 2 * X ≤ ‖finiteSiteResidual r‖ ^ 2 * firstSiteProduct k r N := by
    apply (mul_le_mul_iff_right₀ hk).mp
    rw [← mul_assoc, ← sq]
    conv_rhs => rw [← mul_assoc]
    exact (firstSiteCenteredCost_bound h hN).trans (firstSiteCenteredCost_le h N)
  exact ⟨(mul_le_mul_iff_right₀ hk).mp (hu.trans (mul_le_mul_of_nonneg_right hd hp)), hu⟩

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.weighted_first_site_iff_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_first_site_iff_scalar

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.weighted_first_site_iff_cofinal_two_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_first_site_iff_cofinal_two_rank

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteTwoRankCost_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteTwoRankCost_eq

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.first_site_two_rank_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_site_two_rank_sharp

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteProduct_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteProduct_lower

end RiemannResearch.RH.Pareto.OrdinateCosine
