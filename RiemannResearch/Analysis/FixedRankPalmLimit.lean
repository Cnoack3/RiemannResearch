import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.SinePalmRankCDF
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-sided signed window comparisons imply all scalar spacing limits

The open input is LowerAt at positive rational widths. Rank zero fixes the
normalization. The model tail goes to zero by a factorial estimate and the
actual tail is nonnegative. Convex secants recover the distribution, and
the zero-threshold secant removes ties. No factorial-moment comparison
of actual zeros is required.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour

open ActualZeroOrdinate SinePalmGapBlockSieve

/-- Primitive of the scalar rank CDF, with the harmless extension by zero
to negative arguments. Its derivative at zero is zero. -/
def model (d : ℕ) (q : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..q, rankCDF d (max x 0)

theorem model_deriv (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (model d) (rankCDF d q) q := by
  have hc : Continuous (fun x : ℝ => rankCDF d (max x 0)) :=
    (rankCDF_continuousOn d).comp_continuous (by fun_prop) (fun x => le_max_right x 0)
  have he := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 q) (hc.stronglyMeasurableAtFilter _ _)
      (hc.continuousAt (x := q))
  rw [max_eq_left hq] at he
  exact he

/-- The comparison is scalar in each fixed rank; no joint law is postulated. -/
def Comparison (A : ℝ) (d : ℕ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → Tendsto (fun T => potential A T (d + 1) q) atTop (𝓝 (model d q))

private theorem secant_limit {A : ℝ} {d : ℕ} (h : Comparison A d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun T => (potential A T (d + 1) b - potential A T (d + 1) a) / (b-a))
      atTop (𝓝 ((model d b - model d a) / (b-a))) :=
  ((h b hb).sub (h a ha)).div_const _

theorem inclusive_limit {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {d : ℕ} (h : Comparison A d) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => inclusive T (d + 1) q) atTop (𝓝 (rankCDF d q)) := by
  have hd := (model_deriv d hq).tendsto_slope
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases hq.eq_or_lt with hq | hq
    · subst q
      rw [rankCDF_zero] at ha
      exact Eventually.of_forall fun T => ha.trans_le
        (div_nonneg (Finset.sum_nonneg fun j _ => by split <;> norm_num) (Nat.cast_nonneg _))
    have hl := (hd.mono_left (nhdsLT_le_nhdsNE q)).eventually_const_lt ha
    obtain ⟨b,hbq,hb0,hba⟩ := ((show ∀ᶠ b in 𝓝[<] q, b < q from self_mem_nhdsWithin).and
      (((eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds).and hl)).exists
    have hsl : a < (model d q - model d b) / (q-b) := by
      rwa [slope_comm, slope_def_field] at hba
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (secant_limit h hb0.le hq.le).eventually_const_lt hsl] with T ht hT
    exact hT.trans_le (contour_secant hA hb ht _ hbq).2
  · intro b hb'
    have hr := (hd.mono_left (nhdsGT_le_nhdsNE q)).eventually_lt_const hb'
    obtain ⟨c,hqc,hcb⟩ := ((show ∀ᶠ c in 𝓝[>] q, q < c from self_mem_nhdsWithin).and hr).exists
    have hsl : (model d c - model d q) / (c-q) < b := by
      rwa [slope_def_field] at hcb
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (secant_limit h hq (hq.trans (le_of_lt hqc))).eventually_lt_const hsl] with T ht hT
    exact lt_of_le_of_lt (contour_secant hA hb ht _ hqc).1 hT

/-- No simplicity or tie assumption is required; the zero slope at the
origin discharges the entire tied-rank correction. -/
theorem positive_limit {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {d : ℕ} (h : Comparison A d) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => positive T (d + 1) q) atTop (𝓝 (rankCDF d q)) := by
  have hz := inclusive_limit hA hb h (q := 0) le_rfl
  rw [rankCDF_zero] at hz
  have he := (inclusive_limit hA hb h hq).sub hz
  rw [sub_zero] at he
  exact he.congr' (Eventually.of_forall fun T => (positive_eq T _ hq).symm)

/-- Include strike zero so that the total count is fixed by normalization. -/
def target : ℕ → ℝ → ℝ
  | 0 => id
  | d + 1 => model d

theorem target_tail {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun k => target k q) atTop (𝓝 0) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp q).summable.tendsto_atTop_zero
  have ht := (hs.mul_const (Real.exp q)).mul_const q
  rw [zero_mul, zero_mul] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) ((tendsto_add_atTop_iff_nat 1).mpr ht)
  change ‖∫ x in (0 : ℝ)..q, rankCDF n (max x 0)‖ ≤
    (q^(n + 1) / ((n + 1).factorial : ℝ) * Real.exp q) * q
  have hu : ∀ x ∈ Set.uIoc (0 : ℝ) q, ‖rankCDF n (max x 0)‖ ≤
      q^(n + 1) / ((n + 1).factorial : ℝ) * Real.exp q := by
    intro x hx
    rw [Set.uIoc_of_le hq] at hx
    rw [max_eq_left hx.1.le, Real.norm_eq_abs]
    exact (rankCDF_factorial n hx.1.le).trans (mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2 _) (Nat.cast_nonneg _))
      (Real.exp_le_exp.mpr hx.2) (Real.exp_pos _).le (by positivity))
  simpa [abs_of_nonneg hq] using intervalIntegral.norm_integral_le_of_norm_le_const hu

/-- The missing lower estimate. A difference of consecutive stop-loss
strikes integrates the bounded indicator that the window has at least j + 1
occurrences. It requires neither factorial moments nor a zero-free strip. -/
def LowerAt (A q : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    target j q - target (j + 1) q - ε ≤ potential A T j q - potential A T (j + 1) q

private theorem propagate {A q : ℝ} (h : LowerAt A q) {i j : ℕ} (hij : i ≤ j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      potential A T j q - target j q ≤ potential A T i q - target i q + ε := by
  induction j, hij using Nat.le_induction with
  | base =>
    intro ε hε
    exact Eventually.of_forall fun T => le_add_of_nonneg_right hε.le
  | succ j _ ih =>
    intro ε hε
    filter_upwards [ih _ (half_pos hε), h j _ (half_pos hε)] with T h₁ h₂
    linarith

/-- Conservation at rank zero and the factorial Palm bound turn one-sided
comparisons into equalities at every rank, with no actual high-moment bound. -/
theorem potential_limit_of_lower {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 ≤ q) (h : LowerAt A q) (k : ℕ) :
    Tendsto (fun T => potential A T k q) atTop (𝓝 (target k q)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨j,hjk,hj⟩ := ((eventually_ge_atTop k).and
      ((target_tail hq).eventually_lt_const (half_pos (sub_pos.mpr ha)))).exists
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      propagate h hjk _ (half_pos (sub_pos.mpr ha))] with T ht hp
    linarith [potential_nonneg A T j q ht]
  · intro b hb'
    filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos,
      propagate h (Nat.zero_le k) _ (half_pos (sub_pos.mpr hb'))] with T ht hm hp
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
    rw [potential_zeroStrike hA hb ht hm hq, show target 0 q = q from rfl] at hp
    linarith
/-- Only countably many one-sided tests are needed. -/
theorem comparison_of_rational_lower {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (h : ∀ q : ℚ, 0 < q → LowerAt A q) (d : ℕ) : Comparison A d := by
  have hr (q : ℚ) (hq : 0 < (q : ℝ)) :
      Tendsto (fun T => potential A T (d + 1) q) atTop (𝓝 (model d q)) :=
    potential_limit_of_lower hA hb hq.le (h q (by exact_mod_cast hq)) _
  intro q hq
  have hc := (model_deriv d hq).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases hq.eq_or_lt with hq | hq
    · subst q
      simp [model] at ha
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
      exact ha.trans_le (potential_nonneg _ _ _ _ ht)
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (eventually_gt_nhds ha))
    obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (show max 0 (q-δ) < q from
      max_lt hq (sub_lt_self q hδ))
    obtain ⟨hb0,hbδ⟩ := max_lt_iff.mp hb₁
    have hm : a < model d b := hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [eventually_gt_atTop (1 : ℝ), (hr b hb0).eventually_const_lt hm] with T ht hT
    exact hT.trans_le (potential_mono hA hb ht _ hb₂.le)
  · intro b hb'
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (eventually_lt_nhds hb'))
    obtain ⟨c,hc₁,hc₂⟩ := exists_rat_btwn (show q < q+δ by linarith)
    have hm : model d c < b := hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [eventually_gt_atTop (1 : ℝ), (hr c (hq.trans_lt hc₁)).eventually_lt_const hm]
      with T ht hT
    exact lt_of_le_of_lt (potential_mono hA hb ht _ hc₁.le) hT

/-- Reduction for all fixed ranks on actual zeros using the A = 1 contour. -/
theorem fixed_rank_of_rational_lower (h : ∀ q : ℚ, 0 < q → LowerAt 1 q)
    (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => positive T (d + 1) q) atTop (𝓝 (rankCDF d q)) :=
  positive_limit zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
    (comparison_of_rational_lower zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty h d) hq

/-- info: 'RiemannResearch.Analysis.FixedRankContour.fixed_rank_of_rational_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_rank_of_rational_lower

end RiemannResearch.Analysis.FixedRankContour
