import RiemannResearch.Analysis.RunPrimeCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A one-sided finite-difference test for each closed strip

No level or sign of the reading need be specified. At any fixed positive
difference order, sparse upward excursions above a single positive
threshold suffice. The test is unchanged by adding a sequence killed by
the chosen difference. Both signs recur with bounded gaps outside the strip.
The arithmetic sparsity estimate at width zero remains open.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def stripReading (b : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(runCenter n * b)) * sampled runReading n

def runDifference : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | k+1, f => fun n => runDifference k f (n+1) - runDifference k f n

theorem runDifference_add (k : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    runDifference k (fun m => f m + g m) n =
      runDifference k f n + runDifference k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [runDifference, ih]
    ring

private def High (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, BoundedGaps (fun n => C < f n)

private theorem drop_estimate (f : ℕ → ℝ) (C : ℝ) (n k : ℕ)
    (h : ∀ i : ℕ, n ≤ i → i < n+k → f i - f (i+1) ≤ C) :
    f n ≤ f (n+k) + (k:ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (fun i hl hu => h i hl (by omega))
    have h₂ := h (n+k) (by omega) (by omega)
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    linarith only [h₁, h₂]

/-- After a high peak, a negative value occurs within L steps, where L
is fixed before the height of the peak is chosen. -/
private theorem high_drop {f : ℕ → ℝ} (hp : High f) (hm : High (fun n => -f n)) :
    High (fun n => f n - f (n+1)) := by
  intro C
  obtain ⟨L,hL⟩ := hm 0
  obtain ⟨K,hK⟩ := hp ((L:ℝ) * |C|)
  refine ⟨K+L, fun a => ?_⟩
  obtain ⟨n,hn,hn',hhigh⟩ := hK a
  obtain ⟨m,hm₁,hm₂,hlow⟩ := hL n
  by_contra! h
  have he := drop_estimate f |C| n (m-n) (fun i hi hi' =>
    (h i (by omega) (by omega)).trans (le_abs_self C))
  rw [Nat.add_sub_of_le hm₁] at he
  have hs : ((m-n:ℕ):ℝ) * |C| ≤ (L:ℝ) * |C| :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (abs_nonneg _)
  linarith only [he, hs, hhigh, hlow]

private theorem high_diff (k : ℕ) {f : ℕ → ℝ} (hp : High f) (hm : High (fun n => -f n)) :
    High (runDifference k f) ∧ High (fun n => -runDifference k f n) := by
  induction k with
  | zero => exact ⟨hp,hm⟩
  | succ k ih =>
    have hn : High (fun n => - -runDifference k f n) := by
      simpa only [neg_neg] using ih.1
    constructor
    · have he : runDifference (k+1) f =
          (fun n => -runDifference k f n - -runDifference k f (n+1)) := by
        funext n
        rw [runDifference]
        ring
      rw [he]
      exact high_drop ih.2 hn
    · have he : (fun n => -runDifference (k+1) f n) =
          (fun n => runDifference k f n - runDifference k f (n+1)) := by
        funext n
        rw [runDifference]
        ring
      rw [he]
      exact high_drop ih.1 ih.2

/-- The sign recurrence survives differencing to any fixed order. -/
theorem prime_difference_gaps {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (k : ℕ) (C : ℝ) :
    BoundedGaps (fun n => C < runDifference k (stripReading b) n) ∧
    BoundedGaps (fun n => C < -runDifference k (stripReading b) n) := by
  obtain ⟨d,hbd,hd'⟩ := exists_between hd
  obtain ⟨h₁,h₂⟩ := both_prime_gaps (hb.trans hbd.le) hd'
  have hx (x : ℝ) : ∀ᶠ n in atTop,
      x < Real.exp (-(runCenter n * b)) * Real.exp (runCenter n * d) := by
    have ht := Real.tendsto_exp_atTop.comp
      (runCenter_tendsto.atTop_mul_const (sub_pos.mpr hbd))
    filter_upwards [ht.eventually (eventually_gt_atTop x)] with n hn
    rw [← Real.exp_add, show -(runCenter n * b) + runCenter n * d =
      runCenter n * (d-b) by ring]
    exact hn
  have hp : High (stripReading b) := by
    intro x
    apply h₂.eventually_mono
    filter_upwards [hx x] with n hn h
    exact hn.trans (mul_lt_mul_of_pos_left h (Real.exp_pos _))
  have hm : High (fun n => -stripReading b n) := by
    intro x
    apply h₁.eventually_mono
    filter_upwards [hx x] with n hn h
    rw [stripReading, ← mul_neg]
    exact hn.trans (mul_lt_mul_of_pos_left (by linarith only [h]) (Real.exp_pos _))
  exact ⟨(high_diff k hp hm).1 C, (high_diff k hp hm).2 C⟩

private theorem difference_band {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → LongRuns (fun n => |f n - c| < ε)) :
    ∀ ε : ℝ, 0 < ε → LongRuns (fun n => |f (n+1) - f n| < ε) := by
  intro ε hε L
  obtain ⟨a,ha⟩ := h (ε/2) (half_pos hε) (L+1)
  refine ⟨a,fun n hl hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (ha n hl (by omega))
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (ha (n+1) (by omega) (by omega))
  exact abs_lt.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

theorem prime_difference_small {b : ℝ} (hb : 0 ≤ b) (hd : maximalDisplacement ≤ b)
    (k : ℕ) : ∀ ε : ℝ, 0 < ε →
      LongRuns (fun n => |runDifference (k+1) (stripReading b) n| < ε) := by
  induction k with
  | zero =>
    obtain ⟨c,hc⟩ : ∃ c : ℝ, Tendsto (fun t : ℝ => Real.exp (-(t*b))) atTop (𝓝 c) := by
      rcases eq_or_lt_of_le hb with he|he
      · subst b
        refine ⟨1,?_⟩
        simp only [mul_zero, neg_zero, Real.exp_zero]
        exact tendsto_const_nhds
      · exact ⟨0,Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const he)⟩
    apply difference_band (f := stripReading b) (c := c * (1/2))
    intro ε hε
    apply longRuns_fixed (p := fun j t => |Real.exp (-(t*b)) * runReading j t - c * (1/2)| < ε)
    intro j hj
    have ht : Tendsto (fun t => Real.exp (-(t*b)) * runReading j t) atTop (𝓝 (c * (1/2))) := by
      have hl := (hc.mul (prime_comparison j hj)).add (runTrace_small hj hd)
      rw [add_zero] at hl
      apply hl.congr'
      exact Eventually.of_forall fun t => by dsimp; ring
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε hε
  | succ k ih =>
    apply difference_band (f := runDifference (k+1) (stripReading b)) (c := 0)
    simpa only [sub_zero] using ih

/-- A one-sided bound on one fixed difference order. The level of the
original reading may be unknown, and its sign need never be checked. -/
theorem sparse_difference_iff_strip {b C : ℝ} (hb : 0 ≤ b) (hC : 0 < C) (k : ℕ) :
    SparseIntervals (fun n => C < runDifference (k+1) (stripReading b) n) ↔
      maximalDisplacement ≤ b := by
  unfold SparseIntervals
  rw [← longRuns_iff_sparse_intervals]
  constructor
  · intro h
    by_contra! hd
    exact gaps_not_long (prime_difference_gaps hb hd (k+1) C).1 h
  · intro hd L
    obtain ⟨a,ha⟩ := prime_difference_small hb hd k C hC L
    refine ⟨a,fun n hl hu => not_lt.mpr ?_⟩
    exact (le_abs_self _).trans (ha n hl hu).le

theorem sparse_difference_iff_RH {C : ℝ} (hC : 0 < C) (k : ℕ) :
    SparseIntervals (fun n => C < runDifference (k+1) (sampled runReading) n) ↔
      RiemannHypothesis := by
  have he : stripReading 0 = sampled runReading := by
    funext n
    simp only [stripReading, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rw [← he, sparse_difference_iff_strip le_rfl hC, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms prime_difference_gaps
#print axioms prime_difference_small
#print axioms sparse_difference_iff_strip
#print axioms sparse_difference_iff_RH

end RiemannResearch.Analysis.PrimeRuns
