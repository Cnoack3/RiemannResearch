import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing consecutive occurrence labels preserves leading mesoscopic variance

Apply a fair common parity to the cumulative label count N at every endpoint
and replace it by 2 floor((N+p)/2). Increments are even. Averaging the two
possible parities preserves the mean of every window and adds its probability
of an odd count to the variance. The construction is a comparison model
for what a leading variance asymptotic can imply. It does not modify the
actual zeta ordinates in the arithmetic theorems.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.PairedWindowVariance

/-- With a labels preceding the window and n inside, the new prefix counts
give these even increments. The parity p is common to all endpoints. -/
def pairedIncrement (p a n : ℕ) : ℤ :=
  2 * (((a + n + p) / 2 : ℕ) : ℤ) - 2 * (((a + p) / 2 : ℕ) : ℤ)

theorem pairedIncrement_nonneg_even (p a n : ℕ) :
    0 ≤ pairedIncrement p a n ∧ Even (pairedIncrement p a n) := by
  unfold pairedIncrement
  constructor
  · omega
  · exact ⟨(((a + n + p) / 2 : ℕ) : ℤ) - (((a + p) / 2 : ℕ) : ℤ), by ring⟩

/-- Conditional on the original window, the two new counts have the original
mean. Their second moment increases by one exactly when n is odd. -/
theorem paired_moments (a n : ℕ) :
    ((pairedIncrement 0 a n : ℝ) + pairedIncrement 1 a n) / 2 = n ∧
    ((pairedIncrement 0 a n : ℝ) ^ 2 + (pairedIncrement 1 a n : ℝ) ^ 2) / 2 =
      (n : ℝ) ^ 2 + (n % 2 : ℕ) := by
  have hsum : pairedIncrement 0 a n + pairedIncrement 1 a n = 2 * (n : ℤ) := by
    unfold pairedIncrement
    omega
  have hsum' : (pairedIncrement 0 a n : ℝ) + pairedIncrement 1 a n = 2 * n := by
    exact_mod_cast hsum
  refine ⟨by linarith only [hsum'],?_⟩
  have hpar : pairedIncrement 0 a n = (n : ℤ) + ((n % 2 : ℕ) : ℤ) ∨
      pairedIncrement 0 a n = (n : ℤ) - ((n % 2 : ℕ) : ℤ) := by
    unfold pairedIncrement
    omega
  have hh : (n % 2 : ℕ) = 0 ∨ (n % 2 : ℕ) = 1 := by omega
  rcases hpar with ha | ha <;> rcases hh with ho | ho <;> rw [ho] at ha ⊢ <;>
    norm_num at ha ⊢ <;>
    have ha' := congrArg (fun z : ℤ => (z : ℝ)) ha <;> push_cast at ha' <;>
    rw [show (pairedIncrement 1 a n : ℝ) = 2 * n - pairedIncrement 0 a n by linarith only [hsum'],
      ha'] <;> ring

private theorem lower_second (n : ℕ) : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 + (n % 2 : ℕ) := by
  rcases show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with h | h | h
  · norm_num [h]
  · norm_num [h]
  · have h' : (2 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr h'),
      Nat.cast_nonneg (n % 2) (α := ℝ)]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem pairedMean_eq (a n : Ω → ℕ) :
    (∫ x, ((pairedIncrement 0 (a x) (n x) : ℝ) +
      pairedIncrement 1 (a x) (n x)) / 2 ∂μ) = ∫ x, (n x : ℝ) ∂μ := by
  simp_rw [(paired_moments _ _).1]

def windowVariance (n : Ω → ℕ) : ℝ :=
  (∫ x, (n x : ℝ) ^ 2 ∂μ) - (∫ x, (n x : ℝ) ∂μ) ^ 2

/-- Variance on the product with a fair common parity, written by averaging
its two conditional moments. -/
def pairedVariance (a n : Ω → ℕ) : ℝ :=
  (∫ x, ((pairedIncrement 0 (a x) (n x) : ℝ) ^ 2 +
    (pairedIncrement 1 (a x) (n x) : ℝ) ^ 2) / 2 ∂μ) -
  (∫ x, ((pairedIncrement 0 (a x) (n x) : ℝ) +
    pairedIncrement 1 (a x) (n x)) / 2 ∂μ) ^ 2

private theorem parity_le_one (k : ℕ) : ((k % 2 : ℕ) : ℝ) ≤ 1 := by
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> norm_num [h]

private theorem integrable_parity {n : Ω → ℕ} (hn : Measurable n) :
    Integrable (fun x => ((n x % 2 : ℕ) : ℝ)) μ := by
  have h : Measurable (fun k : ℕ => ((k % 2 : ℕ) : ℝ)) := measurable_of_countable _
  apply (integrable_const (1 : ℝ) (μ := μ)).mono' (h.comp hn).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact parity_le_one (n x)

/-- Exact variance change on any square-integrable count law. -/
theorem pairedVariance_eq (a n : Ω → ℕ) (hn : Measurable n)
    (hs : Integrable (fun x => (n x : ℝ) ^ 2) μ) :
    pairedVariance μ a n = windowVariance μ n + ∫ x, ((n x % 2 : ℕ) : ℝ) ∂μ := by
  unfold pairedVariance windowVariance
  simp_rw [(paired_moments _ _).1,(paired_moments _ _).2]
  rw [integral_add hs (integrable_parity μ hn)]
  ring

/-- The added variance lies between zero and one for every window size. -/
theorem pairedVariance_distance (a n : Ω → ℕ) (hn : Measurable n)
    (hs : Integrable (fun x => (n x : ℝ) ^ 2) μ) :
    0 ≤ pairedVariance μ a n - windowVariance μ n ∧
      pairedVariance μ a n - windowVariance μ n ≤ 1 := by
  rw [pairedVariance_eq μ a n hn hs,add_sub_cancel_left]
  refine ⟨integral_nonneg (fun x => Nat.cast_nonneg _),?_⟩
  calc
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono (integrable_parity μ hn) (integrable_const _)
      (fun x => parity_le_one (n x))
    _ = _ := by simp

/-- The paired variance at mean m is at least 2m−m². Hence at any fixed
unfolded width r with mean tending to r it cannot obey the sparse budget
with c<1. -/
theorem pairedVariance_lower (a n : Ω → ℕ) (hn : Measurable n)
    (h₁ : Integrable (fun x => (n x : ℝ)) μ) (h₂ : Integrable (fun x => (n x : ℝ) ^ 2) μ) :
    2 * (∫ x, (n x : ℝ) ∂μ) - (∫ x, (n x : ℝ) ∂μ) ^ 2 ≤ pairedVariance μ a n := by
  unfold pairedVariance
  simp_rw [(paired_moments _ _).1,(paired_moments _ _).2]
  apply sub_le_sub_right
  rw [← integral_const_mul]
  exact integral_mono (h₁.const_mul _) (h₂.add (integrable_parity μ hn)) (fun x => lower_second _)

/-- Any variance law with diverging normalizer, including the leading
mesoscopic logarithm, survives this common-parity pairing. -/
theorem pairedVariance_same_leading (a n : ℕ → Ω → ℕ) (s : ℕ → ℝ) {v : ℝ}
    (hn : ∀ j, Measurable (n j)) (h₂ : ∀ j, Integrable (fun x => (n j x : ℝ) ^ 2) μ)
    (hs : Tendsto s atTop atTop)
    (hv : Tendsto (fun j => windowVariance μ (n j) / s j) atTop (𝓝 v)) :
    Tendsto (fun j => pairedVariance μ (a j) (n j) / s j) atTop (𝓝 v) := by
  have h : Tendsto (fun j => (pairedVariance μ (a j) (n j) - windowVariance μ (n j)) / s j)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (hs.const_div_atTop 1)
    · filter_upwards [hs.eventually_gt_atTop 0] with j hj
      exact div_nonneg (pairedVariance_distance μ _ _ (hn j) (h₂ j)).1 hj.le
    · filter_upwards [hs.eventually_gt_atTop 0] with j hj
      exact div_le_div_of_nonneg_right (pairedVariance_distance μ _ _ (hn j) (h₂ j)).2 hj.le
  have hl := h.add hv
  rw [zero_add] at hl
  apply hl.congr
  intro j
  change (_ - _) / _ + _ / _ = _
  ring

/-- For an intensity-one family this comparison model violates the proposed
upper bound at every fixed positive radius and every c below one. -/
theorem pairedVariance_exceeds_sparse_budget (a n : ℕ → Ω → ℕ) {r c : ℝ}
    (hr : 0 < r) (hc : c < 1) (hn : ∀ j, Measurable (n j))
    (h₁ : ∀ j, Integrable (fun x => (n j x : ℝ)) μ)
    (h₂ : ∀ j, Integrable (fun x => (n j x : ℝ) ^ 2) μ)
    (hm : Tendsto (fun j => ∫ x, (n j x : ℝ) ∂μ) atTop (𝓝 r)) :
    ∀ᶠ j in atTop, r - r ^ 2 + c * r < pairedVariance μ (a j) (n j) := by
  have hs : r - r ^ 2 + c * r < 2 * r - r ^ 2 := by
    nlinarith only [mul_pos hr (sub_pos.mpr hc)]
  filter_upwards [((hm.const_mul 2).sub (hm.pow 2)).eventually_const_lt hs] with j hj
  exact hj.trans_le (pairedVariance_lower μ _ _ (hn j) (h₁ j) (h₂ j))

/-- info: 'RiemannResearch.Analysis.PairedWindowVariance.pairedVariance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedVariance_eq

/-- info: 'RiemannResearch.Analysis.PairedWindowVariance.pairedVariance_same_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedVariance_same_leading

/-- info: 'RiemannResearch.Analysis.PairedWindowVariance.pairedVariance_exceeds_sparse_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedVariance_exceeds_sparse_budget

end RiemannResearch.Analysis.PairedWindowVariance
