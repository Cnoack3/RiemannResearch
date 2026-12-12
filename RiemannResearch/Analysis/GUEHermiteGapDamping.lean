import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace damping for the Hermite and Airy gap probabilities

The determinant inequality in the last section of the supplement
`PrimePhaseTracyWidomProof.tex` has a direct spectral proof. Compare each
spectrum to the coordinatewise maximum of the two spectra. The directional
estimate retains the trace of the spectrum on the positive side, including
when a factor vanishes. All spectral approximations below are hypotheses.
-/
noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.GUEHermite.SoftEdge

variable {ι : Type*}

theorem gapProduct_le (S : Finset ι) (p : ι → ℝ) (hp : ∀ i, p i ≤ 1) :
    (∏ i ∈ S, (1 - p i)) ≤ Real.exp (-(∑ i ∈ S, p i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (hp i)) fun i _ => by
    linarith only [Real.add_one_le_exp (-p i)]

private theorem gapProduct_ordered (S : Finset ι) (p q : ι → ℝ)
    (hpq : ∀ i, p i ≤ q i) (hq : ∀ i, q i ≤ 1) :
    (∏ i ∈ S, (1 - p i)) - (∏ i ∈ S, (1 - q i)) ≤
      Real.exp (1 - ∑ i ∈ S, p i) * ∑ i ∈ S, (q i - p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let P := ∏ j ∈ S, (1 - p j)
    let Q := ∏ j ∈ S, (1 - q j)
    let t := ∑ j ∈ S, p j
    let d := ∑ j ∈ S, (q j - p j)
    have h1 : 1 - q i ≤ Real.exp (-p i) := by
      linarith only [hpq i, Real.add_one_le_exp (-p i)]
    have h2 : P ≤ Real.exp (1 - (p i + t)) :=
      (gapProduct_le S p (fun j => (hpq j).trans (hq j))).trans
        (Real.exp_le_exp.mpr (by change -t ≤ _; linarith only [hpq i, hq i]))
    have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (hpq j))
    have h3 : (1 - q i) * (P - Q) ≤ Real.exp (1 - (p i + t)) * d := by
      have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hq i))
      refine h.trans ?_
      change (1 - q i) * (Real.exp (1 - t) * d) ≤ _
      rw [← mul_assoc, show 1 - (p i + t) = -p i + (1 - t) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    change (1 - p i) * P - (1 - q i) * Q ≤ Real.exp (1 - (p i + t)) * (q i - p i + d)
    linarith only [h3, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hpq i))]

/-- One-sided estimate with no inverse and no separation from eigenvalue one. -/
theorem gapProduct_sub_le (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i, q i ≤ 1) :
    (∏ i ∈ S, (1 - p i)) - (∏ i ∈ S, (1 - q i)) ≤
      Real.exp (1 - ∑ i ∈ S, p i) * ∑ i ∈ S, |p i - q i| := by
  let r := fun i => max (p i) (q i)
  have hr (i) : r i ≤ 1 := max_le (hp i) (hq i)
  have hq' : (∏ i ∈ S, (1 - r i)) ≤ ∏ i ∈ S, (1 - q i) :=
    Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (hr i)) fun i _ =>
      sub_le_sub_left (le_max_right _ _) 1
  refine (sub_le_sub_left hq' _).trans
    ((gapProduct_ordered S p r (fun i => le_max_left _ _) hr).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine Finset.sum_le_sum fun i _ => ?_
  unfold r
  rcases le_total (p i) (q i) with h|h
  · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, sub_self]
    exact abs_nonneg _

/-- The finite spectral estimate for two positive contractions. -/
theorem gapProduct_damped (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i, q i ≤ 1) :
    |(∏ i ∈ S, (1 - p i)) - (∏ i ∈ S, (1 - q i))| ≤
      Real.exp (1 - min (∑ i ∈ S, p i) (∑ i ∈ S, q i)) * ∑ i ∈ S, |p i - q i| := by
  have hd : 0 ≤ ∑ i ∈ S, |p i - q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_le]
  constructor
  · have h := gapProduct_sub_le S q p hq hp
    simp_rw [show ∀ i, |q i - p i| = |p i - q i| from fun i => abs_sub_comm _ _] at h
    have t := h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_left (min_le_right (∑ i ∈ S, p i) _) 1)) hd)
    linarith only [t]
  · exact (gapProduct_sub_le S p q hp hq).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (sub_le_sub_left (min_le_left _ _) 1)) hd)

/-- A common trace lower bound and a weighted bound for the matched spectra. -/
def SpectralBound {k : ℕ} (p q : Fin k → ℝ) (τ D : ℝ) : Prop :=
  τ ≤ (∑ i, p i) ∧ τ ≤ (∑ i, q i) ∧ (∑ i, |p i - q i|) ≤ Real.exp τ * D

def gapProduct {k : ℕ} (p : Fin k → ℝ) := ∏ i, (1 - p i)

/-- The damping survives passage to approximating spectra of growing rank. -/
theorem spectral_gap_limit {p q : (k : ℕ) → Fin k → ℝ} {x y τ D : ℝ}
    (hp : ∀ k i, p k i ∈ Icc (0 : ℝ) 1) (hq : ∀ k i, q k i ∈ Icc (0 : ℝ) 1)
    (hx : Tendsto (fun k => gapProduct (p k)) atTop (𝓝 x))
    (hy : Tendsto (fun k => gapProduct (q k)) atTop (𝓝 y))
    (h : ∀ᶠ k in atTop, SpectralBound (p k) (q k) τ D) :
    y ≤ Real.exp (-τ) ∧ |x - y| ≤ Real.exp 1 * D := by
  constructor
  · apply le_of_tendsto hy
    filter_upwards [h] with k hk
    exact (gapProduct_le Finset.univ (q k) (fun i => (hq k i).2)).trans
      (Real.exp_le_exp.mpr (neg_le_neg hk.2.1))
  · apply le_of_tendsto (hx.sub hy).abs
    filter_upwards [h] with k hk
    apply (gapProduct_damped Finset.univ (p k) (q k)
      (fun i => (hp k i).2) (fun i => (hq k i).2)).trans
    have hb := Real.exp_le_exp.mpr (sub_le_sub_left (le_min hk.1 hk.2.1) 1)
    refine (mul_le_mul hb hk.2.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]

/-- Signed degree j term of the finite generating function evaluated at −1. -/
def gapTerm {k : ℕ} (p : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
    if j = S.card then ∏ i ∈ S, -p i else 0

/-- The first coefficient already controls the complete trace. -/
theorem gapTerm_one {k : ℕ} (p : Fin k → ℝ) : gapTerm p 1 = -(∑ i, p i) := by
  classical
  rw [gapTerm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset (Fin k)))
  · intro i _
    simp
  · intro i _ j _ h
    simpa using h
  · intro S hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2.symm
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _
    simp

theorem gapTerm_hasSum {k : ℕ} (p : Fin k → ℝ) : HasSum (gapTerm p) (gapProduct p) := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin k)).powerset)
    (fun S _ => hasSum_ite_eq S.card (∏ i ∈ S, -p i))
  rw [gapProduct]
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  exact h

/-- Evaluate the unsigned generating function at 2. This gives one
summable bound for all coefficients and every approximating rank. -/
theorem gapTerm_geometric {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    {M : ℝ} (hm : (∑ i, p i) ≤ M) (j : ℕ) :
    ‖gapTerm p j‖ ≤ Real.exp (2 * M) * (1 / 2 : ℝ) ^ j := by
  let U := (Finset.univ : Finset (Fin k)).powerset
  have hterm (S : Finset (Fin k)) :
      (2 : ℝ) ^ j * ‖if j = S.card then ∏ i ∈ S, -p i else (0 : ℝ)‖ ≤
        ∏ i ∈ S, 2 * p i := by
    by_cases h : j = S.card
    · rw [if_pos h, h, norm_prod, Finset.prod_mul_distrib]
      simp [Real.norm_eq_abs, show ∀ i, |p i| = p i from fun i => abs_of_nonneg (hp i)]
    · rw [if_neg h, norm_zero, mul_zero]
      exact Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (hp i)
  have h : (2 : ℝ) ^ j * ‖gapTerm p j‖ ≤ Real.exp (2 * M) := by
    calc
      _ ≤ (2 : ℝ) ^ j * ∑ S ∈ U,
          ‖if j = S.card then ∏ i ∈ S, -p i else (0 : ℝ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ S ∈ U, ∏ i ∈ S, 2 * p i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun S _ => hterm S
      _ = ∏ i, (1 + 2 * p i) := by
        rw [Finset.prod_one_add]
      _ ≤ ∏ i, Real.exp (2 * p i) := by
        apply Finset.prod_le_prod
        · exact fun i _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hp i))
        · intro i _
          linarith only [Real.add_one_le_exp (2 * p i)]
      _ ≤ Real.exp (2 * M) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (by linarith)
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

end RiemannResearch.Analysis.GUEHermite.SoftEdge
