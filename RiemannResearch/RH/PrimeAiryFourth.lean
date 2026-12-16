import RiemannResearch.RH.PrimeAiryMarks
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A fourth moment criterion for the sampled mark

Source: C. Noack, A Conditional Proof of the Riemann Hypothesis via the
Airy Sheet, Corollary 8. This uses Markov and a union bound on the same
sampled ordinate, allowing all row prefixes to be dependent.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def RowFourth (μ : Measure ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ≤ n, Integrable (fun γ => |rowMark n γ j|^4) μ ∧
    (∫ γ, |rowMark n γ j|^4 ∂μ) ≤ C*(n:ℝ)^2

theorem row_fourth_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C) (hm : RowFourth μ n C) :
    μ.real {γ | ∃ j ≤ n, e*(n:ℝ) < |rowMark n γ j|} ≤ (2*C/e^4)/(n:ℝ) := by
  let S := Finset.range (n+1)
  let F := fun j => {γ | (e*(n:ℝ))^4 ≤ |rowMark n γ j|^4}
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have sub : {γ | ∃ j ≤ n, e*(n:ℝ) < |rowMark n γ j|} ⊆ ⋃ j ∈ S, F j := by
    rintro γ ⟨j,hj,h⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      pow_le_pow_left₀ (by positivity) h.le 4⟩
  refine (measureReal_mono sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le S F).trans ?_)
  calc
    _ ≤ ∑ _j ∈ S, C*(n:ℝ)^2/(e*(n:ℝ))^4 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hi,hb⟩ := hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun γ =>
        show 0 ≤ |rowMark n γ j|^4 by positivity) hi ((e*(n:ℝ))^4)).trans hb
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (S.card:ℝ) ≤ 2*(n:ℝ) := by
        simp only [S,Finset.card_range,Nat.cast_add,Nat.cast_one]
        linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ C*(n:ℝ)^2/(e*(n:ℝ))^4)).trans_eq
        (by field_simp)

theorem mark_rate_of_fourth {s : ℕ} (hs : 3 ≤ s)
    (ν : ℝ → ProbabilityMeasure ℝ) (n : ℝ → ℕ) (hn : Tendsto n atTop atTop)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ᶠ T in atTop, RowFourth (ν T : Measure ℝ) (n T) C)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun T => (ν T : Measure ℝ).real
        {γ | ε < |observedMark s (n T) γ / n T - Real.log (growth s)|}) atTop (𝓝 0) := by
  apply observedMark_rate hs ν n hn _ he
  intro e he'
  have ht : Tendsto (fun T => (n T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hu : Tendsto (fun T => (2*C/e^4)/(n T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    hu
  filter_upwards [hm, hn.eventually (eventually_gt_atTop 0)] with T hm' hn'
  exact row_fourth_bound _ hn' he' hC hm'

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.row_fourth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_fourth_bound
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.mark_rate_of_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mark_rate_of_fourth

end RiemannResearch.RH.Burnol.PrimeAiryGrid
