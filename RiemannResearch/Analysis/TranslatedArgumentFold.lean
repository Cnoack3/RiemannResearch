import RiemannResearch.Analysis.ActualIntegratedDiscrepancy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated lattice samples of the zero-count argument

When an arc endpoint is translated uniformly, a lattice of spacing `1/α`
sweeps disjoint physical height cells. Squared residuals can therefore use
the ordinary interval mean-square estimate without a bound at individual
endpoints. The classical analytic residual input is A. Selberg, *Contributions
to the theory of the Riemann zeta-function*, Theorem 4 (1946), as stated in
T. Trudgian, *Selberg's method and the multiplicities of the zeroes*, Theorem 2.1.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace RiemannResearch.Analysis.TranslatedArgumentFold

/-- A finite sum along the translated lattice of spacing `1 / α`. -/
def latticeFold (s : Finset ℕ) (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ s, f (((k : ℝ) + u) / α)

/-- A complete translation sweeps one height cell, with Jacobian `α`. -/
theorem lattice_cell_integral (α : ℝ) (hα : 0 < α) (k : ℕ) (f : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (((k : ℝ) + u) / α)) =
      α * ∫ x in (k : ℝ) / α..((k : ℝ) + 1) / α, f x := by
  calc
    _ = ∫ x in (k : ℝ)..((k : ℝ) + 1), f (x / α) := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1)
          (fun x : ℝ => f (x / α)) (k : ℝ))
    _ = _ := by
      simpa only [smul_eq_mul] using
        (intervalIntegral.integral_comp_div (a := (k : ℝ)) (b := (k : ℝ) + 1) f hα.ne')

private theorem sampled_integrable (α : ℝ) (hα : 0 < α) (k : ℕ) (f : ℝ → ℝ)
    (h : IntervalIntegrable f volume ((k : ℝ) / α) (((k : ℝ) + 1) / α)) :
    IntervalIntegrable (fun u : ℝ => f (((k : ℝ) + u) / α)) volume 0 1 := by
  have hscaled : IntervalIntegrable (fun x : ℝ => f (x / α)) volume (k : ℝ) ((k : ℝ) + 1) := by
    simpa [div_div, hα.ne', div_eq_mul_inv, mul_assoc] using
      (h.comp_mul_right (c := α⁻¹))
  simpa only [sub_self, add_sub_cancel_left] using hscaled.comp_add_left (k : ℝ)

private theorem pointwise_fold_sq (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ s, g k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, (g k) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) s 1 g

/-- The square of the folded sum is integrable and is controlled by the
selected cells themselves, including selections with gaps. -/
theorem latticeFold_sq_on_cells (α : ℝ) (hα : 0 < α)
    (s : Finset ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hcell : ∀ k ∈ s, IntervalIntegrable (fun x => f x ^ 2) volume
      ((k : ℝ) / α) (((k : ℝ) + 1) / α)) :
    IntervalIntegrable (fun u => (latticeFold s α f u) ^ 2) volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, (latticeFold s α f u) ^ 2) ≤
        (s.card : ℝ) * α * ∑ k ∈ s, ∫ t in (k : ℝ) / α..((k : ℝ) + 1) / α, f t ^ 2 := by
  let sample := fun k : ℕ => fun u : ℝ => f (((k : ℝ) + u) / α) ^ 2
  have hi (k : ℕ) (hk : k ∈ s) : IntervalIntegrable (sample k) volume 0 1 :=
    sampled_integrable α hα k (fun x => f x ^ 2) (hcell k hk)
  have hsum : IntervalIntegrable (fun u => ∑ k ∈ s, sample k u) volume 0 1 := by
    have hfun : (fun u => ∑ k ∈ s, sample k u) = ∑ k ∈ s, sample k := by
      funext u
      simp
    rw [hfun]
    exact IntervalIntegrable.sum s hi
  have hm : Measurable (fun u => (latticeFold s α f u) ^ 2) := by
    unfold latticeFold
    fun_prop
  have hcomp (u : ℝ) : (latticeFold s α f u) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, sample k u :=
    pointwise_fold_sq s (fun k => f (((k : ℝ) + u) / α))
  have hmajor := hsum.const_mul (s.card : ℝ)
  have hleft : IntervalIntegrable (fun u => (latticeFold s α f u) ^ 2) volume 0 1 := by
    apply hmajor.mono_fun hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      have hpos : 0 ≤ (s.card : ℝ) * ∑ k ∈ s, sample k u :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      change ‖(latticeFold s α f u) ^ 2‖ ≤ ‖(s.card : ℝ) * ∑ k ∈ s, sample k u‖
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hpos]
      exact hcomp u
  refine ⟨hleft, ?_⟩
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, (s.card : ℝ) * ∑ k ∈ s, sample k u :=
      intervalIntegral.integral_mono (by norm_num) hleft hmajor hcomp
    _ = (s.card : ℝ) * ∑ k ∈ s, ∫ u in (0 : ℝ)..1, sample k u := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi]
    _ = (s.card : ℝ) * α * ∑ k ∈ s, ∫ t in (k : ℝ) / α..((k : ℝ) + 1) / α, f t ^ 2 := by
      simp only [sample, lattice_cell_integral α hα _ (fun t => f t ^ 2),
        ← Finset.mul_sum, mul_assoc]

/-- Selected cells need not be consecutive. Their total square contribution
is budgeted against the full interval covering them. -/
theorem latticeFold_sq_le (α : ℝ) (hα : 0 < α) (m n : ℕ) (hmn : m ≤ n)
    (s : Finset ℕ) (hs : s ⊆ Finset.Ico m n) (f : ℝ → ℝ) (hf : Measurable f)
    (hcell : ∀ k ∈ Finset.Ico m n, IntervalIntegrable (fun x => f x ^ 2) volume
      ((k : ℝ) / α) (((k : ℝ) + 1) / α)) :
    (∫ u in (0 : ℝ)..1, (latticeFold s α f u) ^ 2) ≤
      (s.card : ℝ) * α * ∫ t in (m : ℝ) / α..(n : ℝ) / α, f t ^ 2 := by
  have hj (k : ℕ) (hk : k ∈ Finset.Ico m n) :
      IntervalIntegrable (fun x => f x ^ 2) volume ((k : ℝ) / α) ((↑(k + 1) : ℝ) / α) := by
    simpa using hcell k hk
  have hnon (k : ℕ) : 0 ≤ ∫ t in (k : ℝ) / α..((k : ℝ) + 1) / α, f t ^ 2 :=
    intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hα.le)
      (fun t ht => sq_nonneg _)
  have hcover : (∑ k ∈ s, ∫ t in (k : ℝ) / α..((k : ℝ) + 1) / α, f t ^ 2) ≤
      ∫ t in (m : ℝ) / α..(n : ℝ) / α, f t ^ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico m n, ∫ t in (k : ℝ) / α..((k : ℝ) + 1) / α, f t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hnon k)
      _ = _ := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (intervalIntegral.sum_integral_adjacent_intervals_Ico
            (a := fun k : ℕ => (k : ℝ) / α) hmn (fun k hk => hj k (Finset.mem_Ico.mpr hk)))
  exact (latticeFold_sq_on_cells α hα s f hf (fun k hk => hcell k (hs hk))).2.trans
    (mul_le_mul_of_nonneg_left hcover (mul_nonneg (Nat.cast_nonneg _) hα.le))

private theorem argument_sub_sq_integrable (P : ℝ → ℝ) (hP : Continuous P) (a b : ℝ) :
    IntervalIntegrable (fun t => (ActualIntegratedDiscrepancy.argument t - P t) ^ 2)
      volume a b := by
  have hi := ActualZeroDiscrepancy.discrepancy_sub_continuous_shift_pow_intervalIntegrable
    (fun t => 1 + P t) (continuous_const.add hP) 0 a b 2
  simpa only [add_zero, ActualIntegratedDiscrepancy.argument, Real.norm_eq_abs, sq_abs,
    sub_add_eq_sub_sub] using hi

/-- The occupied height cells and argument are the actual ones. The error
budget on those heights is the analytic Selberg input for a prime polynomial. -/
theorem actual_argument_residual_fold_sq_le (α : ℝ) (hα : 0 < α)
    (m n : ℕ) (hmn : m ≤ n) (s : Finset ℕ) (hs : s ⊆ Finset.Ico m n)
    (P : ℝ → ℝ) (hP : Continuous P) {E : ℝ}
    (hE : (∫ t in (m : ℝ) / α..(n : ℝ) / α,
      (ActualIntegratedDiscrepancy.argument t - P t) ^ 2) ≤ E) :
    (∫ u in (0 : ℝ)..1,
      (latticeFold s α (fun t => ActualIntegratedDiscrepancy.argument t - P t) u) ^ 2) ≤
      (s.card : ℝ) * α * E := by
  have hmeas : Measurable (fun t => ActualIntegratedDiscrepancy.argument t - P t) :=
    (ActualZeroDiscrepancy.discrepancy_measurable.sub measurable_const).sub hP.measurable
  apply le_trans (latticeFold_sq_le α hα m n hmn s hs _ hmeas ?_)
    (mul_le_mul_of_nonneg_left hE (mul_nonneg (Nat.cast_nonneg _) hα.le))
  intro k hk
  exact argument_sub_sq_integrable P hP _ _


/-- Square-energy transfer after adding or subtracting a polynomial fold. The
two arguments can also be endpoint functions for opposite ends of an arc. -/
theorem translated_difference_sq_le (A B : ℝ → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hAi : IntervalIntegrable (fun u => A u ^ 2) volume 0 1)
    (hBi : IntervalIntegrable (fun u => B u ^ 2) volume 0 1) :
    (∫ u in (0 : ℝ)..1, (A u - B u) ^ 2) ≤
      2 * ((∫ u in (0 : ℝ)..1, A u ^ 2) + ∫ u in (0 : ℝ)..1, B u ^ 2) := by
  have hmajor := (hAi.add hBi).const_mul 2
  have hmono (u : ℝ) : (A u - B u) ^ 2 ≤ 2 * (A u ^ 2 + B u ^ 2) := by
    nlinarith [sq_nonneg (A u + B u)]
  have hm : Measurable (fun u => (A u - B u) ^ 2) := (hA.sub hB).pow_const 2
  have hi : IntervalIntegrable (fun u => (A u - B u) ^ 2) volume 0 1 := by
    apply hmajor.mono_fun hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      change ‖(A u - B u) ^ 2‖ ≤ ‖2 * (A u ^ 2 + B u ^ 2)‖
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact hmono u
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, 2 * (A u ^ 2 + B u ^ 2) :=
      intervalIntegral.integral_mono (by norm_num) hi hmajor hmono
    _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hAi hBi]

/-- A uniform polynomial bound on the angular unit cell transfers its supremum
into a mean square. The parameter `E` can be supplied by the residual-fold
theorem above. The sign of the chosen polynomial is encoded in `B`. -/
theorem subtract_bounded_fold_sq_le (A B : ℝ → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hAi : IntervalIntegrable (fun u => A u ^ 2) volume 0 1)
    (hBi : IntervalIntegrable (fun u => B u ^ 2) volume 0 1) {E K : ℝ}
    (hE : (∫ u in (0 : ℝ)..1, A u ^ 2) ≤ E)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, |B u| ≤ K) :
    (∫ u in (0 : ℝ)..1, (A u - B u) ^ 2) ≤ 2 * (E + K ^ 2) := by
  have hbound : (∫ u in (0 : ℝ)..1, B u ^ 2) ≤ K ^ 2 := by
    calc
      _ ≤ ∫ _u in (0 : ℝ)..1, K ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) hBi intervalIntegrable_const
          (fun u hu => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK u hu) 2)
      _ = _ := by simp
  exact (translated_difference_sq_le A B hA hB hAi hBi).trans
    (mul_le_mul_of_nonneg_left (add_le_add hE hbound) (by norm_num))


/-- For the actual zero-count argument, a continuous prime polynomial with
a residual-energy budget and a uniform bound on its own fold gives a
square bound for the full folded argument. -/
theorem actual_argument_fold_sq_le (α : ℝ) (hα : 0 < α)
    (m n : ℕ) (hmn : m ≤ n) (s : Finset ℕ) (hs : s ⊆ Finset.Ico m n)
    (P : ℝ → ℝ) (hP : Continuous P) {E K : ℝ}
    (hE : (∫ t in (m : ℝ) / α..(n : ℝ) / α,
      (ActualIntegratedDiscrepancy.argument t - P t) ^ 2) ≤ E)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, |latticeFold s α P u| ≤ K) :
    (∫ u in (0 : ℝ)..1, (latticeFold s α ActualIntegratedDiscrepancy.argument u) ^ 2) ≤
      2 * ((s.card : ℝ) * α * E + K ^ 2) := by
  let R := fun t => ActualIntegratedDiscrepancy.argument t - P t
  have hm : Measurable R :=
    (ActualZeroDiscrepancy.discrepancy_measurable.sub measurable_const).sub hP.measurable
  have hR : Measurable (latticeFold s α R) := by unfold latticeFold; fun_prop
  have hB : Continuous (fun u => -(latticeFold s α P u)) := by unfold latticeFold; fun_prop
  have hRi := (latticeFold_sq_on_cells α hα s R hm
    (fun _ _ => argument_sub_sq_integrable P hP _ _)).1
  have hBi := (hB.pow 2).intervalIntegrable (μ := volume) 0 1
  have h := subtract_bounded_fold_sq_le (latticeFold s α R) (fun u => -(latticeFold s α P u))
    hR hB.measurable hRi hBi (actual_argument_residual_fold_sq_le α hα m n hmn s hs P hP hE)
    (fun u hu => by simpa only [abs_neg] using hK u hu)
  simpa only [R, latticeFold, Finset.sum_sub_distrib, sub_neg_eq_add, sub_add_cancel] using h

/-- Taking the difference between two translates of a periodic primitive
costs at most four times its one-period energy, uniformly in the arc length. -/
theorem periodic_arc_sq_le (F : ℝ → ℝ) (hF : Function.Periodic F 1) (hm : Measurable F)
    (hI : IntervalIntegrable (fun u => F u ^ 2) volume 0 1) (v : ℝ) :
    (∫ u in (0 : ℝ)..1, (F (u + v) - F u) ^ 2) ≤ 4 * ∫ u in (0 : ℝ)..1, F u ^ 2 := by
  have hp : Function.Periodic (fun u => F u ^ 2) 1 := fun u => congrArg (· ^ 2) (hF u)
  have hi := (hp.intervalIntegrable₀ one_ne_zero hI v (1 + v)).comp_add_right v
  have hJ : IntervalIntegrable (fun u => F (u + v) ^ 2) volume 0 1 := by simpa using hi
  have hperiod : (∫ u in (0 : ℝ)..1, F (u + v) ^ 2) = ∫ u in (0 : ℝ)..1, F u ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun x => F x ^ 2) v]
    simpa only [zero_add, add_comm 1 v] using hp.intervalIntegral_add_eq v 0
  have ht : Measurable (fun u => F (u + v)) := hm.comp (measurable_id.add measurable_const)
  calc
    _ ≤ 2 * ((∫ u in (0 : ℝ)..1, F (u + v) ^ 2) + ∫ u in (0 : ℝ)..1, F u ^ 2) :=
      translated_difference_sq_le _ _ ht hm hJ hI
    _ = _ := by rw [hperiod]; ring

/-- Uniform continuity of the signed error in the test norm extends
convergence from a dense class. In the Sobolev application the bound is
the integration-by-parts estimate in the derivative norm. -/
theorem tendsto_signed_error_of_dense_tests {X : Type*} [PseudoMetricSpace X]
    (tests : Set X) (hDense : Dense tests) (D : ℝ → X → ℝ) {K : ℝ} (hK : 0 < K)
    (hDual : ∀ᶠ T in Filter.atTop, ∀ x y, dist (D T x) (D T y) ≤ K * dist x y)
    (hTests : ∀ q ∈ tests, Filter.Tendsto (fun T => D T q) Filter.atTop (nhds 0)) (x : X) :
    Filter.Tendsto (fun T => D T x) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq, hxq⟩ := Metric.mem_closure_iff.mp (hDense x) ((ε / 2) / K) (by positivity)
  have hd : K * dist x q < ε / 2 := by
    simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hxq
  have hqT := Metric.tendsto_nhds.mp (hTests q hq) (ε / 2) (by positivity)
  filter_upwards [hDual, hqT] with T hDT hqT'
  exact (dist_triangle _ (D T q) _).trans_lt <| by linarith [hDT x q]

end RiemannResearch.Analysis.TranslatedArgumentFold
