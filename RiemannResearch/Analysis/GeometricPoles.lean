import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cancellation for a finite sum of geometric series

Keep the complex amplitudes, including their initial phases, before
testing a pole. The principal part is computed pointwise with the usual
Lean convention for division by zero. The order concerns the punctured germ.
-/
noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.GeometricPoles

variable {ι : Type*} (s : Finset ι) (c q : ι → ℂ) (E : ℂ → ℂ)

def continuation (z : ℂ) : ℂ :=
  E z + ∑ i ∈ s, c i / (1 - q i * z)

open scoped Classical in
def amplitude (p : ℂ) : ℂ :=
  ∑ i ∈ s with q i * p = 1, c i

theorem meromorphic {p : ℂ} (h : AnalyticAt ℂ E p) :
    MeromorphicAt (continuation s c q E) p := by
  apply h.meromorphicAt.fun_add
  apply MeromorphicAt.fun_sum (G := fun i z => c i / (1 - q i * z))
  intro i _
  exact analyticAt_const.meromorphicAt.fun_div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).meromorphicAt

/-- The numerator at p is the entire alias sum. -/
theorem principal_part {p : ℂ} (h : AnalyticAt ℂ E p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A p ∧
      ∀ z, continuation s c q E z = A z + (-p * amplitude s c q p) / (z - p) := by
  classical
  let t := s.filter (fun i => ¬ q i * p = 1)
  refine ⟨fun z => E z + ∑ i ∈ t, c i / (1 - q i * z), h.fun_add ?_, ?_⟩
  · apply Finset.analyticAt_fun_sum (f := fun i z => c i / (1 - q i * z))
    intro i hi
    exact analyticAt_const.fun_div
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id))
      (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2))
  intro z
  unfold continuation amplitude
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (fun i => q i * p = 1),
    add_comm _ (∑ i ∈ t, c i / (1 - q i * z)), ← add_assoc,
    Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := (Finset.mem_filter.mp hi).2
  have hp : p ≠ 0 := right_ne_zero_of_mul_eq_one he
  have he' : -p * (1 - q i * z) = z - p := by
    linear_combination z * he
  rw [← he', mul_div_mul_left _ _ (neg_ne_zero.mpr hp)]

theorem cancellation {p : ℂ} (h : AnalyticAt ℂ E p) :
    (amplitude s c q p = 0 → AnalyticAt ℂ (continuation s c q E) p) ∧
    (amplitude s c q p ≠ 0 → meromorphicOrderAt (continuation s c q E) p = -1) := by
  obtain ⟨A,hA,he⟩ := principal_part s c q E h
  constructor
  · intro h0
    rw [show continuation s c q E = A from funext fun z => by simp [he, h0]]
    exact hA
  intro hn
  have hp : p ≠ 0 := by
    rintro rfl
    simp [amplitude] at hn
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by simp]
  apply (meromorphicOrderAt_eq_int_iff (meromorphic s c q E h)).mpr
  refine ⟨fun z => (z - p) * A z + -p * amplitude s c q p,
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul hA).fun_add analyticAt_const,
    by simpa using mul_ne_zero (neg_ne_zero.mpr hp) hn, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - p ≠ 0 := sub_ne_zero.mpr hz
  rw [he, zpow_neg_one, smul_eq_mul]
  field_simp

#print axioms principal_part
#print axioms cancellation

end RiemannResearch.Analysis.GeometricPoles
