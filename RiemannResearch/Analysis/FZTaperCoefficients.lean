import RiemannResearch.Analysis.FZFlatMollifier
import Mathlib.Tactic

/-!
# The precise Dirichlet coefficients of the sampled taper

The endpoint Y has weight zero. Section 4 of RH/FZPhaseSelberg.md
uses the initial interval 1 ≤ n ≤ X for coefficient cancellation.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open InghamMollifier

theorem flatMollifier_eq {X Y : ℕ} (_hx : 1 ≤ X) (hy : X < Y) (s : ℂ) :
    flatMollifier X Y s = ∑ n ∈ Finset.Icc 1 Y,
      (((Real.log Y - Real.log (max n X : ℕ)) / (Real.log Y - Real.log X) : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius n : ℂ) * Complex.exp (-s * (Real.log n : ℂ))) := by
  classical
  let a (n : ℕ) := (ArithmeticFunction.moebius n : ℂ) * Complex.exp (-s * (Real.log n : ℂ))
  have hpart (k : ℕ) (hk : k ∈ Finset.Ico X Y) :
      mollifier k s = ∑ n ∈ Finset.Icc 1 Y, if n ≤ k then a n else 0 := by
    rw [← Finset.sum_filter]
    have he : (Finset.Icc 1 Y).filter (fun n => n ≤ k) = Finset.Icc 1 k := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (Finset.mem_Ico.mp hk).2
      omega
    rw [he]
    rfl
  unfold flatMollifier
  simp_rw [Finset.sum_congr (rfl : Finset.Ico X Y = Finset.Ico X Y)
    (fun k hk => congrArg ((taperWeight X Y k : ℂ) * ·) (hpart k hk)), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).2
  have he : (Finset.Ico X Y).filter (fun k => n ≤ k) = Finset.Ico (max n X) Y := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff]
    tauto
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, he, ← Finset.sum_mul, ← Complex.ofReal_sum,
    taper_tail _ _ _ (max_le hn' hy.le)]

theorem singleTaper_eq {Y : ℕ} (hy : 1 < Y) (s : ℂ) :
    flatMollifier 1 Y s = ∑ n ∈ Finset.Icc 1 Y,
      (((Real.log Y - Real.log n) / Real.log Y : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius n : ℂ) * Complex.exp (-s * (Real.log n : ℂ))) := by
  rw [flatMollifier_eq le_rfl hy]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [max_eq_left (Finset.mem_Icc.mp hn).1, Nat.cast_one, Real.log_one, sub_zero]

#print axioms flatMollifier_eq

end RiemannResearch.Analysis.FZInterval
