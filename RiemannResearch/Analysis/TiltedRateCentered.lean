import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The finite collision-weighted decomposition from Mixed Research Program PO-01, paper-204.
The estimate is valid for arbitrary nonnegative weights and preserves each occurrence.
-/

open scoped BigOperators
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate

theorem rate_centered_l2
    {ι : Type*} (I : Finset ι)
    (mu a r : ι → ℝ) (N rX s q : ℝ)
    (hN : 0 < N) (hmu : ∀ i ∈ I, 0 ≤ mu i) :
    Real.sqrt ((1/N) * ∑ i ∈ I, mu i * (a i * r i - s * (1+q))^2)
      ≤ Real.sqrt ((1/N) * ∑ i ∈ I, mu i * ((a i-rX)*r i)^2)
        + |rX-s| * Real.sqrt ((1/N) * ∑ i ∈ I, mu i * (r i)^2)
        + |s| * Real.sqrt ((1/N) * ∑ i ∈ I, mu i * (r i-(1+q))^2) := by
  classical
  let V (f : ι → ℝ) : EuclideanSpace ℝ (↥I) :=
    WithLp.toLp 2 (fun i : ↥I => Real.sqrt ((1/N) * mu i) * f i)
  have hv (f : ι → ℝ) :
      ‖V f‖ = Real.sqrt ((1/N) * ∑ i ∈ I, mu i * (f i)^2) := by
    rw [EuclideanSpace.norm_eq, Finset.mul_sum]
    congr 1
    calc
      ∑ i : ↥I, ‖(V f) i‖ ^ 2 =
          ∑ i : ↥I, (1/N) * (mu i * (f i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        change ‖Real.sqrt ((1/N) * mu i) * f i‖ ^ 2 =
          (1/N) * (mu i * (f i)^2)
        rw [Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (mul_nonneg (by positivity) (hmu i i.property))]
        ring
      _ = _ := by
        have ha : I.attach = (Finset.univ : Finset ↥I) := by
          ext i
          simp
        rw [← ha]
        exact Finset.sum_attach I (fun i : ι => (1/N) * (mu i * (f i)^2))
  have he : V (fun i => a i * r i - s * (1+q)) =
      V (fun i => (a i-rX)*r i) + (rX-s) • V r +
        s • V (fun i => r i-(1+q)) := by
    ext i
    change Real.sqrt ((1/N) * mu i) * (a i * r i - s * (1+q)) =
      Real.sqrt ((1/N) * mu i) * ((a i-rX)*r i) +
      (rX-s) * (Real.sqrt ((1/N) * mu i) * r i) +
      s * (Real.sqrt ((1/N) * mu i) * (r i-(1+q)))
    ring
  simp only [← hv, he, ← Real.norm_eq_abs, ← norm_smul]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.rate_centered_l2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate_centered_l2

/-- A uniform error on the marks bounds the weighted second moment of the
rate-centered response, with every occurrence weight retained (PO-01, paper-228). -/
theorem rate_fluctuation_le {ι : Type*} (I : Finset ι) (w a r : ι → ℝ)
    (c δ : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : ∀ i ∈ I, |a i - c| ≤ δ) :
    (∑ i ∈ I, w i * ((a i-c)*r i)^2) ≤ δ^2 * (∑ i ∈ I, w i * (r i)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hs : (a i - c)^2 ≤ δ^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2
  have hwr : 0 ≤ w i * r i ^ 2 := mul_nonneg (hw i hi) (sq_nonneg _)
  calc
    w i * ((a i-c)*r i)^2 = (a i-c)^2 * (w i * r i ^ 2) := by ring
    _ ≤ δ^2 * (w i * r i ^ 2) := mul_le_mul_of_nonneg_right hs hwr

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.rate_fluctuation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate_fluctuation_le

end RiemannResearch.Analysis.TiltedPrimeOrdinate
