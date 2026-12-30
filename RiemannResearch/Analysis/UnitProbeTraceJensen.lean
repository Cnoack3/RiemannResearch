import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Power traces of a compression in a diagonalizing basis

Source: user-provided argument on the sine Fredholm energy. The weights in
the sine application are the squared moduli of a complete eigenbasis on
the Fourier band, transported to physical space. This file proves the
scalar step, taking the diagonal resolution as an explicit hypothesis.
-/

noncomputable section
open MeasureTheory Filter
namespace RiemannResearch.Analysis.UnitProbe

private theorem tangent_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (n : ℕ) :
    a ^ (n+1) + ((n : ℝ) + 1) * a ^ n * (x-a) ≤ x ^ (n+1) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    calc
      _ ≤ x * (a ^ (n+1) + ((n : ℝ) + 1) * a ^ n * (x-a)) := by
        rw [← sub_nonneg]
        have he : x * (a ^ (n+1) + ((n : ℝ) + 1) * a ^ n * (x-a)) -
            (a ^ (n+1+1) + (((n+1 : ℕ) : ℝ) + 1) * a ^ (n+1) * (x-a)) =
            ((n : ℝ) + 1) * a ^ n * (x-a)^2 := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring
        rw [he]
        exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (pow_nonneg ha _)) (sq_nonneg _)
      _ ≤ x * x ^ (n+1) := mul_le_mul_of_nonneg_left ih hx
      _ = _ := (pow_succ' x (n+1)).symm

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

private theorem integrable_weighted_power {v : α → ℝ}
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1)
    (hv : Integrable v μ) (hv₀ : ∀ x, 0 ≤ v x) (k : ℕ) :
    Integrable (fun x => g x ^ k * v x) μ := by
  refine hv.mono' ((hg.aestronglyMeasurable.pow k).mul hv.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  change ‖g x ^ k * v x‖ ≤ v x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hg₀ x) _) (hv₀ x))]
  exact mul_le_of_le_one_left (hv₀ x) (pow_le_one₀ (hg₀ x) (hg₁ x))

/-- Scalar Jensen with a normalized density. -/
theorem density_power_le {v : α → ℝ}
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1)
    (hv : Integrable v μ) (hv₀ : ∀ x, 0 ≤ v x) (hm : (∫ x, v x ∂μ) = 1)
    (k : ℕ) :
    (∫ x, g x * v x ∂μ)^k ≤ ∫ x, g x ^ k * v x ∂μ := by
  cases k with
  | zero => simp [hm]
  | succ n =>
    let a := ∫ x, g x * v x ∂μ
    let c := ((n : ℝ) + 1) * a ^ n
    have ha : 0 ≤ a := integral_nonneg (fun x => mul_nonneg (hg₀ x) (hv₀ x))
    have hgv : Integrable (fun x => g x * v x) μ := by
      simpa only [pow_one] using integrable_weighted_power hg hg₀ hg₁ hv hv₀ 1
    calc
      _ = ∫ x, c * (g x * v x) + (a^(n+1) - c*a) * v x ∂μ := by
        rw [integral_add (hgv.const_mul _) (hv.const_mul _),
          integral_const_mul, integral_const_mul, hm]
        dsimp only [a]
        ring
      _ ≤ _ := by
        refine integral_mono ((hgv.const_mul c).add (hv.const_mul _))
          (integrable_weighted_power hg hg₀ hg₁ hv hv₀ _) ?_
        intro x
        change c * (g x * v x) + (a^(n+1) - c*a) * v x ≤ g x ^ (n+1) * v x
        rw [show c * (g x * v x) + (a^(n+1) - c*a) * v x =
          (a^(n+1) + c * (g x-a)) * v x by ring]
        exact mul_le_mul_of_nonneg_right (tangent_pow (hg₀ x) ha n) (hv₀ x)

variable [Countable ι] {w : ι → α → ℝ}

/-- Exact trace on the diagonal when the pointwise spectral weights resolve unity. -/
theorem diagonal_hasSum
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    (hw : ∀ i, Integrable (w i) μ) (hw₀ : ∀ i x, 0 ≤ w i x)
    (hres : ∀ᵐ x ∂μ, HasSum (fun i => w i x) 1) :
    HasSum (fun i => ∫ x, g x * w i x ∂μ) (∫ x, g x ∂μ) := by
  have hs : ∀ᵐ x ∂μ, HasSum (fun i => g x * w i x) (g x) := by
    filter_upwards [hres] with x hx
    simpa only [mul_one] using hx.mul_left (g x)
  refine hasSum_integral_of_dominated_convergence (F := fun i x => g x * w i x)
    (fun i x => g x * w i x)
    (fun i => hg.aestronglyMeasurable.mul (hw i).aestronglyMeasurable)
    (fun i => ae_of_all _ fun x => (Real.norm_of_nonneg
      (mul_nonneg (hg₀ x) (hw₀ i x))).le) ?_ ?_ hs
  · filter_upwards [hs] with x hx
    exact hx.summable
  · refine hg.congr ?_
    filter_upwards [hs] with x hx
    exact hx.tsum_eq.symm

/-- Trace domination for every positive integer power. The sum is summable
even for an infinite basis. In an eigenbasis the left-hand summands are
the powers of the compression eigenvalues. -/
theorem compression_power_trace
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1)
    (hw : ∀ i, Integrable (w i) μ) (hw₀ : ∀ i x, 0 ≤ w i x)
    (hm : ∀ i, (∫ x, w i x ∂μ) = 1)
    (hres : ∀ᵐ x ∂μ, HasSum (fun i => w i x) 1)
    {k : ℕ} (hk : 0 < k) :
    Summable (fun i => (∫ x, g x * w i x ∂μ)^k) ∧
      (∑' i, (∫ x, g x * w i x ∂μ)^k) ≤ ∫ x, g x ^ k ∂μ := by
  have hi : Integrable (fun x => g x ^ k) μ := by
    refine hg.mono' (hg.aestronglyMeasurable.pow k) ?_
    refine ae_of_all _ fun x => ?_
    change ‖g x ^ k‖ ≤ g x
    rw [Real.norm_of_nonneg (pow_nonneg (hg₀ x) k)]
    exact pow_le_of_le_one (hg₀ x) (hg₁ x) hk.ne'
  have ht := diagonal_hasSum hi (fun x => pow_nonneg (hg₀ x) k) hw hw₀ hres
  have hle := fun i => density_power_le hg hg₀ hg₁ (hw i) (hw₀ i) (hm i) k
  have hs : Summable (fun i => (∫ x, g x * w i x ∂μ)^k) := by
    refine ht.summable.of_norm_bounded ?_
    intro i
    have hp : 0 ≤ ∫ x, g x * w i x ∂μ :=
      integral_nonneg (fun x => mul_nonneg (hg₀ x) (hw₀ i x))
    rw [Real.norm_of_nonneg (pow_nonneg hp k)]
    exact hle i
  exact ⟨hs, (hs.tsum_le_tsum hle ht.summable).trans_eq ht.tsum_eq⟩

end RiemannResearch.Analysis.UnitProbe
