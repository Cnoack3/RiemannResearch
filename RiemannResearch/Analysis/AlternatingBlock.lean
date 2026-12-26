import RiemannResearch.Analysis.AlternatingPairResidual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# A binomial average of the actual alternating tests

The finite and integral identities precede the limit theorem. The only
arithmetic hypothesis of the latter is a common signed moment representation.
There is no termwise estimate for the alternating tests here.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology

namespace RiemannResearch.Analysis.AlternatingBlock
open AlternatingPairResidual

def block (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ)^n * ∑ i ∈ range (2 * n + 1), ((2 * n).choose i : ℝ) * a (n+i)

theorem unit_peak {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(-x) * (1-x)^2 / 4| ≤ 1/27 := by
  have hx0 := hx.1
  have hx1 := hx.2
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hx0, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : 0 ≤ (4-3*x) * (1-3*x)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem block_integral (μ : Measure ℝ) (w : ℝ → ℝ)
    (hi : ∀ i : ℕ, Integrable (fun x => (-x)^i * w x) μ) (n : ℕ) :
    block (fun k => ∫ x, (-x)^k * w x ∂μ) n =
    ∫ x, ((-x) * (1-x)^2 / 4)^n * w x ∂μ := by
  have hni (i : ℕ) : Integrable (fun x => (-x)^i * ((-x)^n * w x)) μ := by
    simp_rw [← mul_assoc, ← pow_add]
    exact hi (i+n)
  unfold block
  have he (i : ℕ) (x : ℝ) : (-x)^(n+i) * w x = (-x)^i * ((-x)^n * w x) := by
    rw [Nat.add_comm, pow_add, mul_assoc]
  simp_rw [he]
  rw [binomial_identity μ _ hni, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pow_mul, div_pow, mul_pow]
  ring

theorem block_bound (μ : Measure ℝ) (w : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hw : Integrable w μ)
    (hi : ∀ i : ℕ, Integrable (fun x => (-x)^i * w x) μ) (n : ℕ) :
    |block (fun k => ∫ x, (-x)^k * w x ∂μ) n| ≤
      (1 / 27 : ℝ)^n * ∫ x, |w x| ∂μ := by
  rw [block_integral μ w hi, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.abs.const_mul _) ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (unit_peak hx) n) (abs_nonneg _)

/-- The common height subsequence is crucial. The conclusion applies to
the actual finite sums once their spectral representation is supplied. -/
theorem arithmetic_block (T : ℕ → ℝ) (s : ℕ → Finset ℕ) (R : ℕ → ℕ) (χ : ℝ → ℝ)
    (μ : Measure ℝ) (w : ℝ → ℝ) (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1)
    (hw : Integrable w μ)
    (hi : ∀ i : ℕ, Integrable (fun x => (-x)^i * w x) μ)
    (hlim : ∀ i : ℕ, Tendsto (fun m => arithmeticTest (s m) (T m) χ (R m) i)
      atTop (𝓝 (∫ x, (-x)^i * w x ∂μ))) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, |block (arithmeticTest (s m) (T m) χ (R m)) n| ≤
      (1 / 27 : ℝ)^n * (∫ x, |w x| ∂μ) + ε := by
  have ht : Tendsto (fun m => block (arithmeticTest (s m) (T m) χ (R m)) n)
      atTop (𝓝 (block (fun k => ∫ x, (-x)^k * w x ∂μ) n)) := by
    unfold block
    exact tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hlim (n+i)))
  have h := (block_bound μ w hs hw hi n).trans_lt
    (lt_add_of_pos_right _ hε)
  exact (ht.abs.eventually (gt_mem_nhds h)).mono (fun _ hv => le_of_lt hv)

end RiemannResearch.Analysis.AlternatingBlock
