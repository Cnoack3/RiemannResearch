/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.TorusCollisionReconstruction
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Uniform positive-part obstruction on consecutive blocks

We extend the cosine recovery in QuadraticSelbergHarmonic to blocks with
an arbitrary moving start. Translation rotates each nonconstant mode without
changing its norm. The test 1 + cos detects a positive atom using only
upper information about the readings.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open TorusCollisionReconstruction

def blockHarmonic (J : ℕ → ℕ) (b : ℕ → ℝ) (θ : ℝ) (M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), b (J M + j) * Real.cos (((J M + j : ℕ) : ℝ) * θ)) /
    ((M + 1 : ℕ) : ℝ)

private def blockCos (J : ℕ → ℕ) (θ : ℝ) (M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), Real.cos (((J M + j : ℕ) : ℝ) * θ)) /
    ((M + 1 : ℕ) : ℝ)

open Classical in
private theorem blockCos_limit (J : ℕ → ℕ) (θ : ℝ) :
    Tendsto (blockCos J θ) atTop (𝓝 (if Circle.exp θ = 1 then 1 else 0)) := by
  let z : ℂ := Circle.exp θ
  have hz : ‖z‖ = 1 := by simp [z]
  have hpow (n : ℕ) : (z ^ n).re = Real.cos (n * θ) := by
    change ((Circle.exp θ : ℂ) ^ n).re = _
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    simp [Complex.exp_re]
  have he (M : ℕ) : (z ^ J M * modeMean M z).re = blockCos J θ M := by
    rw [modeMean, ← mul_div_assoc, Finset.mul_sum]
    simp only [← pow_add, blockCos, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.re_sum, hpow]
  have ht : Tendsto (fun M => z ^ J M * modeMean M z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
    by_cases h : z = 1
    · simp [h]
    have hv := modeMean_tendsto z hz
    rw [if_neg h, tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
    simpa only [norm_mul, norm_pow, hz, one_pow, one_mul] using hv
  have hh := (Complex.continuous_re.tendsto _).comp ht
  have hz' : z = 1 ↔ Circle.exp θ = 1 := by
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg (fun x : Circle => (x : ℂ)) h
  simpa only [Function.comp_def, he, hz', apply_ite Complex.re,
    Complex.one_re, Complex.zero_re] using hh

private theorem block_product_limit (J : ℕ → ℕ) (θ φ : ℝ) :
    Tendsto (blockHarmonic J (fun j => Real.cos (j * θ)) φ) atTop
      (𝓝 (aliasWeight θ φ)) := by
  have h := ((blockCos_limit J (θ - φ)).add (blockCos_limit J (θ + φ))).div_const 2
  refine h.congr' (Eventually.of_forall fun M => ?_)
  unfold blockCos blockHarmonic
  rw [← add_div, ← Finset.sum_add_distrib, div_right_comm]
  rw [div_eq_mul_inv (∑ j ∈ Finset.range (M + 1),
    (Real.cos (((J M + j : ℕ) : ℝ) * (θ - φ)) +
     Real.cos (((J M + j : ℕ) : ℝ) * (θ + φ)))) 2, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

private theorem block_product_bound (J : ℕ → ℕ) (θ φ : ℝ) (M : ℕ) :
    ‖blockHarmonic J (fun j => Real.cos (j * θ)) φ M‖ ≤ 1 := by
  rw [blockHarmonic, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
    0 < ((M + 1 : ℕ) : ℝ)), div_le_iff₀ (by positivity), one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _j ∈ Finset.range (M + 1), (1 : ℝ))
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  · simp

private theorem block_interchange {ι : Type} (w θ : ι → ℝ) (hw : Summable w)
    (J : ℕ → ℕ) (φ : ℝ) (M : ℕ) :
    blockHarmonic J (fun j => ∑' i, w i * Real.cos (j * θ i)) φ M =
      ∑' i, w i * blockHarmonic J (fun j => Real.cos (j * θ i)) φ M := by
  let n := fun j : ℕ => ((J M + j : ℕ) : ℝ)
  have h (S : Finset ℕ) :
      HasSum (fun i => ∑ j ∈ S, w i * Real.cos (n j * θ i) * Real.cos (n j * φ))
        (∑ j ∈ S, (∑' i, w i * Real.cos (n j * θ i)) * Real.cos (n j * φ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((summable_cos w θ hw (J M + j)).hasSum.mul_right (Real.cos (n j * φ))).add ih
  unfold blockHarmonic
  rw [← (h (Finset.range (M + 1))).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro i
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [n, mul_assoc]

private theorem envelope_limit {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ m n, |e (m + n)| ≤ E n := by
  let E (n : ℕ) := ⨆ m : ℕ, |e (m + n)|
  obtain ⟨C, hc⟩ := he.abs.bddAbove_range
  have hb (n : ℕ) : BddAbove (Set.range (fun m : ℕ => |e (m + n)|)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hc (Set.mem_range_self (m + n))
  have hu (m n : ℕ) : |e (m + n)| ≤ E n := le_ciSup (hb n) m
  refine ⟨E, tendsto_order.mpr ⟨?_, ?_⟩, hu⟩
  · intro b h
    exact Eventually.of_forall fun n => h.trans_le ((abs_nonneg _).trans (hu 0 n))
  · intro b h
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (he.abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using half_pos h :
        |(0 : ℝ)| < b / 2)))
    filter_upwards [eventually_ge_atTop N] with n hn
    apply lt_of_le_of_lt _ (half_lt_self h)
    exact ciSup_le fun m => (hN (m + n) (hn.trans (Nat.le_add_left _ _))).le

/-- Harmonic recovery is unchanged when each block has a different starting index. -/
theorem block_harmonic_limit {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0))
    (J : ℕ → ℕ) (φ : ℝ) :
    Tendsto (blockHarmonic J b φ) atTop (𝓝 (∑' i, w i * aliasWeight (θ i) φ)) := by
  let a := fun j : ℕ => ∑' i, w i * Real.cos (j * θ i)
  have hm : Tendsto (blockHarmonic J a φ) atTop (𝓝 (∑' i, w i * aliasWeight (θ i) φ)) := by
    have hd : ∀ᶠ M : ℕ in atTop, ∀ i, ‖w i * blockHarmonic J
        (fun j => Real.cos (j * θ i)) φ M‖ ≤ |w i| := by
      refine Eventually.of_forall fun M i => ?_
      rw [norm_mul, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (block_product_bound _ _ _ _)
    exact (tendsto_tsum_of_dominated_convergence hw.abs
      (fun i => (block_product_limit J (θ i) φ).const_mul (w i)) hd).congr'
        (Eventually.of_forall fun M => (block_interchange w θ hw J φ M).symm)
  obtain ⟨E, hE, hu⟩ := envelope_limit he
  have hh : Tendsto (fun M => blockHarmonic J b φ M - blockHarmonic J a φ M)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (cesaro_zero hE)
    intro M
    dsimp only [blockHarmonic]
    rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < ((M + 1 : ℕ) : ℝ))]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hu (J M) j)
  simpa only [zero_add, sub_add_cancel] using hh.add hm

private theorem test_le_block (b : ℕ → ℝ) (φ : ℝ) (J : ℕ → ℕ) (M : ℕ) :
    blockHarmonic J b 0 M + blockHarmonic J b φ M ≤
      2 * ((∑ j ∈ Finset.range (M + 1), max (b (J M + j)) 0) / ((M + 1 : ℕ) : ℝ)) := by
  unfold blockHarmonic
  rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_zero, Real.cos_zero, mul_one]
  have ht : ∀ x y : ℝ, |y| ≤ 1 → x + x * y ≤ 2 * max x 0 := by
    intro x y hy
    have hx : x * y ≤ |x| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hy)
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]
      rw [abs_of_nonpos h] at hx
      linarith
    · rw [max_eq_left h]
      rw [abs_of_nonneg h] at hx
      linarith
  exact ht _ _ (Real.abs_cos_le_one _)

/-- A positive atom forces a quantitative positive-part lower bound in
every sufficiently long consecutive block, uniformly over all starts. -/
theorem late_blocks {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0))
    (hn : ∀ i, 0 ≤ w i) (i : ι) (hi : 0 < w i) :
    ∀ᶠ M : ℕ in atTop, ∀ J : ℕ, w i / 5 ≤
      (∑ j ∈ Finset.range (M + 1), max (b (J + j)) 0) / ((M + 1 : ℕ) : ℝ) := by
  classical
  let P (M J : ℕ) :=
    (∑ j ∈ Finset.range (M + 1), max (b (J + j)) 0) / ((M + 1 : ℕ) : ℝ)
  let J (M : ℕ) := if h : ∃ j, P M j < w i / 5 then h.choose else 0
  have hnon (φ : ℝ) (k : ι) : 0 ≤ w k * aliasWeight (θ k) φ :=
    mul_nonneg (hn k) (alias_nonneg _ _)
  have hs : Summable (fun k => w k * aliasWeight (θ k) (θ i)) :=
    Summable.of_nonneg_of_le (hnon (θ i))
      (fun k => mul_le_of_le_one_right (hn k) (alias_le_one _ _)) hw
  have hmin : w i * (1 / 2) ≤ ∑' k, w k * aliasWeight (θ k) (θ i) :=
    (mul_le_mul_of_nonneg_left (half_le_self _) hi.le).trans
      (hs.le_tsum i (fun k _ => hnon _ k))
  have hpos : 2 * (w i / 5) <
      (∑' k, w k * aliasWeight (θ k) 0) + ∑' k, w k * aliasWeight (θ k) (θ i) := by
    have hzero : 0 ≤ ∑' k, w k * aliasWeight (θ k) 0 := tsum_nonneg (hnon 0)
    linarith only [hzero, hmin, hi]
  have hlim := (block_harmonic_limit w θ hw b he J 0).add
    (block_harmonic_limit w θ hw b he J (θ i))
  filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with M hM
  intro j
  change w i / 5 ≤ P M j
  by_contra! hj
  have hbad : ∃ j, P M j < w i / 5 := ⟨j, hj⟩
  have hb : P M (J M) < w i / 5 := by
    dsimp only [J]
    rw [dif_pos hbad]
    exact hbad.choose_spec
  have hlow : 2 * (w i / 5) < 2 * P M (J M) := hM.trans_le (test_le_block b (θ i) J M)
  linarith only [hlow, hb]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.late_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms late_blocks

end RiemannResearch.Analysis.QuadraticSelbergWindow
