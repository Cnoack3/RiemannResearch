/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GLSSAlternativeZeroBin

/-!
# The weak-density argument for horizontal multiplicity

Goldston–Lee–Schettler–Suriajaya, Part II, https://arxiv.org/abs/2507.06823,
Theorems 2–4 and equations (1.18), (AH1), (AH2). We use the fixed-M
consequences of these three estimates. Theorem 2 derives (1.18) under
AH-Pairs. Its analytic proof is an external input here. The two weak-density
estimates are conjectural. All limits in T are taken before M increases.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GLSSAlternative

open ActualZeroCollisionCertificate

/-- Here j = 0 represents the pair of bins centered on 1/2 and 1. -/
def adjacentBinError (T : ℝ) (j : ℕ) : ℝ :=
  pairBinDensity T ((j : ℝ) + 1/2) + pairBinDensity T ((j : ℝ) + 1) -
    (1 - 2 / (Real.pi^2 * (2 * (j : ℝ) + 1)^2))

def halfBinSum (T : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, pairBinDensity T ((j : ℝ) + 1/2)

def weightedBinError (T : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, ((M : ℝ) - ((j : ℝ) + 1)) * adjacentBinError T j

/-- The difference of the two main terms in GLSS (1.18). The outermost
integer bin has coefficient zero, so clipping its far edge has no effect. -/
def triangleRemainder (T : ℝ) (M : ℕ) : ℝ :=
  2 * weightedBinError T M -
    ((3/2 - pairBinDensity T 0) * (M : ℝ) - halfBinSum T M)

def halfBinRemainder (T : ℝ) (M : ℕ) : ℝ :=
  halfBinSum T M - ((M : ℝ) / 2 - 1/4)

/-- At fixed M, the height-dependent error in (1.18) becomes arbitrarily
small. The constant multiplying sqrt(log M) is independent of M. -/
def PartIITriangleEstimate : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    |triangleRemainder T (2*n)| ≤ A * Real.sqrt (Real.log ((2*n : ℕ) : ℝ)) + δ

/-- The fixed-bin limit supplied by AH1. -/
def FixedAdjacentBinDensity : Prop :=
  ∀ j : ℕ, Tendsto (fun T => adjacentBinError T j) atTop (𝓝 0)

/-- The even-M estimate supplied by AH2 after taking the height large
at each fixed M. -/
def HalfBinDensityEstimate : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    |halfBinRemainder T (2*n)| ≤ B / ((2*n : ℕ) : ℝ) + δ

theorem centralBin_balance_identity (T : ℝ) (M : ℕ) :
    (pairBinDensity T 0 - 1) * (M : ℝ) =
      triangleRemainder T M - 2 * weightedBinError T M - halfBinRemainder T M + 1/4 := by
  unfold triangleRemainder halfBinRemainder
  ring

private theorem weightedBinError_tendsto (h : FixedAdjacentBinDensity) (M : ℕ) :
    Tendsto (fun T => weightedBinError T M) atTop (𝓝 0) := by
  simpa [weightedBinError] using
    (tendsto_finsetSum (Finset.range M) fun j _ => (h j).const_mul ((M : ℝ) - ((j : ℝ) + 1)))

/-- The conditional Part II zero-bin limit. No uniformity in height as M
increases is used. -/
theorem zeroBin_tendsto_of_partII_estimates (ht : PartIITriangleEstimate)
    (h1 : FixedAdjacentBinDensity) (h2 : HalfBinDensityEstimate) :
    Tendsto (fun T => pairBinDensity T 0) atTop (𝓝 1) := by
  obtain ⟨A,hA,ha⟩ := ht
  obtain ⟨B,hB,hb⟩ := h2
  let m := fun n : ℕ => ((2*n : ℕ) : ℝ)
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    exact Nat.cast_le.mpr (by omega : n ≤ 2*n)
  have he : Tendsto (fun n => A / Real.sqrt (m n) + (B+5) / m n) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm)).const_mul A).add
      ((tendsto_inv_atTop_zero.comp hm).const_mul (B+5))
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, add_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,⟨hat,hbt⟩,hm1,heps⟩ :=
    ((ha.and hb).and ((hm.eventually_ge_atTop 1).and (he.eventually_lt_const hε))).exists
  have hp : 0 < m n := zero_lt_one.trans_le hm1
  have hsp := Real.sqrt_pos.2 hp
  have hs : A * Real.sqrt (Real.log (m n)) ≤ A * Real.sqrt (m n) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hp).trans
      (by linarith))) hA
  have hh : B / m n ≤ B := div_le_self hB hm1
  have hdiv : m n / Real.sqrt (m n) = Real.sqrt (m n) := by
    apply (div_eq_iff hsp.ne').2
    simpa [pow_two] using (Real.sq_sqrt hp.le).symm
  have hscale : (A / Real.sqrt (m n) + (B+5) / m n) * m n =
      A * Real.sqrt (m n) + B + 5 := by
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    calc
      _ = A * (m n / Real.sqrt (m n)) + (B+5) := by ring
      _ = _ := by rw [hdiv]; ring
  have hw := (weightedBinError_tendsto h1 (2*n)).abs.eventually_le_const
    (by norm_num : |(0 : ℝ)| < 1)
  filter_upwards [hat 1 zero_lt_one, hbt 1 zero_lt_one, hw] with T htT hbT hwT
  obtain ⟨htl,htu⟩ := abs_le.mp htT
  obtain ⟨hbl,hbu⟩ := abs_le.mp hbT
  obtain ⟨hwl,hwu⟩ := abs_le.mp hwT
  have hmag : |(pairBinDensity T 0 - 1) * m n| ≤ A * Real.sqrt (m n) + B + 5 := by
    change |(pairBinDensity T 0 - 1) * ((2*n : ℕ) : ℝ)| ≤ _
    rw [centralBin_balance_identity, abs_le]
    change A * Real.sqrt (Real.log ((2*n : ℕ) : ℝ)) ≤ A * Real.sqrt (m n) at hs
    change B / ((2*n : ℕ) : ℝ) ≤ B at hh
    constructor <;> linarith only [htl,htu,hbl,hbu,hwl,hwu,hs,hh]
  have hu : |pairBinDensity T 0 - 1| ≤ A / Real.sqrt (m n) + (B+5) / m n := by
    by_contra! hbad
    have hlt := mul_lt_mul_of_pos_right hbad hp
    rw [hscale] at hlt
    rw [abs_mul, abs_of_pos hp] at hmag
    exact (not_lt_of_ge hmag) hlt
  simpa [Real.dist_eq] using hu.trans_lt heps

/-- From the paper's triangle estimate and its two weak-density inputs to
HMH and density-one simple critical zeros, with actual occurrence labels. -/
theorem glss_counts_of_partII_estimates (ht : PartIITriangleEstimate)
    (h1 : FixedAdjacentBinDensity) (h2 : HalfBinDensityEstimate) :
    GLSSCountAsymptotics :=
  glss_counts_of_zeroBin_tendsto (zeroBin_tendsto_of_partII_estimates ht h1 h2)

/--
info: 'RiemannResearch.Analysis.GLSSAlternative.glss_counts_of_partII_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glss_counts_of_partII_estimates

end RiemannResearch.Analysis.GLSSAlternative
