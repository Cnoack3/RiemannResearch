/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RootedPalmFinite
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.SineFredholmSmallWidth
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness
import Lean.Elab.Tactic.Omega
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# From rooted zeta correlations to the reduced Palm Laplace functional

Source: user-provided argument in *Tilted Energy and the Five Goals*,
§4.1, equation (4.1). The coordinates and ordered tests are those of
`UnifiedPrimeOrdinate`. The first-coordinate Schur complement is taken
in `SineFredholmSmallWidth`. The two fixed-order bounds are passed to the
limit as in `PrimeCountingWindow.unfoldedVoid_of_factorialMoments`.

Only diagonal tensor tests of the specified mark are used for each Laplace
functional. No uniform estimate over the order or simplicity assumption
is required. No assertion about unrooted sampling is made here.
-/

noncomputable section
open Finset Filter MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.RootedPalm
open ActualZeroOrdinate UnifiedPrimeOrdinate PrimeCountingWindow
open RiemannResearch.RH.Pareto.ResidueMellin

theorem schur {k : ℕ} (x : Fin k → ℝ) :
    sineDensity x = (Matrix.of fun i j => reducedSineKernel (x i) (x j)).det := by
  change (stationarySineGram (Fin.cons (0 : ℝ) x)).det = _
  rw [stationarySineGram_det_succ]
  simp

/-- The test space C_c⁺(ℝ). -/
structure LaplaceTest where
  g : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ g x
  continuous : Continuous g
  compact : HasCompactSupport g

namespace LaplaceTest

variable (u : LaplaceTest)

/-- The weight for inclusion-exclusion. -/
def h (x : ℝ) : ℝ := 1 - Real.exp (-u.g x)

theorem h_mem (x : ℝ) : u.h x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (u.nonneg x))),
   sub_le_self _ (Real.exp_pos _).le⟩

theorem h_continuous : Continuous u.h :=
  continuous_const.sub (Real.continuous_exp.comp u.continuous.neg)

theorem h_compact : HasCompactSupport u.h :=
  u.compact.comp_left (g := fun t : ℝ => 1 - Real.exp (-t)) (by simp)

/-- Equal factors suffice. The empty product lives on the one-point space ℝ⁰. -/
def tensor (k : ℕ) : Probe where
  k := k
  f x := ∏ i, u.h (x i)
  positive x := prod_nonneg (fun i _ => (u.h_mem (x i)).1)
  continuous := continuous_finsetProd _ (fun i _ => u.h_continuous.comp (continuous_apply i))
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin k => u.h_compact)
    intro x hx i _
    apply subset_closure
    change u.h (x i) ≠ 0
    intro hi
    exact hx (prod_eq_zero (mem_univ i) hi)

/-- L¹ norm, using the nonnegativity of h. -/
def mass : ℝ := ∫ x, u.h x

theorem mass_nonneg : 0 ≤ u.mass := integral_nonneg fun x => (u.h_mem x).1

theorem mass_eq_integral_norm : u.mass = ∫ x, ‖u.h x‖ := by
  unfold mass
  exact integral_congr_ae (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (u.h_mem x).1).symm)

theorem tensor_integral (k : ℕ) :
    (∫ x : Fin k → ℝ, ∏ i, u.h (x i)) = u.mass ^ k := by
  simpa only [Fintype.card_fin, mass] using
    (integral_fintype_prod_volume_eq_pow (ι := Fin k) u.h)

/-- The unsigned k-point integral, before division by k factorial. -/
def palmIntegral (k : ℕ) : ℝ :=
  ∫ x : Fin k → ℝ, (∏ i, u.h (x i)) *
    (Matrix.of fun i j => reducedSineKernel (x i) (x j)).det

theorem target_eq (k : ℕ) : target (u.tensor k) = u.palmIntegral k := by
  change (∫ x : Fin k → ℝ, (∏ i, u.h (x i)) * sineDensity x) = _
  simp only [schur, palmIntegral]

@[simp] theorem palmIntegral_zero : u.palmIntegral 0 = 1 := by
  have he : u.palmIntegral 0 = ∫ x : Fin 0 → ℝ, ∏ i, u.h (x i) := by
    unfold palmIntegral
    simp
  rw [he, tensor_integral, pow_zero]

theorem tensor_integrable (k : ℕ) :
    Integrable (fun x : Fin k → ℝ => ∏ i, u.h (x i)) :=
  Integrable.fintype_prod (f := fun _ : Fin k => u.h) (μ := fun _ => volume)
    (fun _ => u.h_continuous.integrable_of_hasCompactSupport u.h_compact)

/-- The determinant-weighted integrand is genuinely integrable at every order. -/
theorem palm_integrable (k : ℕ) :
    Integrable (fun x : Fin k → ℝ => (∏ i, u.h (x i)) *
      (Matrix.of fun i j => reducedSineKernel (x i) (x j)).det) := by
  have hc : Continuous (fun x : Fin k → ℝ =>
      (Matrix.of fun i j => reducedSineKernel (x i) (x j)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply, reducedSineKernel]
    fun_prop
  have ht : Continuous (fun x : Fin k → ℝ => ∏ i, u.h (x i)) := (u.tensor k).continuous
  refine (u.tensor_integrable k).mono (ht.mul hc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hd : 0 ≤ sineDensity x ∧ sineDensity x ≤ 1 :=
    stationarySineGram_det_bounds (Fin.cons (0 : ℝ) x)
  simp only [norm_mul, ← schur, Real.norm_eq_abs, abs_of_nonneg hd.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hd.2

theorem palmIntegral_bounds (k : ℕ) :
    u.palmIntegral k ∈ Set.Icc 0 (u.mass ^ k) := by
  rw [← target_eq, ← tensor_integral]
  have hd (x : Fin k → ℝ) : 0 ≤ sineDensity x ∧ sineDensity x ≤ 1 :=
    stationarySineGram_det_bounds (Fin.cons (0 : ℝ) x)
  have hp (x : Fin k → ℝ) : 0 ≤ ∏ i, u.h (x i) := (u.tensor k).positive x
  change (∫ x : Fin k → ℝ, (∏ i, u.h (x i)) * sineDensity x) ∈ _
  have hi : Integrable (fun x : Fin k → ℝ => (∏ i, u.h (x i)) * sineDensity x) := by
    simp only [schur]
    exact u.palm_integrable k
  exact ⟨integral_nonneg fun x => mul_nonneg (hp x) (hd x).1,
    integral_mono hi (u.tensor_integrable k)
      (fun x => mul_le_of_le_one_right (hp x) (hd x).2)⟩

/-- A single term, with the sign left out. -/
def coefficient (k : ℕ) : ℝ := u.palmIntegral k / k.factorial

theorem coefficient_bounds (k : ℕ) :
    u.coefficient k ∈ Set.Icc 0 (u.mass ^ k / k.factorial) := by
  have hd : 0 ≤ (k.factorial : ℝ) := by positivity
  exact ⟨div_nonneg (u.palmIntegral_bounds k).1 hd,
    div_le_div_of_nonneg_right (u.palmIntegral_bounds k).2 hd⟩

theorem summable_coefficient : Summable u.coefficient := by
  apply (Real.summable_pow_div_factorial u.mass).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (u.coefficient_bounds k).1]
  exact (u.coefficient_bounds k).2

/-- Reduced sine Fredholm expansion in (4.1). -/
def fredholm : ℝ := ∑' k, (-1 : ℝ)^k * u.coefficient k

theorem summable_signed : Summable (fun k => (-1 : ℝ)^k * u.coefficient k) := by
  apply u.summable_coefficient.norm.of_norm_bounded
  intro k
  simp [norm_mul]

end LaplaceTest

/-- The normalized signed coordinate of another occurrence from i. -/
def gap (T : ℝ) (i j : Copies T) : ℝ :=
  Real.log T / (2 * Real.pi) * (copyOrdinate T j - copyOrdinate T i)

open Classical in
/-- Remove exactly one occurrence, including at an ordinate with multiplicity. -/
def cloud (T : ℝ) (i : Copies T) : Measure ℝ :=
  ∑ j ∈ univ.erase i, Measure.dirac (gap T i j)

open Classical in
theorem cloud_integral (T : ℝ) (i : Copies T) (g : ℝ → ℝ) :
    (∫ x, g x ∂cloud T i) = ∑ j ∈ univ.erase i, g (gap T i j) := by
  unfold cloud
  rw [integral_finsetSum_measure (f := g) (μ := fun j => Measure.dirac (gap T i j))
    (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

namespace LaplaceTest

variable (u : LaplaceTest)

/-- Uniform average over root labels when N(T) > 0. -/
def laplace (T : ℝ) : ℝ :=
  (∑ i : Copies T, Real.exp (-(∫ x, u.g x ∂cloud T i))) / Ncount 0 T

open Classical in
theorem laplace_product (T : ℝ) :
    u.laplace T =
      (∑ i : Copies T, ∏ j ∈ univ.erase i, (1 - u.h (gap T i j))) / Ncount 0 T := by
  unfold laplace
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [cloud_integral, ← sum_neg_distrib, Real.exp_sum]
  simp only [h, sub_sub_cancel]

open Classical in
/-- Unordered k-subsets at root i. -/
def localCoeff (T : ℝ) (i : Copies T) (k : ℕ) : ℝ :=
  ∑ t ∈ (univ.erase i).powersetCard k, ∏ j ∈ t, u.h (gap T i j)

open Classical in
/-- Fixing the root turns global injectivity into injectivity away from that label. -/
theorem split_root (T : ℝ) (k : ℕ) :
    (∑ v ∈ tuples (u.tensor k) T, test (u.tensor k) T v) =
      ∑ i : Copies T, ∑ f : Fin k → Copies T,
        if Function.Injective f ∧ ∀ j, f j ∈ univ.erase i then
          ∏ j, u.h (gap T i (f j)) else 0 := by
  unfold tuples
  rw [sum_filter]
  change (∑ v : Fin (k+1) → Copies T, if Function.Injective v then
    (∏ j : Fin k, u.h (gap T (v 0) (v j.succ))) else 0) = _
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => Copies T), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun f _ => ?_
  change (if Function.Injective (Fin.cons i f : Fin (k+1) → Copies T) then
    (∏ j : Fin k, u.h (gap T ((Fin.cons i f : Fin (k+1) → Copies T) 0)
      ((Fin.cons i f : Fin (k+1) → Copies T) j.succ))) else 0) = _
  simp [Fin.cons_injective_iff, Set.mem_range, and_comm]

/-- The empirical coefficient B_k/k!, still at a finite height. -/
def empirical (T : ℝ) (k : ℕ) : ℝ := bulk (u.tensor k) T / k.factorial

theorem empirical_eq (T : ℝ) (k : ℕ) :
    u.empirical T k = (∑ i : Copies T, u.localCoeff T i k) / Ncount 0 T := by
  classical
  have he (i : Copies T) := ordered_sum (univ.erase i) (fun j => u.h (gap T i j)) k
  unfold empirical bulk localCoeff
  rw [split_root]
  simp_rw [he]
  rw [← mul_sum, div_right_comm, mul_div_cancel_left₀ _ (by positivity : (k.factorial : ℝ) ≠ 0)]

/-- Exact averaging of the alternating partial sums. -/
theorem partial_eq (T : ℝ) (k : ℕ) :
    (∑ j ∈ range k, (-1 : ℝ)^j * u.empirical T j) =
      (∑ i : Copies T, ∑ j ∈ range k, (-1 : ℝ)^j * u.localCoeff T i j) / Ncount 0 T := by
  simp_rw [empirical_eq, ← mul_div_assoc, mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Signed Bonferroni estimate. The first omitted order controls the
entire remainder, even when k exceeds the cloud size. -/
theorem bonferroni (T : ℝ) (k : ℕ) :
    (-1 : ℝ)^k * (u.laplace T - ∑ j ∈ range k, (-1 : ℝ)^j * u.empirical T j) ∈
      Set.Icc 0 (u.empirical T k) := by
  classical
  rw [laplace_product, partial_eq, empirical_eq, ← sub_div, ← sum_sub_distrib,
    ← mul_div_assoc, mul_sum]
  have hw (i : Copies T) := signed_remainder (univ.erase i) (fun j => u.h (gap T i j))
    (fun j => u.h_mem (gap T i j)) k
  exact ⟨div_nonneg (sum_nonneg fun i _ => (hw i).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => (hw i).2) (by positivity)⟩

/-- The odd and even truncations in the paper. -/
theorem brackets (T : ℝ) (m : ℕ) :
    (∑ j ∈ range (2*m+2), (-1 : ℝ)^j * u.empirical T j) ≤ u.laplace T ∧
    u.laplace T ≤ ∑ j ∈ range (2*m+1), (-1 : ℝ)^j * u.empirical T j := by
  have he := (u.bonferroni T (2*m+1)).1
  have ho := (u.bonferroni T (2*m+2)).1
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul,
    neg_nonneg, sub_nonpos] at he
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, one_mul,
    sub_nonneg] at ho
  exact ⟨ho, he⟩

/-- The exact gap between the two limiting polynomials and its factorial bound. -/
theorem bracket_width (m : ℕ) :
    bonferroniCut u.coefficient (2*m) - bonferroniCut u.coefficient (2*m+1) =
      u.coefficient (2*m+1) ∧
    u.coefficient (2*m+1) ≤ u.mass^(2*m+1) / (2*m+1).factorial :=
  ⟨bonferroniCut_even_sub_odd _ _, (u.coefficient_bounds _).2⟩

theorem bracket_width_tendsto :
    Tendsto (fun m => bonferroniCut u.coefficient (2*m) -
      bonferroniCut u.coefficient (2*m+1)) atTop (𝓝 0) := by
  simp_rw [bonferroniCut_even_sub_odd]
  exact u.summable_coefficient.tendsto_atTop_zero.comp
    (show Tendsto (fun m : ℕ => 2*m+1) atTop atTop from
      tendsto_atTop_atTop.mpr fun M => ⟨M, fun m hm => by omega⟩)

/-- Only the diagonal product probes for this particular test are needed.
The truncation order is chosen before passing to large heights. -/
theorem tendsto_of_tensors
    (hc : ∀ k, Tendsto (bulk (u.tensor k)) atTop (𝓝 (target (u.tensor k)))) :
    Tendsto u.laplace atTop (𝓝 u.fredholm) := by
  have hm (k : ℕ) : Tendsto (fun T => u.empirical T k) atTop (𝓝 (u.coefficient k)) := by
    unfold coefficient
    rw [← target_eq]
    exact (hc k).div_const _
  have ht (m : ℕ) : Tendsto (fun T => bonferroniCut (u.empirical T) m)
      atTop (𝓝 (bonferroniCut u.coefficient m)) :=
    tendsto_finsetSum _ fun k _ => (hm k).const_mul _
  have inds (b : ℕ) : Tendsto (fun m : ℕ => 2*m + b) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro M
    exact ⟨M, fun m hm => by omega⟩
  have hp := u.summable_signed.hasSum.tendsto_sum_nat
  have ho : Tendsto (fun m => bonferroniCut u.coefficient (2*m+1)) atTop (𝓝 u.fredholm) :=
    hp.comp (inds 2)
  have he : Tendsto (fun m => bonferroniCut u.coefficient (2*m)) atTop (𝓝 u.fredholm) :=
    hp.comp (inds 1)
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨m, hm'⟩ := (ho.eventually_const_lt hz).exists
    filter_upwards [(ht _).eventually_const_lt hm'] with T hT
    exact hT.trans_le (u.brackets T m).1
  · intro z hz
    obtain ⟨m, hm'⟩ := (he.eventually_lt_const hz).exists
    filter_upwards [(ht _).eventually_lt_const hm'] with T hT
    exact lt_of_le_of_lt (u.brackets T m).2 hT

end LaplaceTest

/-- Equation (4.1) for the reduced Palm law of the zeta occurrence process. -/
def PalmLimit : Prop := ∀ u : LaplaceTest, Tendsto u.laplace atTop (𝓝 u.fredholm)

theorem palmLimit_of_gue (hg : GUE) : PalmLimit :=
  fun u => u.tendsto_of_tensors (fun k => hg (u.tensor k))

#print axioms palmLimit_of_gue

end RiemannResearch.Analysis.RootedPalm
