import RiemannResearch.Analysis.HilbertSignedCompression
import RiemannResearch.Analysis.GramWindowTraceLimit
import RiemannResearch.Analysis.MarkedIntegralCauchy
import Mathlib.Tactic

/-! # Quantitative comparison of Gram window operators
Finite Bessel on each kernel section pays the square root of the test rank.
A vector-valued polynomial approximant controls the positive model tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace RiemannResearch.Analysis.GramWindow
open HilbertNuclear
variable {X F G : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem sqint_lp (f : Space μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa using MarkedIntegralCauchy.integral_norm_sq_eq_toLp_norm_sq (Lp.memLp f)

private theorem sq_integrable {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)

private theorem integral_upper {f : X → ℝ} {C : ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ᵐ x ∂μ, f x ≤ C) : (∫ x, f x ∂μ) ≤ C * μ.real univ := by
  refine (le_abs_self _).trans ?_
  simpa only [← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (h.mono fun x hx => (Real.norm_of_nonneg (hf x)).le.trans hx)

/-- Hilbert--Schmidt error tested on any finite orthonormal family. The kernel
bound is written in the order needed by the synthesis inner product. -/
theorem kernel_test_energy {ι : Type*} [Fintype ι]
    {v : X → F} {u : X → G} (hv : MemLp v 2 μ) (hu : MemLp u 2 μ)
    (b : ι → Space μ) (hb : Orthonormal ℂ b) {e : ℝ} (he : 0 ≤ e)
    (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖inner ℂ (v y) (v x) - inner ℂ (u y) (u x)‖ ≤ e) :
    ∑ i, ‖(operator hv - operator hu) (b i)‖ ^ 2 ≤ (μ.real univ * e) ^ 2 := by
  classical
  let S := synthesis (hv.toLp v)
  let T := synthesis (hu.toLp u)
  let D := operator hv - operator hu
  let s := fun x => S (v x) - T (u x)
  have hs : ∀ᵐ x ∂μ, ‖s x‖ ^ 2 ≤ e ^ 2 * μ.real univ := by
    filter_upwards [hk] with x hx
    rw [← sqint_lp]
    apply integral_upper (fun _ => sq_nonneg _)
    filter_upwards [hx, synthesis_ae hv (v x), synthesis_ae hu (u x),
      Lp.coeFn_sub (S (v x)) (T (u x))] with y hy hyv hyu hys
    change ‖(S (v x) - T (u x) : Space μ) y‖ ^ 2 ≤ _
    rw [hys, Pi.sub_apply, hyv, hyu]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hrep (i : ι) : ∀ᵐ x ∂μ, (D (b i)) x = inner ℂ (s x) (b i) := by
    filter_upwards [synthesis_ae hv (S.adjoint (b i)), synthesis_ae hu (T.adjoint (b i)),
      Lp.coeFn_sub (operator hv (b i)) (operator hu (b i))] with x hvx hux hdx
    change ((operator hv (b i) - operator hu (b i) : Space μ) x) = _
    rw [hdx, Pi.sub_apply]
    change (S (S.adjoint (b i))) x - (T (T.adjoint (b i))) x = _
    rw [hvx, hux, S.adjoint_inner_right, T.adjoint_inner_right, inner_sub_left]
  have bound : ∀ᵐ x ∂μ, ∑ i, ‖(D (b i)) x‖ ^ 2 ≤ e ^ 2 * μ.real univ := by
    filter_upwards [hs, ae_all_iff.2 hrep] with x hx hix
    simp only [hix, norm_inner_symm (s x)]
    exact (hb.sum_inner_products_le (s := Finset.univ) (s x)).trans hx
  calc
    _ = ∫ x, ∑ i, ‖(D (b i)) x‖ ^ 2 ∂μ := by
      rw [integral_finsetSum _ (fun i _ => sq_integrable (Lp.memLp (D (b i))))]
      simp only [sqint_lp, D]
    _ ≤ (e ^ 2 * μ.real univ) * μ.real univ := by
      exact integral_upper (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) bound
    _ = _ := by ring

/-- Sum of singular column costs in one spatial test basis. -/
theorem kernel_test_cost (V : Submodule ℂ (Space μ)) [FiniteDimensional ℂ V]
    {v : X → F} {u : X → G} (hv : MemLp v 2 μ) (hu : MemLp u 2 μ)
    {e : ℝ} (he : 0 ≤ e)
    (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖inner ℂ (v y) (v x) - inner ℂ (u y) (u x)‖ ≤ e) :
    ∑ i, ‖(operator hv - operator hu) (testVec V i)‖ ≤
      Real.sqrt (Module.finrank ℂ V) * (μ.real univ * e) := by
  let f := fun i => ‖(operator hv - operator hu) (testVec V i)‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin (Module.finrank ℂ V) => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hz := kernel_test_energy hv hu _ (testVec_orthonormal V) he hk
  have h' := hcs.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  have hs := Real.sq_sqrt (Nat.cast_nonneg (Module.finrank ℂ V) : 0 ≤ (Module.finrank ℂ V : ℝ))
  change (∑ i, f i) ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, hs]
  exact h'

/-- A polynomial row approximation whose synthesis takes values in V gives a
tail bound by its integrated squared error. -/
theorem model_tail_le {κ : Type*} [Countable κ] (d : HilbertBasis κ ℂ G)
    (V : Submodule ℂ (Space μ)) [FiniteDimensional ℂ V]
    {u p : X → G} (hu : MemLp u 2 μ) (hp : MemLp p 2 μ)
    (hspan : ∀ a, synthesis (hp.toLp p) a ∈ V) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) - (finiteTrace V (operator hu)).re ≤
      ∫ x, ‖u x - p x‖ ^ 2 ∂μ := by
  let U := synthesis (hu.toLp u)
  let P := synthesis (hp.toLp p)
  let hr := hu.sub hp
  let C := synthesis (hr.toLp (u - p))
  have hc (a : G) : C a = U a - P a := by
    apply Lp.ext
    filter_upwards [synthesis_ae hr a, synthesis_ae hu a, synthesis_ae hp a,
      Lp.coeFn_sub (U a) (P a)] with x h1 h2 h3 h4
    change (C a) x = (U a - P a : Space μ) x
    calc
      (C a) x = inner ℂ (u x - p x) a := h1
      _ = inner ℂ (u x) a - inner ℂ (p x) a := inner_sub_left _ _ _
      _ = (U a) x - (P a) x := congrArg₂ (fun v w : ℂ => v - w) h2.symm h3.symm
      _ = (U a - P a : Space μ) x := h4.symm
  have hs := (orthogonal_block_mass V (fun i => U (d i))
    (column_mass d hu) (column_expansion d hu)).1
  have hb : HasSum (fun i => ‖C (d i)‖ ^ 2) (∫ x, ‖u x - p x‖ ^ 2 ∂μ) :=
    column_mass d hr
  rw [← hs.tsum_eq, ← hb.tsum_eq]
  apply Summable.tsum_le_tsum _ hs.summable hb.summable
  intro i
  change ‖Vᗮ.starProjection (U (d i))‖ ^ 2 ≤ ‖C (d i)‖ ^ 2
  have hzero : Vᗮ.starProjection (P (d i)) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr (hspan _),
      sub_self]
  rw [hc, ← sub_zero (Vᗮ.starProjection (U (d i))), ← hzero, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (Vᗮ.norm_starProjection_apply_le _) 2

/-- A quantitative rate for the actual two Gram operators, given a rank-m
spatial approximant of the limiting rows. -/
theorem polynomial_comparison {ι κ : Type*} [Countable ι] [Countable κ]
    (a : HilbertBasis ι ℂ F) (b : HilbertBasis κ ℂ G)
    (V : Submodule ℂ (Space μ)) [FiniteDimensional ℂ V]
    {v : X → F} {u p : X → G} (hv : MemLp v 2 μ) (hu : MemLp u 2 μ) (hp : MemLp p 2 μ)
    (hspan : ∀ f, synthesis (hp.toLp p) f ∈ V) {m : ℕ} (hr : Module.finrank ℂ V ≤ m)
    {e t : ℝ} (he : 0 ≤ e)
    (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖inner ℂ (v y) (v x) - inner ℂ (u y) (u x)‖ ≤ e)
    (hd : ∀ᵐ x ∂μ, |‖v x‖ ^ 2 - ‖u x‖ ^ 2| ≤ e)
    (ht : (∫ x, ‖u x - p x‖ ^ 2 ∂μ) ≤ t) :
    traceNorm (operator hv - operator hu) ≤ ENNReal.ofReal
      (μ.real univ * e + 3 * (Real.sqrt m * (μ.real univ * e)) + 2 * t) := by
  apply signed_compression_le V _ _ (column_mass a hv) (column_expansion a hv)
    (column_mass b hu) (column_expansion b hu)
  · intro x y
    change inner ℂ x (operator hv y - operator hu y) = inner ℂ (operator hv x - operator hu x) y
    rw [inner_sub_right, inner_sub_left]
    have h1 := (operator_isPositive hv).isSelfAdjoint
    have h2 := (operator_isPositive hu).isSelfAdjoint
    rw [← (operator hv).adjoint_inner_left, ← (operator hu).adjoint_inner_left]
    simp only [show (operator hv).adjoint = operator hv from h1,
      show (operator hu).adjoint = operator hu from h2]
  · rw [← integral_sub (sq_integrable hv) (sq_integrable hu)]
    have hdiag : ∀ᵐ x ∂μ, ‖‖v x‖ ^ 2 - ‖u x‖ ^ 2‖ ≤ e := by
      simpa only [Real.norm_eq_abs] using hd
    simpa only [Real.norm_eq_abs, mul_comm e (μ.real univ)] using
      (norm_integral_le_of_norm_le_const (μ := μ) hdiag)
  · exact (kernel_test_cost V hv hu he hk).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast hr)) (by positivity))
  · exact (model_tail_le b V hu hp hspan).trans ht

end RiemannResearch.Analysis.GramWindow
