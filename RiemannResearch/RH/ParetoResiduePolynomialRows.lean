import RiemannResearch.RH.ParetoResidueBandRows
import RiemannResearch.Analysis.PlaneWavePolynomial
import RiemannResearch.Analysis.GramWindowPolynomialCompression
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Spatial polynomial test space for the actual unit band and its Palm row -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis

def bandTail (R : ℝ) (m : ℕ) : ℝ :=
  ((2 * Real.pi * R) ^ m / (m.factorial : ℝ)) ^ 2 / (2 * (m : ℝ) + 1)

theorem polynomialWindowMem {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {W : Set ℝ} {R : ℝ} (hW : W ⊆ Icc (-R) R) :
    MemLp f 2 (volume.restrict W) := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
  have h : Continuous (fun x => ‖f x‖ ^ 2) := by fun_prop
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict W) :=
    h.continuousOn.integrableOn_Icc.mono_set hW
  simpa using hi

private def coeffFun (k : ℕ) (t : ℝ) : ℂ :=
  ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * t) ^ k / (k.factorial : ℂ)

private theorem coeffMem (k : ℕ) : MemLp (coeffFun k) 2 bandMeasure :=
  polynomialWindowMem (by unfold coeffFun; fun_prop)
    (R := 1) (fun t ht => ⟨by linarith [ht.1], ht.2⟩)

private def coeff (k : ℕ) : BandSpace := (coeffMem k).toLp (coeffFun k)

def polynomialRow (m : ℕ) (a : Fin m → BandSpace) (x : ℝ) : BandSpace :=
  ∑ i, (x : ℂ) ^ i.val • a i

theorem continuous_polynomialRow (m : ℕ) (a : Fin m → BandSpace) :
    Continuous (polynomialRow m a) := by unfold polynomialRow; fun_prop

private def taylorRow (m : ℕ) := polynomialRow m (fun i => coeff i.val)

private theorem taylorRow_ae (m : ℕ) (x : ℝ) :
    ⇑(taylorRow m x) =ᵐ[bandMeasure] fun t =>
      PlaneWave.trunc (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) m t := by
  classical
  have hc (i : Fin m) : ∀ᵐ t ∂bandMeasure,
      (((x : ℂ) ^ i.val • coeff i.val : BandSpace) t) =
        (x : ℂ) ^ i.val * coeffFun i.val t := by
    filter_upwards [Lp.coeFn_smul ((x : ℂ) ^ i.val) (coeff i.val), (coeffMem i.val).coeFn_toLp]
      with t ht ht'
    change (((x : ℂ) ^ i.val • coeff i.val : BandSpace) t) = _
    rw [ht]
    change (x : ℂ) ^ i.val * (coeff i.val t) = _
    rw [show coeff i.val t = coeffFun i.val t from ht']
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m => (x : ℂ) ^ i.val • coeff i.val),
    ae_all_iff.2 hc] with t ht hct
  change (∑ i : Fin m, (x : ℂ) ^ i.val • coeff i.val : BandSpace) t = _
  rw [ht]
  simp only [hct]
  unfold PlaneWave.trunc
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [coeffFun]
  push_cast
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

private theorem band_wave_ae (x : ℝ) :
    ⇑(bandRow x) =ᵐ[bandMeasure] fun t =>
      Complex.exp ((((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * t) := by
  unfold bandRow
  apply Filter.EventuallyEq.trans (MemLp.coeFn_toLp _)
  exact ae_of_all _ fun t => by
    change Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) = _
    apply congrArg Complex.exp
    push_cast
    ring

/-- Exact integration of the angular Taylor bound saves the factor 2m+1. -/
theorem bandRow_taylor_sq (m : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖bandRow x - taylorRow m x‖ ^ 2 ≤ bandTail R m := by
  let a := (2 * Real.pi * R) ^ m / (m.factorial : ℝ)
  let f : BandSpace := bandRow x - taylorRow m x
  have hs : (∫ t, ‖f t‖ ^ 2 ∂bandMeasure) = ‖f‖ ^ 2 := by
    simpa using MarkedIntegralCauchy.integral_norm_sq_eq_toLp_norm_sq (Lp.memLp f)
  have hm : Integrable (fun t : ℝ => a ^ 2 * t ^ (2 * m)) bandMeasure := by
    have h : Continuous (fun t : ℝ => a ^ 2 * t ^ (2 * m)) := by fun_prop
    exact h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change ‖f‖ ^ 2 ≤ _
  rw [← hs]
  calc
    _ ≤ ∫ t, a ^ 2 * t ^ (2 * m) ∂bandMeasure := by
      have hf : Integrable (fun t => ‖f t‖ ^ 2) bandMeasure := by
        simpa using (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
      apply integral_mono_ae hf hm
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)),
        band_wave_ae x, taylorRow_ae m x, Lp.coeFn_sub (bandRow x) (taylorRow m x)]
        with t ht h1 h2 h3
      change ‖(bandRow x - taylorRow m x : BandSpace) t‖ ^ 2 ≤ _
      rw [h3, Pi.sub_apply, h1, h2]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (PlaneWave.band_wave_error m hx ⟨ht.1.le, ht.2⟩) 2).trans_eq
        (by dsimp only [a]; rw [mul_pow, ← pow_mul, Nat.mul_comm m 2])
    _ = _ := by
      change (∫ t in Ioc (0 : ℝ) 1, a ^ 2 * t ^ (2 * m)) = _
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_pow]
      simp [bandTail, a, Nat.cast_mul, div_eq_mul_inv]

private def monomial {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R) (k : ℕ) :
    GramWindow.Space (volume.restrict W) :=
  (polynomialWindowMem (f := fun x : ℝ => (x : ℂ) ^ k) (by fun_prop) h).toLp _

def polynomialSpace {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R) (m : ℕ) :
    Submodule ℂ (GramWindow.Space (volume.restrict W)) :=
  Submodule.span ℂ (Set.range (fun i : Fin m => monomial h i.val))

instance polynomialSpace_finite {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R) (m : ℕ) :
    FiniteDimensional ℂ (polynomialSpace h m) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem polynomialSpace_rank {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R) (m : ℕ) :
    Module.finrank ℂ (polynomialSpace h m) ≤ m := by
  change (Set.range (fun i : Fin m => monomial h i.val)).finrank ℂ ≤ m
  exact (finrank_range_le_card (R := ℂ) (fun i : Fin m => monomial h i.val)).trans_eq
    (Fintype.card_fin m)

theorem polynomial_synthesis_mem {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R)
    (m : ℕ) (a : Fin m → BandSpace) (v : BandSpace) :
    GramWindow.synthesis ((polynomialWindowMem (continuous_polynomialRow m a) h).toLp _) v
      ∈ polynomialSpace h m := by
  classical
  let c := fun i : Fin m => inner ℂ (a i) v
  have hc (i : Fin m) : ∀ᵐ x ∂volume.restrict W, (c i • monomial h i.val) x = c i * (x : ℂ) ^ i.val := by
    filter_upwards [Lp.coeFn_smul (c i) (monomial h i.val),
      (polynomialWindowMem (f := fun x : ℝ => (x : ℂ) ^ i.val) (by fun_prop) h).coeFn_toLp]
      with x hx hx'
    rw [hx]; change c i * (monomial h i.val x) = _
    rw [show monomial h i.val x = (x : ℂ) ^ i.val from hx']
  have eq : GramWindow.synthesis ((polynomialWindowMem (continuous_polynomialRow m a) h).toLp _) v =
      ∑ i, c i • monomial h i.val := by
    apply Lp.ext
    filter_upwards [GramWindow.synthesis_ae (polynomialWindowMem (continuous_polynomialRow m a) h) v,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • monomial h i.val), ae_all_iff.2 hc]
      with x hx hsum hci
    rw [hx, hsum]
    simp [polynomialRow, inner_sum, sum_inner, inner_smul_left, hci, c, mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Both frequency projections use the same spatial monomials. -/
theorem band_polynomial_approx (J : BandSpace →L[ℂ] BandSpace)
    (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (m : ℕ) :
    ∃ a : Fin m → BandSpace, ∀ {x R : ℝ}, |x| ≤ R →
        ‖J (bandRow x) - polynomialRow m a x‖ ^ 2 ≤ bandTail R m := by
  refine ⟨fun i => J (coeff i.val), ?_⟩
  intro x R hx
  have eq : J (taylorRow m x) = polynomialRow m (fun i => J (coeff i.val)) x := by
    simp [taylorRow, polynomialRow]
  rw [← eq, ← map_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hJ _) 2).trans (bandRow_taylor_sq m hx)

end RiemannResearch.RH.Pareto.ResidueMellin
