import RiemannResearch.Analysis.OrdinateFourierRigidity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeightedDensityFourierUniqueness
import RiemannResearch.RH.CompactFrequencyMellinEntire
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Interpolation by Mellin phases from an arbitrary tail of the zeta ordinates

Source: user-provided joint Gram and inverse Mellin–Fourier rigidity problem.
The distinct-height count and Jensen estimate come from OrdinateFourierRigidity.
No assumption on the real parts or multiplicities of zeros is needed.
-/

noncomputable section
open Filter MeasureTheory Zeta23
namespace RiemannResearch.Analysis.OrdinateRigidity
open ActualZeroOrdinate
open RiemannResearch.RH.Pareto.SpectralObstruction

/-- Omitting any bounded initial interval preserves the uniqueness set. -/
theorem tail_unique (H : ℝ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (L * ‖z‖))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im → f ρ.im = 0)
    (a : ℂ) : f a = 0 := by
  classical
  by_contra ha
  obtain ⟨B,N,_,_,h⟩ := positive_zero_bound f hf hC hL hg ha
  obtain ⟨T,hD,hN,hT⟩ := ((eventually_distinct_gt_linear (B+1)).and
    ((eventually_ge_atTop N).and
      (eventually_ge_atTop ((distinctOrdinates H).card : ℝ)))).exists
  let S := distinctOrdinates T \ distinctOrdinates H
  have hm : (S.card : ℝ) ≤ B * T := by
    refine h T hN S ?_
    intro γ hγ
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hγ
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp (show γ ∈ (cutoff T).image Complex.im from ht)
    obtain ⟨hr,hl,hu⟩ := mem_cutoff.mp hρ
    refine ⟨hl,hu,hz ρ hr hl (lt_of_not_ge fun hh => he ?_)⟩
    exact Finset.mem_image.mpr ⟨ρ,mem_cutoff.mpr ⟨hr,hl,hh⟩,rfl⟩
  have hh : (distinctOrdinates T).card ≤ S.card + (distinctOrdinates H).card := by
    have hs : distinctOrdinates T ⊆ S ∪ distinctOrdinates H := by
      intro γ hγ
      by_cases hγ' : γ ∈ distinctOrdinates H
      · exact Finset.mem_union_right _ hγ'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ,hγ'⟩)
    exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hc : ((distinctOrdinates T).card : ℝ) ≤ S.card + ((distinctOrdinates H).card : ℝ) :=
    by exact_mod_cast hh
  linarith only [hc,hD,hT,hm]

theorem tail_samples (H : ℝ) (μ : Measure ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ᵐ u ∂μ, |u| ≤ T) (b : ℝ → ℂ) (hb : Integrable b μ)
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im →
      densityFourier μ b ρ.im = 0) : b =ᵐ[μ] 0 := by
  have hd := densityFourier_differentiable T hT μ b hb hs
  let C := max 1 (∫ u, ‖b u‖ ∂μ)
  have hg (z : ℂ) : ‖densityFourier μ b z‖ ≤ C * Real.exp (T * ‖z‖) :=
    (densityFourier_norm_le_exp T μ b hb hs z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  apply densityFourier_zero_implies_density_zero μ b hb
  exact fun x => tail_unique H _ hd (le_max_left _ _) hT hg hz (x : ℂ)

def phase (t : ℝ) (ρ : ℂ) := Complex.exp (-(t : ℂ) * Complex.I * ρ.im)

theorem atomic_tail {ι : Type*} [Fintype ι] (H : ℝ) (x : ι → ℝ)
    (hx : Function.Injective x) (a : ι → ℝ)
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im →
      ∑ i, (a i : ℂ) * phase (x i) ρ = 0) (j : ι) : a j = 0 := by
  classical
  let b := Function.extend x (fun i => (a i : ℂ)) 0
  let μ := ∑ i, Measure.dirac (x i)
  let T := ∑ i, |x i|
  have hs : ∀ᵐ t ∂μ, |t| ≤ T := by
    unfold μ
    rw [ae_finsetSum_measure_iff]
    intro i hi
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg _) hi
  have hb : Integrable b μ :=
    integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))
  have hu : b =ᵐ[μ] 0 := by
    apply tail_samples H μ (T := T) (by unfold T; positivity) hs b hb
    intro ρ hr hp hH
    unfold densityFourier μ
    have hi := densityFourier_integrable T μ b hb hs (ρ.im : ℂ)
    unfold μ at hi
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
    simpa only [integral_dirac, b, hx.extend_apply, phase] using hz ρ hr hp hH
  change ∀ᵐ t ∂μ, b t = 0 at hu
  unfold μ at hu
  rw [ae_finsetSum_measure_iff] at hu
  simpa [ae_dirac_eq, b, hx.extend_apply] using hu j (Finset.mem_univ j)

abbrev TailIndex (H : ℝ) :=
  {ρ : ℂ // IsNontrivialZero ρ ∧ 0 < ρ.im ∧ H < ρ.im} × Bool

def component {H : ℝ} (y : TailIndex H) (t : ℝ) : ℝ :=
  if y.2 then (phase t y.1.1).re else (phase t y.1.1).im

theorem interpolate {ι : Type*} [Finite ι] (H : ℝ) (x : ι → ℝ)
    (hx : Function.Injective x) (f : ι → ℝ) :
    ∃ (s : Finset (TailIndex H)) (c : TailIndex H → ℝ), ∀ i,
      ∑ y ∈ s, c y * component y (x i) = f i := by
  classical
  letI := Fintype.ofFinite ι
  let v := fun (y : TailIndex H) i => component y (x i)
  have hh : f ∈ Submodule.span ℝ (Set.range v) := by
    by_contra h
    obtain ⟨L,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
    let e : ι → ι → ℝ := fun i => Pi.single i 1
    let a := fun i => L (e i)
    have expand (g : ι → ℝ) : ∑ i, a i * g i = L g := by
      have he : ∑ i, g i • e i = g := by
        funext j
        simp [Finset.sum_apply, e, Pi.single_apply]
      calc
        _ = L (∑ i, g i • e i) := by simp [map_sum, map_smul, a, mul_comm]
        _ = _ := congrArg L he
    have hz (y : TailIndex H) : ∑ i, a i * component y (x i) = 0 := by
      rw [show (∑ i, a i * component y (x i)) = L (v y) from expand (v y)]
      exact LinearMap.mem_ker.mp (hk (Submodule.subset_span (Set.mem_range_self y)))
    have he (i) : a i = 0 := by
      refine atomic_tail H x hx a ?_ i
      intro ρ hr hp hH
      let r : {ρ : ℂ // IsNontrivialZero ρ ∧ 0 < ρ.im ∧ H < ρ.im} := ⟨ρ,hr,hp,hH⟩
      apply Complex.ext
      · simpa [component, r, Complex.re_sum, Complex.mul_re] using hz (r,true)
      · simpa [component, r, Complex.im_sum, Complex.mul_im] using hz (r,false)
    exact hf (by rw [← expand]; simp [he])
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh
  refine ⟨c.support, c, fun i => ?_⟩
  simpa [Finsupp.sum, Finset.sum_apply, v] using congrFun hc i

end RiemannResearch.Analysis.OrdinateRigidity
