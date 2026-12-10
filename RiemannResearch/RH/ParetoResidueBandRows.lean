import RiemannResearch.RH.ParetoResidueFourierBands
import RiemannResearch.RH.ParetoResiduePalmUniform
import RiemannResearch.RH.ParetoLegalCriticalPalmOrder
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Common-frequency Hilbert-space rows for the two limiting kernels

Lebesgue measure on (0,1] has mass one. Projection away from the constant
frequency row at x = 0 gives the reduced-Palm Schur complement.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.UnitBand (band)
abbrev bandMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
abbrev BandSpace := Lp ℂ 2 bandMeasure

private instance : IsFiniteMeasure bandMeasure := ⟨by simp [bandMeasure]⟩

private def wave (x t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I)

private theorem wave_memLp (x : ℝ) : MemLp (wave x) 2 bandMeasure := by
  apply MemLp.of_bound (C := 1)
  · exact (show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ fun t => by simp [wave, Complex.norm_exp]

def bandRow (x : ℝ) : BandSpace := (wave_memLp x).toLp (wave x)

theorem bandRow_inner (x y : ℝ) : inner ℂ (bandRow x) (bandRow y) = residueSine x y := by
  rw [L2.inner_def, residueSine, fixedCenter_kernel_eq_unitBand,
    RiemannResearch.Analysis.UnitBand.kernel]
  norm_num only [sub_self, show (1/2 : ℝ) + 1/2 = 1 by norm_num,
    intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [(wave_memLp x).coeFn_toLp, (wave_memLp y).coeFn_toLp] with t hx hy
  change inner ℂ (((wave_memLp x).toLp (wave x)) t) (((wave_memLp y).toLp (wave y)) t) = _
  rw [hx, hy, RCLike.inner_apply]
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_bandRow : Continuous bandRow := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have reC (z : ℂ) : RCLike.re z = z.re := rfl
  have h (y : ℝ) : ‖bandRow y - bandRow x‖^2 = 2 - 2 * (residueSine y x).re := by
    rw [norm_sub_sq (𝕜 := ℂ), reC]
    have hd (z : ℝ) : ‖bandRow z‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), bandRow_inner, residueSine_diag, reC, Complex.one_re]
    rw [hd, hd, bandRow_inner]
    ring
  have hc : Continuous (fun y => (residueSine y x).re) :=
    Complex.continuous_re.comp (SpectralObstruction.continuous_logPhaseKernel.comp (by fun_prop))
  have hlim : Tendsto (fun y => 2 - 2 * (residueSine y x).re) (𝓝 x) (𝓝 0) := by
    convert (tendsto_const_nhds (x := (2:ℝ))).sub ((hc.tendsto x).const_mul 2) using 1
    simp
  simpa only [← h, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

def bandPalmRow (x : ℝ) : BandSpace := (ℂ ∙ bandRow 0)ᗮ.starProjection (bandRow x)

theorem bandPalmRow_inner (x y : ℝ) :
    inner ℂ (bandPalmRow x) (bandPalmRow y) = palmAtOrigin residueSine x y := by
  unfold bandPalmRow palmAtOrigin
  rw [inner_projected_orthogonal_singleton]
  simp only [bandRow_inner]

theorem continuous_bandPalmRow : Continuous bandPalmRow :=
  (ℂ ∙ bandRow 0)ᗮ.starProjection.continuous.comp continuous_bandRow

/-- A separable frequency space admits a countably indexed Hilbert basis. -/
theorem exists_countable_band_basis :
    ∃ (J : Set BandSpace) (_ : Countable J), Nonempty (HilbertBasis J ℂ BandSpace) := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology BandSpace :=
    inferInstanceAs (SecondCountableTopology (Lp ℂ 2 bandMeasure))
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ BandSpace
  let U := fun i : J => Metric.ball (b i) (1 / 3 : ℝ)
  have sep : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hnorm : 1 ≤ ‖b i-b j‖ := by
      have hh := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i-b j)
      simpa [inner_sub_right, b.orthonormal.inner_eq_zero hij, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1] using hh
    have htri := dist_triangle (b i) x (b j)
    change dist x (b i) < 1/3 at hi
    change dist x (b j) < 1/3 at hj
    rw [dist_comm (b i) x, dist_eq_norm (b i) (b j)] at htri
    linarith
  exact ⟨J, sep.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩), ⟨b⟩⟩

end RiemannResearch.RH.Pareto.ResidueMellin
