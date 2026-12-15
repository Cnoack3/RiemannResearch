import RiemannResearch.RH.ParetoResidueBandRows
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.RH.ParetoResiduePalmUniform
import RiemannResearch.RH.ParetoResidueMicroscopicGram
import RiemannResearch.Analysis.PalmDilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.AddCircle
import RiemannResearch.RH.ParetoResidueFourierBands

/-!
# The constant direction and the shifted modes after Palm removal

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §§1–3. The constant belongs to the unit band model.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open SpectralObstruction RiemannResearch.Analysis.PalmDilation

theorem band_phase (x y : ℝ) :
    inner ℂ (bandRow x) (bandRow y) =
      Complex.exp (-((Real.pi*(x-y):ℝ):ℂ)*Complex.I) *
        (Real.sinc (Real.pi*(x-y)) : ℂ) := by
  rw [bandRow_inner,residueSine,logPhaseKernel,
    show 2*Real.pi*(x-y)/2 = Real.pi*(x-y) by ring,
    show ((2*Real.pi*(x-y):ℝ):ℂ)/2 = ((Real.pi*(x-y):ℝ):ℂ) by push_cast; ring]

/-- The phase in the convention conjugate-linear in the first argument. -/
theorem band_palm_phase (x y : ℝ) :
    inner ℂ (bandPalmRow x) (bandPalmRow y) =
      Complex.exp (-((Real.pi*(x-y):ℝ):ℂ)*Complex.I) *
        (reducedSineKernel x y : ℂ) := by
  rw [bandPalmRow_inner,palmAtOrigin,residueSine_diag,div_one,
    ← bandRow_inner,← bandRow_inner,← bandRow_inner,band_phase,band_phase,band_phase]
  rw [mul_mul_mul_comm (Complex.exp _) _ (Complex.exp _) _, ← Complex.exp_add,
    show -((Real.pi*(x-0):ℝ):ℂ)*Complex.I + -((Real.pi*(0-y):ℝ):ℂ)*Complex.I =
      -((Real.pi*(x-y):ℝ):ℂ)*Complex.I by push_cast; ring]
  simp [reducedSineKernel,mul_sub]

theorem band_energy (x : ℝ) :
    ‖bandPalmRow x‖^2 = 1 - Real.sinc (Real.pi*x)^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), band_palm_phase, reducedSineKernel_diag]
  change (Complex.exp _ * _).re = _
  rw [sub_self,mul_zero,Complex.ofReal_zero,neg_zero,zero_mul,
    Complex.exp_zero,one_mul,Complex.ofReal_re]

theorem integrated_band_energy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ) :
    (∫ q in Ioi (0:ℝ), (∫ y, ‖bandPalmRow (y*q)‖^2 ∂μ) / q^2) =
      (Real.pi^2/3) * ∫ y, y ∂μ := by
  rw [← sum_rule hp hm]
  apply integral_congr_ae
  filter_upwards with q
  simp_rw [band_energy]
  change (∫ y, 1 - sample y q ∂μ) / q^2 = _
  rw [integral_sub (integrable_const _) (sample_integrable (μ := μ) q),
    integral_const,probReal_univ,one_smul]
  rfl

def mode (k : ℤ) (y : ℝ) := Real.sinc (Real.pi*(y-k))^2

theorem mode_gram (k : ℤ) (y : ℝ) :
    ‖inner ℂ (bandRow k) (bandRow y)‖^2 = mode k y := by
  rw [bandRow_inner,residueSine,norm_logPhaseKernel,sq_abs,mode,
    show 2*Real.pi*((k:ℝ)-y)/2 = -(Real.pi*(y-k)) by ring,Real.sinc_neg]

theorem mode_triangle (k : ℤ) (y : ℝ) :
    mode k y = ∫ u in Ioc (0:ℝ) 1, 2*(1-u)*Real.cos ((2*Real.pi*y-2*Real.pi*k)*u) := by
  rw [← triangle,mode,show (2*Real.pi*y-2*Real.pi*k)/2 = Real.pi*(y-k) by ring]

theorem neg_mode {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 0 < m) :
    mode (-(m:ℤ)) y = (Real.sin (Real.pi*y))^2 / (Real.pi^2*(y+m)^2) := by
  unfold mode
  push_cast
  rw [sub_neg_eq_add,Real.sinc_of_ne_zero (by positivity),div_pow,mul_pow,
    mul_add, mul_comm Real.pi (m:ℝ),Real.sin_add_nat_mul_pi,mul_pow]
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

theorem mode_vanish {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun m : ℕ => mode (-(m:ℤ)) y) atTop (𝓝 0) := by
  have ha : Tendsto (fun m : ℕ => y + m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ha' : Tendsto (fun m : ℕ => (y + (m:ℝ))^2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [ha.eventually_ge_atTop z,ha.eventually_ge_atTop 1] with m h₁ h₂
    nlinarith
  have hb := ha'.const_mul_atTop (by positivity : 0 < Real.pi^2)
  apply (hb.const_div_atTop (Real.sin (Real.pi*y)^2)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (neg_mode hy hm).symm

def tailMode (y : ℝ) (m : ℕ) := if m = 0 then (1:ℝ) else mode (-(m:ℤ)) y
def modeWeight (y : ℝ) (m : ℕ) := tailMode y m - tailMode y (m+1)

theorem modeWeight_nonneg {y : ℝ} (hy : 0 ≤ y) (m : ℕ) : 0 ≤ modeWeight y m := by
  rw [modeWeight,tailMode,tailMode,if_neg (Nat.succ_ne_zero _)]
  split_ifs with hm
  · rw [mode,← sq_abs]
    exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  · have hp := Nat.pos_of_ne_zero hm
    rw [neg_mode hy hp,neg_mode hy (Nat.succ_pos _),sub_nonneg]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by push_cast; linarith) _) (sq_nonneg _)

theorem modeWeight_tail {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    HasSum (fun j => modeWeight y (m+j)) (tailMode y m) := by
  have ht : Tendsto (tailMode y) atTop (𝓝 0) := by
    apply (mode_vanish hy).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [tailMode,hn.ne']
  have ha : Tendsto (fun n : ℕ => m+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id
  have h := (tendsto_const_nhds (x := tailMode y m)).sub (ht.comp ha)
  rw [sub_zero] at h
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => modeWeight_nonneg hy (m+j)) _).mpr
  apply h.congr'
  filter_upwards with n
  simpa only [Function.comp_apply,modeWeight, Nat.add_assoc, Nat.add_zero] using
    (Finset.sum_range_sub' (fun j => tailMode y (m+j)) n).symm

theorem modeWeight_one {y : ℝ} (hy : 0 ≤ y) : HasSum (modeWeight y) 1 := by
  simpa [tailMode] using modeWeight_tail hy 0

end RiemannResearch.RH.Pareto.ResidueMellin

namespace RiemannResearch.RH.Pareto.ResidueMellin

def pilot (y u : ℝ) := Complex.exp (((2*Real.pi*u*y:ℝ):ℂ)*Complex.I)

theorem mode_fourier (y : ℝ) (k : ℤ) :
    fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) (pilot y) k =
      inner ℂ (bandRow k) (bandRow y) := by
  rw [fourierCoeffOn_eq_integral,bandRow_inner,residueSine,fixedCenter_kernel_eq_unitBand,
    RiemannResearch.Analysis.UnitBand.kernel]
  norm_num only [sub_self, show (1/2 : ℝ) + 1/2 = 1 by norm_num,sub_zero,div_one,one_smul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [fourier_coe_apply,smul_eq_mul,pilot,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_parseval (y : ℝ) : HasSum (fun k : ℤ => mode k y) 1 := by
  have hi : MemLp (pilot y) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    apply MemLp.of_bound (C := 1)
    · exact (show Continuous (pilot y) by unfold pilot; fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun t => by simp [pilot, Complex.norm_exp]
  have he := hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) hi
  have hn (u : ℝ) : ‖pilot y u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simpa only [mode_fourier,mode_gram,hn,one_pow,intervalIntegral.integral_const,
    sub_zero,one_smul,inv_one] using he

end RiemannResearch.RH.Pareto.ResidueMellin
