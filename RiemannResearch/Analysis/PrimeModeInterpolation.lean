import RiemannResearch.Analysis.PalmFejerInterpolation
import RiemannResearch.Analysis.PalmCoefficientError
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovery of the complete array from adjacent prime orders

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §4, equation (11). The angular increment is x = λh,
and the maximal real order is c = b log T / λ.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PalmFejer
open RiemannResearch.RH.Pareto.ResidueMellin (pilot mode mode_fourier mode_gram)
open ModeArray

def interpolated (c x u : ℝ) : ℂ :=
  let n : ℝ := ⌊c*u⌋₊
  let t := c*u-n
  ((1-t:ℝ):ℂ)*wave (n*x) + (t:ℂ)*wave (n*x+x)

theorem adjacent_powers (c x u : ℝ) :
    interpolated c x u =
      let n := ⌊c*u⌋₊
      let t := c*u-n
      ((1-t:ℝ):ℂ)*wave x ^ n + (t:ℂ)*wave x ^ (n+1) := by
  have he (n : ℕ) : wave x ^ n = wave (n*x) := by
    rw [wave,wave,← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [interpolated,he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem interpolation_row {c : ℝ} (hc : 0 ≤ c) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖interpolated c x u‖ ≤ 1 ∧
    ‖interpolated c x u - pilot (c*x/(2*Real.pi)) u‖ ≤ x^2/8 := by
  let n : ℝ := ⌊c*u⌋₊
  let t := c*u-n
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hc hu))
  have ht' : t ≤ 1 := by unfold t n; linarith [Nat.lt_floor_add_one (c*u)]
  have hn (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  constructor
  · unfold interpolated
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hn,hn,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
    change (1-t)*1 + t*1 ≤ 1
    linarith
  have he : pilot (c*x/(2*Real.pi)) u = wave (n*x + t*x) := by
    unfold pilot wave
    rw [show 2*Real.pi*u*(c*x/(2*Real.pi)) = n*x+t*x by
      unfold t; field_simp [Real.pi_ne_zero]; ring]
  rw [he]
  exact phase_interpolate _ _ ht ht'

abbrev unitVol := volume.restrict (Ioc (0:ℝ) 1)
private instance : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩
def coeff (f : ℝ → ℂ) (k : ℤ) := fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) f k
def power (f : ℝ → ℂ) := ∫ u, ‖f u‖^2 ∂unitVol

private theorem parseval {f : ℝ → ℂ} (hf : MemLp f 2 unitVol) :
    HasSum (fun i => ‖coeff f i‖^2) (power f) := by
  simpa only [power,coeff,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    sub_zero, inv_one, one_smul] using hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) hf

private theorem power_le {f : ℝ → ℂ} {b : ℝ} (h : ∀ᵐ u ∂unitVol, ‖f u‖ ≤ b) :
    power f ≤ b^2 := by
  by_cases hi : Integrable (fun u => ‖f u‖^2) unitVol
  · have hx := integral_mono_ae hi (integrable_const (b^2))
      (h.mono fun _ he => pow_le_pow_left₀ (norm_nonneg _) he 2)
    simpa [power] using hx
  · rw [power,integral_undef hi]; exact sq_nonneg _

private theorem coeff_sub {f g : ℝ → ℂ} (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) (k : ℤ) :
    coeff (f - g) k = coeff f k - coeff g k := by
  let E (u : ℝ) := fourier (-k) (u : AddCircle ((1:ℝ)-0))
  have hi (h : ℝ → ℂ) (hh : MemLp h 2 unitVol) :
      Integrable (fun u => E u * h u) unitVol := by
    have hc : Continuous E := by
      simp only [E,fourier_coe_apply]
      fun_prop
    apply (hh.integrable (by norm_num)).norm.mono'
      (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    filter_upwards with u
    rw [Pi.mul_apply,norm_mul]
    simp only [E,fourier_apply,Circle.norm_coe,one_mul,le_refl]
  simp only [coeff,fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le
    (zero_le_one : (0:ℝ) ≤ 1),Pi.sub_apply,smul_eq_mul,mul_sub]
  rw [integral_sub (hi f hf) (hi g hg), smul_sub]

def recovered (c x : ℝ) := restore 0 (coeff (interpolated c x)) (power (interpolated c x))

theorem recovered_bound {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    (∀ k, 0 ≤ recovered c x k) ∧ HasSum (recovered c x) 1 ∧
    (∑' k, |recovered c x k - mode k (c*x/(2*Real.pi))|) ≤ x^2/2 := by
  let y := c*x/(2*Real.pi)
  let v := interpolated c x
  let w := pilot y
  have hv : ∀ᵐ u ∂unitVol, ‖v u‖ ≤ 1 ∧ ‖v u - w u‖ ≤ x^2/8 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    exact interpolation_row hc x hu.1.le
  have hw (u : ℝ) : ‖w u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hvi : MemLp v 2 unitVol := by
    apply MemLp.of_bound (C := 1) _ (hv.mono fun _ h => h.1)
    apply Measurable.aestronglyMeasurable
    unfold v interpolated wave
    fun_prop
  have hwi : MemLp w 2 unitVol := by
    apply MemLp.of_bound (C := 1) _ (ae_of_all _ fun u => (hw u).le)
    exact (show Continuous w by unfold w pilot; fun_prop).aestronglyMeasurable
  have hm : power v ≤ 1 := by simpa using power_le (hv.mono fun _ h => h.1)
  have he : power (v-w) ≤ (x^2/8)^2 := power_le (hv.mono fun _ h => h.2)
  have ht : HasSum (fun k => ‖coeff v k - coeff w k‖^2) (power (v-w)) := by
    simpa only [coeff_sub hvi hwi] using parseval (hvi.sub hwi)
  have hp : HasSum (fun k => ‖coeff w k‖^2) 1 := by
    simpa only [power,hw,one_pow,integral_const,probReal_univ,one_smul] using parseval hwi
  have hc' (k : ℤ) : mode k y = ‖coeff w k‖^2 := by
    rw [← mode_gram,coeff,show w = pilot y from rfl,mode_fourier]
  change (∀ k, 0 ≤ restore 0 (coeff v) (power v) k) ∧ HasSum (restore 0 (coeff v) (power v)) 1 ∧
    (∑' k, |restore 0 (coeff v) (power v) k - mode k y|) ≤ x^2/2
  refine ⟨fun k => add_nonneg (sq_nonneg _) (by split <;> linarith), ?_⟩
  simp_rw [hc']
  by_cases hx : x = 0
  · have hvw : v = w := by
      ext u : 1
      simp [v,w,y,hx,interpolated,wave,pilot]
    have hpw : power w = 1 := (parseval hwi).unique hp
    have hr : restore (0:ℤ) (coeff w) 1 = fun k => ‖coeff w k‖^2 := by
      funext k
      simp [restore]
    simpa [hvw,hpw,hx,hr] using hp
  have h := restored_energy (0:ℤ) (parseval hvi) hm hp (by positivity : 0 < x^2/8) ht he
  rw [show 4*(x^2/8) = x^2/2 by ring] at h
  exact h

end RiemannResearch.Analysis.PalmFejer
