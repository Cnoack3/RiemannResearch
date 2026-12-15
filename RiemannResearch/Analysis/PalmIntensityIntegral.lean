import RiemannResearch.Analysis.PalmDilation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact half-line sinc integral against the reduced Palm intensity

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2, equation (8). A finite trigonometric identity reduces
the integral to four single-frequency integrals on the positive half-line.
-/
noncomputable section
open MeasureTheory Set Filter
namespace RiemannResearch.Analysis.PalmDilation

private def osc (a x : ℝ) := 2*Real.pi^2*a^2 * sample a x

private theorem osc_formula (a : ℝ) {x : ℝ} (hx : 0 < x) :
    osc a x = (1 - Real.cos (2*Real.pi*a*x))/x^2 := by
  by_cases ha : a = 0
  · simp [ha,osc]
  rw [osc,sample,Real.sinc_of_ne_zero (by positivity),
    show 2*Real.pi*a*x = 2*(Real.pi*(a*x)) by ring,Real.cos_two_mul_eq_one_sub]
  field_simp
  ring

private theorem osc_mass {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi (0:ℝ), osc a x) = Real.pi^2*a := by
  rcases ha.eq_or_lt with rfl | h
  · simp [osc]
  unfold osc
  rw [integral_const_mul,sample_mass h]
  field_simp

private theorem osc_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (osc a) (volume.restrict (Ioi 0)) := by
  rcases ha.eq_or_lt with rfl | h
  · simp [show osc 0 = 0 by ext; simp [osc]]
  by_contra hn
  have he := integral_undef hn
  rw [osc_mass h.le] at he
  exact (by positivity : 0 < Real.pi^2*a).ne' he

private def beam (q u x : ℝ) := 2*(1-u)*(1-Real.cos (2*Real.pi*u*x))*sample q x

private theorem beam_formula {q : ℝ} (hq : 0 < q) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    beam q u x = (1-u)/(Real.pi^2*q^2) *
      ((osc q x + osc u x) - (osc (q+u) x + osc (q-u) x)/2) := by
  rw [beam, show sample q x = osc q x / (2*Real.pi^2*q^2) by
    rw [osc]; field_simp]
  simp only [osc_formula _ hx]
  rw [show 2*Real.pi*(q+u)*x = 2*Real.pi*q*x + 2*Real.pi*u*x by ring,
    show 2*Real.pi*(q-u)*x = 2*Real.pi*q*x - 2*Real.pi*u*x by ring,Real.cos_add,Real.cos_sub]
  field_simp
  ring
private theorem beam_value {q : ℝ} (hq : 1 ≤ q) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    Integrable (beam q u) (volume.restrict (Ioi 0)) ∧
      (∫ x in Ioi (0:ℝ), beam q u x) = (q^2)⁻¹*(u-u^2) := by
  have hq' : 0 < q := by linarith
  have hu' := hu.1.le
  have hd := sub_nonneg.mpr (hu.2.trans hq)
  have hp := add_nonneg hq'.le hu'
  have he : beam q u =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => (1-u)/(Real.pi^2*q^2) *
        ((osc q x + osc u x) - (osc (q+u) x + osc (q-u) x)/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact beam_formula hq' _ hx
  have h1 := (osc_integrable hq'.le).add (osc_integrable hu')
  have h2 := ((osc_integrable hp).add (osc_integrable hd)).div_const 2
  change Integrable (fun x => osc q x + osc u x) _ at h1
  change Integrable (fun x => (osc (q+u) x + osc (q-u) x)/2) _ at h2
  refine ⟨((h1.sub h2).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_const_mul,integral_sub h1 h2,integral_div,
    integral_add (osc_integrable hq'.le) (osc_integrable hu'),
    integral_add (osc_integrable hp) (osc_integrable hd),
    osc_mass hq'.le,osc_mass hu',osc_mass hp,osc_mass hd]
  field_simp
  ring
private theorem beam_split (q x : ℝ) :
    sample q x * (1 - sample 1 x) = ∫ u in Ioc (0:ℝ) 1, beam q u x := by
  have ht := triangle (2*Real.pi*x)
  rw [show 2*Real.pi*x/2 = Real.pi*(1*x) by ring] at ht
  have h0 := triangle 0
  simp only [zero_div, Real.sinc_zero, one_pow, zero_mul, Real.cos_zero, mul_one] at h0
  rw [mul_comm, show sample 1 x = _ from ht]
  conv_lhs => lhs; lhs; rw [h0]
  rw [← integral_sub, ← integral_mul_const]
  · apply integral_congr_ae
    filter_upwards with u
    rw [beam,show 2*Real.pi*u*x = 2*Real.pi*x*u by ring]
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

theorem palm_intensity_integral {q : ℝ} (hq : 1 ≤ q) :
    (∫ x in Ioi (0:ℝ), sample q x * (1 - sample 1 x)) = 1/(6*q^2) := by
  have hi : Integrable (Function.uncurry (beam q)) ((volume.restrict (Ioc (0:ℝ) 1)).prod
      (volume.restrict (Ioi 0))) := by
    have hc : Continuous (Function.uncurry (beam q)) := by
      unfold Function.uncurry beam sample
      fun_prop
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (beam_value hq hu).1
    · have h : IntegrableOn (fun u : ℝ => (q^2)⁻¹*(u-u^2)) (Ioc (0:ℝ) 1) :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      apply h.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [← (beam_value hq hu).2]
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_of_nonneg (show 0 ≤ beam q u x by
        unfold beam
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2))
          (sub_nonneg.mpr (Real.cos_le_one _))) (sample_bounds _ _).1)).symm
  simp_rw [beam_split]
  rw [← integral_integral_swap hi]
  calc
    _ = ∫ u in Ioc (0:ℝ) 1, (q^2)⁻¹*(u-u^2) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hu => (beam_value hq hu).2
    _ = _ := by
      rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
      norm_num

end RiemannResearch.Analysis.PalmDilation
