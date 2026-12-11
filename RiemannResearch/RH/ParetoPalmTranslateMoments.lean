import RiemannResearch.RH.ParetoAtomMellinSignature
import RiemannResearch.RH.PrimeTreeDepthMultiplicity
import RiemannResearch.RH.PrimeTreeExpSubstitution
import RiemannResearch.RH.PrimeTreeProbabilityMixture
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The translate kernel in the running-LCM lower bound

The first nonzero modulated moment of the full-line fractional-part
kernel has exactly the multiplicity of the critical zero. This supplies
the coefficient of the continuum trial. No divisor mesh estimate or
approximation of that trial by a finite legal vector is assumed here.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RiemannResearch.RH.Pareto.PalmTranslate
open RiemannResearch.RH.PrimeTreeMellinLaws
open RiemannResearch.RH.ParetoAtomMellinSignature

/-- The uncorrected full-line kernel in the physical log coordinate. -/
def kernel (y : ℝ) : ℝ := Real.exp (-y / 2) * Int.fract (Real.exp y)

/-- A legal physical residue is a translate of the kernel with an explicit correction. -/
theorem scaled_atom_eq_translate (d : ℕ) (hd : 0 < d) (y : ℝ) :
    Real.sqrt d * (Real.exp (-y / 2) * normalizedAtom d ⌊Real.exp y⌋₊) =
      kernel (y - Real.log d) - kernel y / Real.sqrt d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : Real.exp (Real.log d / 2) = Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd']
    congr 1
    ring
  have hscale : Real.exp (-(y - Real.log d) / 2) =
      Real.exp (-y / 2) * Real.sqrt d := by
    rw [← he, ← Real.exp_add]
    congr 1
    ring
  rw [normalizedAtom_floor_eq_corrected_fract d _ (Real.exp_pos y).le,
    kernel, kernel, hscale, Real.exp_sub, Real.exp_log hd']
  have hs := Real.sq_sqrt hd'.le
  have hs' := Real.sqrt_pos.2 hd'
  have hc : Real.sqrt d / (d : ℝ) = 1 / Real.sqrt d := by
    apply (div_eq_div_iff hd'.ne' hs'.ne').2
    simpa [pow_two] using hs
  calc
    _ = Real.exp (-y / 2) * Real.sqrt d * Int.fract (Real.exp y / d) -
        (Real.exp (-y / 2) * Int.fract (Real.exp y)) * (Real.sqrt d / d) := by ring
    _ = _ := by rw [hc]; ring

theorem kernel_le_exp (y : ℝ) : |kernel y| ≤ Real.exp (-|y| / 2) := by
  rw [abs_of_nonneg (show 0 ≤ kernel y from
    mul_nonneg (Real.exp_pos _).le (Int.fract_nonneg _))]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy, kernel]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Int.fract_lt_one _).le
  · rw [abs_of_neg (lt_of_not_ge hy), kernel, Int.fract_eq_self.mpr
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (lt_of_not_ge hy)⟩, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring

/-- The Mellin derivative integrands after the substitution x = exp y. -/
def momentIntegrand (j : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  (-(y : ℂ))^j * Complex.exp (-(s * y)) * ((Int.fract (Real.exp y) : ℝ) : ℂ)

def moment (j : ℕ) (s : ℂ) : ℂ := ∫ y, momentIntegrand j s y

private def strip : Set ℂ := {s | (1/4 : ℝ) < s.re ∧ s.re < 3/4}

private theorem strip_nhds {s : ℂ} (hs : s ∈ strip) : strip ∈ 𝓝 s :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hs

private theorem exp_abs_integrable : Integrable (fun y : ℝ => Real.exp (-|y| / 8)) := by
  rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/8) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [abs_of_nonpos (show y ≤ 0 from hy)]
    congr 1
    ring
  · apply (integrableOn_exp_mul_Ioi (by norm_num : (-1/8:ℝ) < 0) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [abs_of_nonneg (le_of_lt hy)]
    congr 1
    ring

private theorem majorant_integrable (j : ℕ) :
    Integrable (fun y : ℝ => |y| ^ j * Real.exp (-|y|/4)) := by
  apply (exp_abs_integrable.const_mul ((j.factorial : ℝ) * 8^j)).mono' (by fun_prop)
  apply ae_of_all
  intro y
  rw [Real.norm_of_nonneg (by positivity)]
  have h := Real.pow_div_factorial_le_exp (|y| / 8) (show 0 ≤ |y| / 8 by positivity) j
  have hp : |y|^j ≤ ((j.factorial : ℝ) * 8^j) * Real.exp (|y|/8) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  calc
    _ ≤ (((j.factorial : ℝ) * 8^j) * Real.exp (|y|/8)) * Real.exp (-|y|/4) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

private theorem moment_bound (j : ℕ) {s : ℂ} (hs : s ∈ strip) (y : ℝ) :
    ‖momentIntegrand j s y‖ ≤ |y| ^ j * Real.exp (-|y|/4) := by
  simp only [momentIntegrand, norm_mul, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, Int.abs_fract, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg y) _)
  obtain ⟨hl, hu⟩ := hs
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
    calc
      _ ≤ Real.exp (-(s.re*y)) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (Int.fract_lt_one _).le
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hl.le hy])
  · have hneg := lt_of_not_ge hy
    rw [abs_of_neg hneg, Int.fract_eq_self.mpr
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr hneg⟩, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right hu.le hneg.le])

private theorem moment_measurable (j : ℕ) (s : ℂ) : Measurable (momentIntegrand j s) := by
  unfold momentIntegrand
  exact (by fun_prop : Measurable (fun y : ℝ => (-(y : ℂ))^j * Complex.exp (-(s*y)))).mul
    (Complex.measurable_ofReal.comp (measurable_fract.comp Real.measurable_exp))

theorem moment_integrable (j : ℕ) {s : ℂ} (hs : (1/4:ℝ) < s.re ∧ s.re < 3/4) :
    Integrable (momentIntegrand j s) :=
  (majorant_integrable j).mono' (moment_measurable j s).aestronglyMeasurable
    (ae_of_all _ (moment_bound j hs))

private theorem moment_hasDerivAt (j : ℕ) {s : ℂ} (hs : s ∈ strip) :
    HasDerivAt (moment j) (moment (j+1) s) s := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := momentIntegrand j)
    (F' := momentIntegrand (j+1)) (strip_nhds hs) _
    (moment_integrable j hs) (moment_integrable (j+1) hs).1 _
    (majorant_integrable (j+1)) _).2
  · exact .of_forall fun z => (moment_measurable j z).aestronglyMeasurable
  · exact ae_of_all _ fun y z hz => moment_bound (j+1) hz y
  · exact ae_of_all _ fun y z _ => by
      convert (((((hasDerivAt_id' z).mul_const (y : ℂ)).neg.cexp).const_mul
        ((-(y : ℂ))^j)).mul_const ((Int.fract (Real.exp y) : ℝ) : ℂ)) using 1 <;>
        first | rfl | ((try dsimp [momentIntegrand]); try simp only [pow_succ]; ring)

private theorem iterated_moment (j : ℕ) {s : ℂ} (hs : s ∈ strip) :
    iteratedDeriv j (moment 0) s = moment j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (moment 0) =ᶠ[𝓝 s] moment j := by
      filter_upwards [strip_nhds hs] with z hz
      exact ih hz
    exact he.deriv_eq.trans (moment_hasDerivAt j hs).deriv

theorem moment_zero_eq_mellin (s : ℂ) :
    moment 0 s = mellin (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) (-s) := by
  rw [mellin, ← RiemannResearch.Analysis.integral_comp_exp_full]
  apply integral_congr_ae
  filter_upwards with y
  have he : ((Real.exp y : ℝ) : ℂ) ^ (-s - 1) = Complex.exp ((y : ℂ) * (-s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
      ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
  rw [Complex.real_smul, smul_eq_mul, he, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  simp only [momentIntegrand, pow_zero, one_mul]
  congr 2
  ring

/-- The signed angular moment that occurs in the Taylor expansion of a smooth translate. -/
def angularMoment (k : ℕ) (γ : ℝ) : ℂ :=
  ∫ y : ℝ, (-(y : ℂ))^k * Complex.exp (-((γ : ℂ)*y)*Complex.I) * (kernel y : ℂ)

theorem angularMoment_eq (k : ℕ) (γ : ℝ) :
    angularMoment k γ = moment k ((1/2 : ℂ) + γ * Complex.I) := by
  apply integral_congr_ae
  filter_upwards with y
  simp only [momentIntegrand, kernel, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  have he : -(((1/2 : ℂ) + γ * Complex.I) * y) =
      (-((γ : ℂ) * y) * Complex.I) + (-(y : ℂ)/2) := by ring
  rw [he, Complex.exp_add]
  ring

/-- A zero of exact order m kills the first m signed moments and leaves the m-th nonzero. -/
theorem first_nonzero_angularMoment (γ : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta ((1/2 : ℂ) + γ * Complex.I) = m) :
    (∀ k < m, angularMoment k γ = 0) ∧ angularMoment m γ ≠ 0 := by
  let s : ℂ := (1/2 : ℂ) + γ * Complex.I
  have hr : s.re = 1/2 := by simp [s]
  have hs : s ∈ strip := by change (1/4 : ℝ) < s.re ∧ s.re < 3/4; rw [hr]; norm_num
  have h0 : s ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  have h1 : s ≠ 1 := by intro e; rw [e] at hr; norm_num at hr
  have he : moment 0 =ᶠ[𝓝 s] (fun z => -riemannZeta z / z) := by
    filter_upwards [strip_nhds hs] with z hz
    obtain ⟨hl,hu⟩ := hz
    rw [moment_zero_eq_mellin, mellin_fract_zeta z (by linarith) (by linarith)]
  have ha : AnalyticAt ℂ (moment 0) s := by
    have hz : AnalyticAt ℂ riemannZeta s :=
      DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
        (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
        (isOpen_compl_singleton.mem_nhds h1)
    exact (hz.neg.div analyticAt_id h0).congr he.symm
  have ho : analyticOrderAt (moment 0) s = m := by
    have hf := fract_order 1 s one_ne_zero (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    simp only [div_one] at hf
    rw [funext moment_zero_eq_mellin, hf]
    exact hm
  obtain ⟨hvan,hneq⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ho
  have hid (k : ℕ) : angularMoment k γ = iteratedDeriv k (moment 0) s :=
    (angularMoment_eq k γ).trans (iterated_moment k hs).symm
  exact ⟨fun k hk => (hid k).trans (hvan k hk), fun h => hneq ((hid m).symm.trans h)⟩

end RiemannResearch.RH.Pareto.PalmTranslate
