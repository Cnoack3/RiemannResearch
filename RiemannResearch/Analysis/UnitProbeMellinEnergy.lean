import RiemannResearch.Analysis.UnitProbeContour
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.XiOverlapPositivity
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.PrimeTreePolarizedPlancherel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The mean and the centered Mellin energy of unit probes

Source: user's question about the unit tests of XiPoissonUnitCriterion.
The normalization is fixed by amplitude_sq. The rectangular shift gives
the complex mean under RH. Mellin Plancherel retains the centered square,
whose limiting value is the outstanding arithmetic problem.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap MontgomeryPositiveGap AriasRodgersHeight PoissonWindow
open RiemannResearch.Probability.OrderedPalm

def argument (T : ℝ) (q : Center) (z : ℂ) : ℂ :=
  point (1 / unfoldingScale T) (loc q / unfoldingScale T) + z * Complex.I

lemma argument_real (T u : ℝ) (q : Center) :
    argument T q u = point (1 / unfoldingScale T) (u + loc q / unfoldingScale T) := by
  simp only [argument, point, Complex.ofReal_add]
  ring

lemma argument_shift (T u : ℝ) (q : Center) :
    argument T q (u - Complex.I) =
    point (1 / unfoldingScale T + 1) (u + loc q / unfoldingScale T) := by
  simp only [argument, point, Complex.ofReal_add, Complex.ofReal_one, sub_mul,
    Complex.I_mul_I]
  ring

lemma argument_right {T : ℝ} (ht : 1 < T) (q : Center) {z : ℂ} (hz : z.im ≤ 0) :
    1/2 < (argument T q z).re := by
  have hp : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  simpa [argument, point] using lt_of_le_of_lt hz (inv_pos.mpr hp)

def scaledLD (T : ℝ) (q : Center) (z : ℂ) : ℂ :=
  logDeriv xi (argument T q z) / (Real.log T : ℂ)

/-- The squared modulus retains all mixed terms of the Laplace test. -/
def amplitude (s : Finset Center) (T : ℝ) (z : ℂ) :=
  Complex.exp (-(∑ q ∈ s, scaledLD T q z))

def baseline (s : Finset Center) : ℝ := Real.exp (-(s.card : ℝ) / 2)

theorem amplitude_diff (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) {z : ℂ} (hz : z.im ≤ 0) :
    DifferentiableAt ℂ (amplitude s T) z := by
  apply DifferentiableAt.cexp
  apply DifferentiableAt.neg
  apply DifferentiableAt.fun_sum
  intro q _
  have hn : xi (argument T q z) ≠ 0 :=
    fun e => (argument_right ht q hz).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
  have hd : DifferentiableAt ℂ (argument T q) z := by unfold argument; fun_prop
  have hl : DifferentiableAt ℂ (logDeriv xi) (argument T q z) :=
    (xiDeriv_analyticAt _).differentiableAt.div (xi_analyticAt _).differentiableAt hn
  exact (hl.comp z hd).div_const _

theorem amplitude_bound (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) {z : ℂ} (hz : z.im ≤ 0) :
    ‖amplitude s T z‖ ≤ 1 := by
  rw [amplitude, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re,
    neg_nonpos, Complex.re_sum]
  apply Finset.sum_nonneg
  intro q _
  rw [scaledLD,Complex.div_ofReal_re]
  exact div_nonneg (first_pos rh (argument_right ht q hz)).le (Real.log_pos ht).le

lemma amplitude_cont (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) : Continuous (fun u : ℝ => amplitude s T u) :=
  continuous_iff_continuousAt.mpr fun u =>
    (amplitude_diff rh s ht (show (u:ℂ).im ≤ 0 by simp)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

lemma amplitude_sq (s : Finset Center) {T : ℝ} (ht : 1 < T) (u : ℝ) :
    ‖amplitude s T u‖ ^ 2 = Real.exp (-(∑ q ∈ s, xiReading T u q)) := by
  rw [amplitude,Complex.norm_exp,sq,← Real.exp_add,Complex.neg_re,Complex.re_sum,
    ← neg_add,← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro q _
  rw [scaledLD,Complex.div_ofReal_re,argument_real,xiReading,A]
  have hlog := Real.log_pos ht
  unfold unfoldingScale
  field_simp
  ring

def heightMean (s : Finset Center) (T : ℝ) : ℂ :=
  ∫ u, amplitude s T u ∂heightMeasure T

lemma height_interval {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) :
    (∫ t, f t ∂heightMeasure T) = (∫ t in T..2 * T, f t) / (T:ℂ) := by
  rw [heightMeasure,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le),
    intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
    setIntegral_congr_set (show Ioo T (2 * T) =ᵐ[volume] Ioc T (2 * T) from Ioo_ae_eq_Ioc)]
  simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

lemma edge_uniform (s : Finset Center) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc T (2*T),
      ‖amplitude s T ((u:ℂ) - Complex.I) - (baseline s : ℂ)‖ ≤ ε := by
  let c : ℂ := -(∑ _q ∈ s, (1/2:ℂ))
  have heq : Complex.exp c = (baseline s : ℂ) := by
    unfold c baseline
    rw [Complex.ofReal_exp]
    congr 1
    simp
    ring
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := c)) ε he
  let r := δ / ((s.card:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hq : ∀ᶠ T : ℝ in atTop, ∀ q ∈ s, ∀ u ∈ Icc T (2*T),
      ‖scaledLD T q ((u:ℂ) - Complex.I) - (1/2:ℂ)‖ ≤ r := by
    apply (eventually_all_finset s).mpr
    intro q _
    simpa only [scaledLD, argument_shift] using right_edge q r hr
  filter_upwards [hq] with T ht
  intro u hu
  rw [← heq, amplitude,← dist_eq_norm]
  apply le_of_lt
  apply h
  unfold c
  rw [dist_neg_neg,dist_eq_norm,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _q ∈ s, r := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q hq' => ht q hq' u hu))
    _ = (s.card:ℝ)*r := by simp
    _ < δ := by
      have e : ((s.card:ℝ)+1) * r = δ := by unfold r; field_simp
      linarith

lemma shifted_cont (rh : RiemannHypothesis) (s : Finset Center) {T : ℝ} (ht : 1 < T) :
    Continuous (fun u : ℝ => amplitude s T ((u : ℂ) - Complex.I)) :=
  continuous_iff_continuousAt.mpr fun u =>
    (amplitude_diff rh s ht (show ((u:ℂ)-Complex.I).im ≤ 0 by simp)).continuousAt.comp
      (f := fun x : ℝ => (x:ℂ) - Complex.I) (by fun_prop)

/-- Complex mean of the analytic factor. This uses RH only. -/
theorem heightMean_limit (rh : RiemannHypothesis) (s : Finset Center) :
    Tendsto (heightMean s) atTop (𝓝 (baseline s : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [edge_uniform s (ε/2) (by positivity),
    eventually_gt_atTop (1:ℝ),eventually_gt_atTop (4 / ε)] with T hu ht hT
  have ht' := zero_lt_one.trans ht
  let B := ∫ u : ℝ in T..2*T, amplitude s T ((u:ℂ) - Complex.I)
  let A₀ := ∫ u : ℝ in T..2*T, amplitude s T u
  have hab : ‖A₀ - B‖ ≤ 2 :=
    shift_bound T ht' (amplitude s T)
      (fun _ _ _ hz => amplitude_diff rh s ht hz)
      (fun _ _ _ hz => amplitude_bound rh s ht hz)
  have hbc : ‖B - (T:ℂ) * (baseline s : ℂ)‖ ≤ (ε/2)*T := by
    have hconst : (∫ _u : ℝ in T..2*T, (baseline s : ℂ)) =
        (T:ℂ) * (baseline s : ℂ) := by
      rw [intervalIntegral.integral_const,show 2*T-T=T by ring,Complex.real_smul]
    unfold B
    rw [← hconst,← intervalIntegral.integral_sub
      ((shifted_cont rh s ht).intervalIntegrable _ _) intervalIntegrable_const]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := T) (b := 2*T)
      (f := fun u : ℝ => amplitude s T ((u:ℂ) - Complex.I) - (baseline s : ℂ))
      (C := ε/2) (by
        rw [uIoc_of_le (by linarith : T ≤ 2*T)]
        exact fun u h => hu u (Ioc_subset_Icc_self h))
    simpa only [show 2*T-T=T by ring,abs_of_pos ht'] using hb
  rw [dist_eq_norm,heightMean,height_interval ht']
  change ‖A₀ / (T:ℂ) - (baseline s : ℂ)‖ < ε
  have heq : A₀ / (T:ℂ) - (baseline s : ℂ) =
      (A₀ - (T:ℂ) * (baseline s : ℂ)) / (T:ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr ht'.ne']
  rw [heq,norm_div,Complex.norm_real,Real.norm_of_nonneg ht'.le]
  apply (div_lt_iff₀ ht').mpr
  have hd := norm_sub_le_norm_sub_add_norm_sub A₀ B ((T:ℂ) * (baseline s : ℂ))
  have h4 := (div_lt_iff₀ he).mp hT
  nlinarith

def centeredEnergy (s : Finset Center) (T : ℝ) : ℝ :=
  ∫ u, ‖amplitude s T u - (baseline s : ℂ)‖ ^ 2 ∂heightMeasure T

def actualTest (s : Finset Center) (T : ℝ) : ℝ :=
  transform (heightMeasure T) (xiReading T) s id (fun _ => 1)

def sineTest (sine : SineProcessExists) (s : Finset Center) : ℝ :=
  transform (ordinarySine sine) (response sineCloud) s id (fun _ => 1)

lemma norm_center (z : ℂ) (b : ℝ) :
    ‖z - (b:ℂ)‖ ^ 2 = ‖z‖^2 - 2*b*z.re + b^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem centered_identity (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) :
    centeredEnergy s T = actualTest s T - 2*baseline s*(heightMean s T).re + baseline s ^ 2 := by
  have hp := heightMeasure_probability (zero_lt_one.trans ht)
  have hc := amplitude_cont rh s ht
  have hi : Integrable (fun u : ℝ => amplitude s T u) (heightMeasure T) :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun u => amplitude_bound rh s ht (by simp))
  have hi₂ : Integrable (fun u : ℝ => ‖amplitude s T u‖ ^ 2) (heightMeasure T) := by
    apply (integrable_const (1:ℝ)).mono' (hc.norm.pow 2).aestronglyMeasurable
    refine ae_of_all _ fun u => ?_
    change ‖‖amplitude s T u‖ ^ 2‖ ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (amplitude_bound rh s ht (by simp))
  have hi₃ : Integrable (fun u : ℝ => 2 * baseline s * (amplitude s T u).re)
      (heightMeasure T) := hi.re.const_mul _
  have hi₄ : Integrable (fun u : ℝ => ‖amplitude s T u‖ ^ 2 -
      2 * baseline s * (amplitude s T u).re) (heightMeasure T) := hi₂.sub hi₃
  have he : (∫ u : ℝ, (amplitude s T u).re ∂heightMeasure T) =
      (∫ u : ℝ, amplitude s T u ∂heightMeasure T).re := integral_re hi
  unfold centeredEnergy heightMean actualTest transform
  simp only [norm_center,id_eq,one_mul]
  rw [integral_add hi₄ (integrable_const _),
    integral_sub hi₂ hi₃,integral_const_mul,he,integral_const,
    probReal_univ,one_smul]
  simp_rw [amplitude_sq s ht]

def packet (s : Finset Center) (T : ℝ) : ℝ → ℂ :=
  (Ioc T (2*T)).indicator fun u : ℝ => (u:ℂ) * (amplitude s T u - (baseline s : ℂ))

def mellinEnergy (s : Finset Center) (T : ℝ) :=
  (∫ t : ℝ, ‖mellin (packet s T) (-((1/2:ℂ) + (t:ℂ) * Complex.I))‖ ^ 2) /
    (2 * Real.pi * T)

open RiemannResearch.RH.PrimeTreeScalingEnergy

theorem mellin_identity (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) : mellinEnergy s T = centeredEnergy s T := by
  have hp := zero_lt_one.trans ht
  let F := fun u : ℝ => amplitude s T u - (baseline s : ℂ)
  have hc : Continuous F := (amplitude_cont rh s ht).sub continuous_const
  have hi : Ioi 0 ∩ Ioc T (2*T) = Ioc T (2*T) :=
    inter_eq_right.mpr (fun _ h => hp.trans h.1)
  have hm : MellinConvergent (packet s T) (-(1/2:ℂ)) := by
    unfold MellinConvergent
    have he : (fun x : ℝ => (x:ℂ) ^ (-(1/2:ℂ)-1) • packet s T x) =
        (Ioc T (2*T)).indicator (fun x : ℝ =>
          (x:ℂ) ^ (-(1/2:ℂ)-1) • ((x:ℂ) * F x)) := by
      funext x
      by_cases hx : x ∈ Ioc T (2*T) <;> simp [packet, hx, F]
    rw [he,integrableOn_indicator_iff measurableSet_Ioc,inter_comm,hi]
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    have hpw : ContinuousOn (fun x : ℝ => (x:ℂ) ^ (-(1/2:ℂ)-1)) (Icc T (2*T)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
        Or.inl (hp.trans_le hx.1)
    exact hpw.smul (Complex.continuous_ofReal.mul hc).continuousOn
  have he : (fun x : ℝ => ‖packet s T x / (x:ℂ)‖^2) =
      (Ioc T (2*T)).indicator (fun x => ‖F x‖^2) := by
    funext x
    by_cases hx : x ∈ Ioc T (2*T)
    · rw [packet,indicator_of_mem hx,indicator_of_mem hx,mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr (hp.trans hx.1).ne')]
    · simp [packet,hx]
  have hi₂ : IntegrableOn (fun x : ℝ => ‖packet s T x / (x:ℂ)‖^2) (Ioi 0) := by
    rw [he,integrableOn_indicator_iff measurableSet_Ioc,inter_comm,hi]
    exact ((hc.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [mellinEnergy,critical_mellin_plancherel _ hm hi₂,he,
    setIntegral_indicator measurableSet_Ioc,hi,centeredEnergy,expected_eq_intervalMean hp,
    intervalIntegral.integral_of_le (by linarith : T ≤ 2*T)]
  unfold F
  field_simp

/-- The arithmetic input remaining after evaluating the one-sided mean. -/
def EnergyLimit (sine : SineProcessExists) : Prop :=
  ∀ s : Finset Center, Tendsto (mellinEnergy s) atTop (𝓝 (sineTest sine s - baseline s ^ 2))

lemma energy_correction (rh : RiemannHypothesis) (s : Finset Center) :
    Tendsto (fun T => actualTest s T - mellinEnergy s T) atTop (𝓝 (baseline s ^ 2)) := by
  have hr : Tendsto (fun T => (heightMean s T).re) atTop (𝓝 (baseline s)) :=
    (Complex.continuous_re.continuousAt (x := (baseline s:ℂ))).tendsto.comp (heightMean_limit rh s)
  have h := (hr.const_mul (2*baseline s)).sub_const (baseline s^2)
  rw [show 2 * baseline s * baseline s - baseline s ^ 2 = baseline s ^ 2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  rw [mellin_identity rh s ht,centered_identity rh s ht]
  ring

theorem unit_iff_mellin_energy (rh : RiemannHypothesis) (sine : SineProcessExists) :
    UnitLimit (ordinarySine sine) ↔ EnergyLimit sine := by
  change (∀ s, Tendsto (actualTest s) atTop (𝓝 (sineTest sine s))) ↔ _
  constructor
  · intro h s
    apply ((h s).sub (energy_correction rh s)).congr'
    filter_upwards with T
    ring
  · intro h s
    have ht := (h s).add (energy_correction rh s)
    rw [sub_add_cancel] at ht
    apply ht.congr'
    filter_upwards with T
    ring

theorem actual_lower (rh : RiemannHypothesis) (s : Finset Center) {b : ℝ}
    (hb : b < Real.exp (-(s.card : ℝ))) : ∀ᶠ T : ℝ in atTop, b < actualTest s T := by
  have heq : baseline s ^ 2 = Real.exp (-(s.card : ℝ)) := by
    rw [baseline,sq,← Real.exp_add]
    congr 1
    ring
  have h := energy_correction rh s
  rw [heq] at h
  filter_upwards [h.eventually (lt_mem_nhds hb),eventually_gt_atTop (1:ℝ)] with T hu ht
  rw [mellin_identity rh s ht] at hu
  exact lt_of_lt_of_le hu (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

end RiemannResearch.Analysis.UnitProbe
