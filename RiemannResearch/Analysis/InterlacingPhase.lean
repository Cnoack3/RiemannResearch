import RiemannResearch.Analysis.InterlacingFourier
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Phase loss in the finite interlacing formula

At each step the difference of the two row sums is in the outer frequency
interval. Centering the nodes at a median gives the factor ⌊k/2⌋ in section 3
of `PRIME_ORDINATE_GRAM_CURVATURE.md`.
-/
noncomputable section
open Matrix Finset Set MeasureTheory Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

theorem interlacing_ae {n : ℕ} (x : Fin (n+1) → ℝ) :
    ∀ᵐ y ∂interlacingBox x, ∀ i : Fin n, x i.castSucc ≤ y i ∧ y i ≤ x i.succ := by
  apply eventually_all.mpr
  intro i
  let μ := fun j : Fin n ↦ volume.restrict (Ioc (x j.castSucc) (x j.succ))
  let P := fun t : ℝ ↦ x i.castSucc ≤ t ∧ t ≤ x i.succ
  change ∀ᵐ y ∂Measure.pi μ, P (Function.eval i y)
  apply (Measure.tendsto_eval_ae_ae (μ:=μ) (i:=i)).eventually
  change ∀ᵐ t ∂volume.restrict (Set.Ioc (x i.castSucc) (x i.succ)), P t
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=x i.castSucc) (b:=x i.succ))] with t ht
  exact ⟨ht.1.le, ht.2⟩

theorem interlacing_drop {n : ℕ} {x : Fin (n+1) → ℝ} {y : Fin n → ℝ}
    (h : ∀ i, x i.castSucc ≤ y i ∧ y i ≤ x i.succ) :
    (∑ i, x i) - (∑ i, y i) ∈ Set.Icc (x 0) (x (Fin.last n)) := by
  constructor
  · rw [Fin.sum_univ_succ x]
    linarith only [sum_le_sum (s:=univ) (fun i _ ↦ (h i).2)]
  · rw [Fin.sum_univ_castSucc x]
    linarith only [sum_le_sum (s:=univ) (fun i _ ↦ (h i).1)]

theorem continuous_integrable_interlacing {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (x : Fin (n+1) → ℝ) {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    Integrable f (interlacingBox x) := by
  unfold interlacingBox
  rw [← Measure.restrict_pi_pi]
  have hi : IntegrableOn f (Set.Icc (fun i : Fin n ↦ x i.castSucc) (fun i ↦ x i.succ))
      (volume : Measure (Fin n → ℝ)) := hf.continuousOn.integrableOn_compact isCompact_Icc
  exact hi.mono_set fun y hy ↦
    ⟨fun i ↦ (hy i (Set.mem_univ _)).1.le, fun i ↦ (hy i (Set.mem_univ _)).2⟩

theorem PhaseBound.integral_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} {m : X → ℝ} {r : ℝ} (hf : Integrable f μ) (hm : Integrable m μ)
    (h : ∀ᵐ x ∂μ, PhaseBound (f x) (m x) r) :
    PhaseBound (∫ x, f x ∂μ) (∫ x, m x ∂μ) r := by
  constructor
  · exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hf.norm hm (h.mono fun _ H ↦ H.norm_le))
  · rw [← show (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im from Complex.imCLM.integral_comp_comm hf,
      ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae hf.im.abs (hm.const_mul _) (h.mono fun _ H ↦ H.im_le))
  · rw [← show (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re from Complex.reCLM.integral_comp_comm hf,
      ← integral_sub (f:=fun t ↦ (f t).re) hf.re hm, show r^2*(∫ x, m x ∂μ)/2 = (r^2/2)*(∫ x, m x ∂μ) by ring,
      ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hf.re.sub hm).abs (hm.const_mul _)
        (h.mono fun _ H ↦ H.re_le.trans_eq (by ring)))

theorem interlacing_phaseBound {n : ℕ} {c d : ℝ} (hc : c ≠ 0) (hd : 0 ≤ d)
    (x u : Fin n → ℝ) (hx : Monotone x) (hxd : ∀ i, |x i| ≤ d) (hu : Function.Injective u) :
    PhaseBound (fourierAlternant c x u / alternantScale c u) (dividedAlternant x)
      (|c| * d * ∑ j, |u j|) := by
  induction n with
  | zero =>
      simpa [fourierAlternant, alternantScale, dividedAlternant] using
        (show PhaseBound (1:ℂ) 1 0 from ⟨by simp, by simp, by simp⟩)
  | succ n ih =>
      let v := fun j : Fin n ↦ u j.succ
      have hv : Function.Injective v := hu.comp (Fin.succ_injective n)
      have hfactor : interlacingStepFactor c u ≠ 0 := by
        have hh := alternantScale_ne_zero hc hu
        rw [alternantScale_succ] at hh
        exact left_ne_zero_of_mul hh
      let f := fun y : Fin n → ℝ ↦ wave c (u 0) ((∑ i, x i)- ∑ i, y i) *
        (fourierAlternant c y v / alternantScale c v)
      have he : fourierAlternant c x u / alternantScale c u = ∫ y, f y ∂interlacingBox x := by
        simp only [f, ← mul_div_assoc]
        rw [interlacing_fourier_det c x u hx, alternantScale_succ, integral_div]
        dsimp [v]
        field_simp
      rw [he, interlacing_mass x hx]
      apply PhaseBound.integral_ae
      · apply continuous_integrable_interlacing
        dsimp only [f, fourierAlternant, wave]
        fun_prop
      · apply continuous_integrable_interlacing
        unfold dividedAlternant
        fun_prop
      filter_upwards [interlacing_ae x] with y hy
      have hyx : Monotone y := by
        apply monotone_iff_forall_lt.mpr
        intro i j hij
        exact (hy i).2.trans ((hx (show i.succ ≤ j.castSucc by exact hij)).trans (hy j).1)
      have hyd : ∀ i, |y i| ≤ d := fun i ↦ abs_le.mpr
        ⟨(abs_le.mp (hxd _)).1.trans (hy i).1, (hy i).2.trans (abs_le.mp (hxd _)).2⟩
      have hs := interlacing_drop hy
      have habs : |(∑ i, x i)- ∑ i, y i| ≤ d := abs_le.mpr
        ⟨(abs_le.mp (hxd _)).1.trans hs.1, hs.2.trans (abs_le.mp (hxd _)).2⟩
      have hp := (wave_phaseBound c (u 0) ((∑ i, x i)- ∑ i, y i)).radius_mono
        (abs_nonneg _) (show |c * u 0 * ((∑ i, x i)- ∑ i, y i)| ≤ |c| * d * |u 0| by
          rw [abs_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring))
      have H := hp.mul (ih y v hyx hyd hv) (by positivity) (by positivity)
      simpa only [f, one_mul, Fin.sum_univ_succ (fun j ↦ |u j|), mul_add, v] using H

theorem PhaseBound.square_loss {z : ℂ} {m r : ℝ} (h : PhaseBound z m r) :
    0 ≤ m^2-‖z‖^2 ∧ m^2-‖z‖^2 ≤ m^2 * min 1 (r^2) := by
  have hm := (norm_nonneg z).trans h.norm_le
  have hpos := pow_le_pow_left₀ (norm_nonneg z) h.norm_le 2
  have hr := (abs_le.mp h.re_le).1
  have hdiff := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*m by positivity)
  have hn := Complex.re_le_norm z
  refine ⟨sub_nonneg.mpr hpos, ?_⟩
  rw [mul_min_of_nonneg _ _ (sq_nonneg m), mul_one]
  exact le_min (by linarith [sq_nonneg ‖z‖])
    (by nlinarith only [hdiff, mul_le_mul_of_nonneg_left hn hm, sq_nonneg (m-‖z‖)])

end RiemannResearch.Analysis.PrimeGramCurvature
