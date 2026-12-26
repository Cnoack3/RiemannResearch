import RiemannResearch.Analysis.LiCriterionImport.Hadamard.OrderOne.ZeroCountingBounds
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualCriticalProportionDisplacement
import RiemannResearch.Analysis.ActualDistinctOrdinateProportion
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.RH.WeightedDensityFourierUniqueness
import RiemannResearch.RH.CompactFrequencyMellinEntire
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Final
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier uniqueness from actual ordinates

Source: user-provided distinct-height argument. The cumulative Montgomery–Taylor
bound in ActualCriticalProportionDisplacement and Riemann–von Mangoldt
supply more than linearly many distinct positive heights. Jensen counts
their translates without using any injectivity of the occurrence labels.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 Metric
open scoped Topology

namespace RiemannResearch.Analysis.OrdinateRigidity
open ActualZeroOrdinate Hadamard
open RiemannResearch.RH.Pareto.SpectralObstruction

/-- A convenient unconditional count. The denominator in the proportion
counts multiplicities. The left side of Jensen's inequality must not. -/
theorem eventually_distinct_ge_log :
    ∀ᶠ T : ℝ in atTop, (1 / (4 * Real.pi)) * T * Real.log T ≤
      ((distinctOrdinates T).card : ℝ) := by
  obtain ⟨H, hH⟩ := montgomeryTaylor_distinctCriticalProportion.distinct_ordinates
    (ThmD.HD 1 - 4/7) (by linarith [VerticalWindows.HD_gt_two_thirds])
  filter_upwards [eventually_count_ge_seven_log, eventually_ge_atTop H] with T hN hT
  have hD := hH T hT
  rw [sub_sub_cancel] at hD
  calc
    _ = 4/7 * ((7 / (16 * Real.pi)) * T * Real.log T) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 4/7)).trans hD

theorem eventually_distinct_gt_linear (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, B * T < ((distinctOrdinates T).card : ℝ) := by
  filter_upwards [eventually_distinct_ge_log, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (B * (4 * Real.pi)))]
    with T hD hT ht
  have hh : B < 1 / (4 * Real.pi) * Real.log T := by
    rw [one_div, inv_mul_eq_div]
    exact (lt_div_iff₀ (by positivity)).mpr ht
  rw [mul_right_comm] at hD
  exact (mul_lt_mul_of_pos_right hh hT).trans_le hD

/-- Uniform Jensen bound for every finite set of distinct positive real
zeros of an entire function of exponential type nonzero at a. -/
theorem positive_zero_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (L * ‖z‖)) {a : ℂ} (ha : f a ≠ 0) :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧ ∀ T ≥ H, ∀ S : Finset ℝ,
      (∀ x ∈ S, 0 < x ∧ x ≤ T ∧ f x = 0) → (S.card : ℝ) ≤ B * T := by
  classical
  let g := fun z : ℂ => f (z + a)
  have hd : Differentiable ℂ g := hf.comp (differentiable_id.add_const a)
  have h0 : g 0 ≠ 0 := by simpa [g] using ha
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by linarith
  let B := |Real.log C - Real.log ‖g 0‖| + 5*L
  refine ⟨max 1 (B / Real.log 2), 1 + ‖a‖, by positivity, by positivity, ?_⟩
  intro T hTH S hs
  have hT : 1 ≤ T := by linarith [norm_nonneg a]
  have haT : ‖a‖ ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hR : 0 < 4*T := by positivity
  let D := MeromorphicOn.divisor g (closedBall (0 : ℂ) |4*T|)
  let Z : Set ℂ := {z | z ∈ D.support ∧ ‖z‖ ≤ 4*T/2}
  have hfin : Z.Finite :=
    (D.finiteSupport (isCompact_closedBall (0 : ℂ) |4*T|)).subset (fun _ h => h.1)
  let v : ℝ → ℂ := fun γ => (γ : ℂ) - a
  have hv : Function.Injective v := fun _ _ h => Complex.ofReal_injective (sub_left_inj.mp h)
  have him : v '' (S : Set ℝ) ⊆ Z := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hl, hu, hz⟩ := hs γ hγ
    have ht' : ‖(γ : ℂ)‖ ≤ T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      exact hu
    have hv' : ‖v γ‖ ≤ 4*T/2 := (norm_sub_le _ _).trans (by linarith)
    refine ⟨OrderOne.mem_divisor_support_of_zero hd ?_ h0 ?_, hv'⟩
    · rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR]
      linarith
    · simp only [g, v, sub_add_cancel]
      exact hz
  have hn := Set.ncard_le_ncard him hfin
  rw [Set.ncard_image_of_injective _ hv, Set.ncard_coe_finset] at hn
  have hj := ZeroCounting.card_zeros_le_of_max_one_maxModulus g hR hd h0
  have hmax : max 1 (maxModulus g (4*T)) ≤ C * Real.exp (L * (5*T)) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by positivity))
    apply maxModulus_le_of_forall_norm_le g hd.continuous hR.le
    intro z hz'
    exact (hg _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [norm_add_le z a]) hL)) hc.le)
  have he := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at he
  have hu : (S.card : ℝ) ≤ (B / Real.log 2) * T := by
    have hZ : (S.card : ℝ) ≤ (Z.ncard : ℝ) := by exact_mod_cast hn
    refine (hZ.trans hj).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    unfold B
    have hx := le_abs_self (Real.log C - Real.log ‖g 0‖)
    nlinarith [mul_le_mul_of_nonneg_left hT (abs_nonneg (Real.log C - Real.log ‖g 0‖))]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)

/-- Exponential type is incompatible with a superlinear number of
different positive ordinate zeros, unless the function vanishes. -/
theorem entire_unique
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (L * ‖z‖))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → f ρ.im = 0) (a : ℂ) : f a = 0 := by
  classical
  by_contra ha
  obtain ⟨B,H,_,_,h⟩ := positive_zero_bound f hf hC hL hg ha
  obtain ⟨T,hD,hT⟩ := ((eventually_distinct_gt_linear B).and (eventually_ge_atTop H)).exists
  apply hD.not_ge
  apply h T hT
  intro γ hγ
  obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp (show γ ∈ (cutoff T).image Complex.im from hγ)
  obtain ⟨hm,hl,hu⟩ := mem_cutoff.mp hρ
  exact ⟨hl, hu, hz ρ hm hl⟩

/-- Every fixed nonzero scale works. In particular take k = 2π and
Lebesgue measure restricted to (0,1] for the Fourier band of the sine kernel. -/
theorem samples_unique
    (μ : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) (hs : ∀ᵐ u ∂μ, |u| ≤ T)
    (b : ℝ → ℂ) (hb : Integrable b μ) {k : ℝ} (hk : k ≠ 0)
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      densityFourier μ b ((k : ℂ) * ρ.im) = 0) :
    b =ᵐ[μ] 0 := by
  let f := fun z : ℂ => densityFourier μ b ((k : ℂ) * z)
  have hd : Differentiable ℂ f := (densityFourier_differentiable T hT μ b hb hs).comp
    (show Differentiable ℂ (fun z : ℂ => (k : ℂ) * z) by fun_prop)
  let C := max 1 (∫ u, ‖b u‖ ∂μ)
  have hg (z : ℂ) : ‖f z‖ ≤ C * Real.exp (T * |k| * ‖z‖) := by
    refine (densityFourier_norm_le_exp T μ b hb hs _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  apply densityFourier_zero_implies_density_zero μ b hb
  intro x
  have he := entire_unique f hd (le_max_left _ _) (by positivity) hg hz
    ((x : ℂ) / k)
  simpa only [f, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk)] using he

/-- Trivial annihilator of the positive ordinate exponentials on the unit band.
This is the L² completeness criterion in the Fourier convention e^(2πiγu). -/
theorem unit_band
    (b : ℝ → ℂ) (hb : MemLp b 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      (∫ u in Ioc (0:ℝ) 1, b u *
        Complex.exp (((-2 * Real.pi * ρ.im * u : ℝ) : ℂ) * Complex.I)) = 0) :
    b =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  apply samples_unique _ (T := 1) (by norm_num) _ b
    (hb.integrable (by norm_num)) (k := 2 * Real.pi) (by positivity)
  · intro ρ hρ hp
    rw [← hz ρ hρ hp]
    unfold densityFourier
    apply integral_congr_ae
    filter_upwards [] with u
    congr 2
    push_cast
    ring
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    rw [abs_of_pos hu.1]
    exact hu.2

/-- Every proposed unweighted upper frame constant fails on an indicator
of a subinterval of the unit band. Its squared L² norm is exactly h.
Each height in the finite sum occurs only once. -/
theorem indicator_exceeds_bound (B : ℝ) :
    ∃ T h : ℝ, 0 < h ∧ h ≤ 1 ∧
      B * h < ∑ γ ∈ distinctOrdinates T,
        ‖∫ u in Ioc (0:ℝ) h,
          Complex.exp (((-2 * Real.pi * γ * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  obtain ⟨T, hD, hT⟩ := ((eventually_distinct_gt_linear (8 * Real.pi * B)).and
    (eventually_gt_atTop (1 : ℝ))).exists
  have ht : 0 < T := by linarith
  let h := 1 / (2 * Real.pi * T)
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  refine ⟨T, h, hh, hh1, ?_⟩
  calc
    B * h = 8 * Real.pi * B * T * (h / 2) ^ 2 := by
      unfold h
      field_simp <;> ring
    _ < ((distinctOrdinates T).card : ℝ) * (h / 2) ^ 2 :=
      mul_lt_mul_of_pos_right hD (by positivity)
    _ = ∑ _γ ∈ distinctOrdinates T, (h / 2) ^ 2 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro γ hγ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp
        (show γ ∈ (cutoff T).image Complex.im from hγ)
      obtain ⟨_, hp, hu⟩ := mem_cutoff.mp hρ
      let F (u : ℝ) := Complex.exp (((-2 * Real.pi * ρ.im * u : ℝ) : ℂ) * Complex.I)
      have hi : IntegrableOn F (Ioc 0 h) :=
        ((show Continuous F by unfold F; fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hr : h / 2 ≤ ‖∫ u in Ioc (0:ℝ) h, F u‖ := by
        let _ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) h)) :=
          ⟨by simp [Real.volume_Ioc]⟩
        calc
          _ = ∫ _u in Ioc (0:ℝ) h, (1 / 2 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, smul_eq_mul]
            ring
          _ ≤ ∫ u in Ioc (0:ℝ) h, (F u).re := by
            refine integral_mono_ae (integrable_const _) (Integrable.re hi) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hU
            have hpos : 0 ≤ 2 * Real.pi * ρ.im * u :=
              mul_nonneg (by positivity) hU.1.le
            have hmax : 2 * Real.pi * ρ.im * u ≤ 1 := by
              calc
                _ ≤ 2 * Real.pi * T * h := mul_le_mul
                  (mul_le_mul_of_nonneg_left hu (by positivity)) hU.2 hU.1.le (by positivity)
                _ = 1 := by unfold h; field_simp
            simp only [F, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
            nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ρ.im * u)]
          _ = (∫ u in Ioc (0:ℝ) h, F u).re := integral_re hi
          _ ≤ _ := Complex.re_le_norm _
      exact pow_le_pow_left₀ (by positivity) hr 2

end RiemannResearch.Analysis.OrdinateRigidity
