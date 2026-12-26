import RiemannResearch.Analysis.LiCriterionImport.Hadamard.OrderOne.ZeroCountingBounds
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.RH.WeightedDensityFourierUniqueness
import RiemannResearch.RH.CompactFrequencyMellinEntire
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier uniqueness from actual ordinates

The argument uses Jensen's disk count in Hadamard.ZeroCounting and the
project's Riemann-von Mangoldt lower bound. Simplicity and RH are used
only for the injection of the occurrence labels into the frequency set.
The conclusion is uniqueness, with no sampling stability assertion.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 Metric
open scoped Topology

namespace RiemannResearch.Analysis.OrdinateRigidity
open ActualZeroOrdinate Hadamard
open RiemannResearch.RH.Pareto.SpectralObstruction

/-- Exponential type is incompatible with a superlinear number of
different positive ordinate zeros, unless the function vanishes. -/
theorem entire_unique (rh : RiemannHypothesis)
    (simple : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (L * ‖z‖))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → f ρ.im = 0) (a : ℂ) : f a = 0 := by
  classical
  by_contra ha
  let g := fun z : ℂ => f (z + a)
  have hd : Differentiable ℂ g := hf.comp (differentiable_id.add_const a)
  have h0 : g 0 ≠ 0 := by simpa [g] using ha
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by linarith
  let B := |Real.log C - Real.log ‖g 0‖| + 5*L
  obtain ⟨T, hN, hT, haT, ht⟩ := (eventually_count_ge_log.and
    ((eventually_gt_atTop (1 : ℝ)).and ((eventually_gt_atTop ‖a‖).and
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop
      ((B / Real.log 2) * (16 * Real.pi))))))).exists
  have ht0 : 0 < T := by linarith
  have hR : 0 < 4*T := by positivity
  let D := MeromorphicOn.divisor g (closedBall (0 : ℂ) |4*T|)
  let Z : Set ℂ := {z | z ∈ D.support ∧ ‖z‖ ≤ 4*T/2}
  have hfin : Z.Finite :=
    (D.finiteSupport (isCompact_closedBall (0 : ℂ) |4*T|)).subset (fun _ h => h.1)
  let v : Copies T → ℂ := fun c => (copyOrdinate T c : ℂ) - a
  have hin : Function.Injective (copyOrdinate T) := by
    apply (copyOrdinate_injective_iff T).mpr
    intro ρ hρ
    have hs := (mem_cutoff.mp hρ).1
    exact ⟨RH_implies_on_line rh hs, simple ρ hs⟩
  have hv : Function.Injective v := by
    intro i j h
    exact hin (Complex.ofReal_injective (sub_left_inj.mp h))
  have him : v '' Set.univ ⊆ Z := by
    rintro _ ⟨c,_,rfl⟩
    obtain ⟨hm,hl,hu⟩ := mem_cutoff.mp c.1.property
    have ht' : ‖(copyOrdinate T c : ℂ)‖ ≤ T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < copyOrdinate T c from hl)]
      exact hu
    have hv' : ‖v c‖ ≤ 4*T/2 := (norm_sub_le _ _).trans (by linarith)
    refine ⟨OrderOne.mem_divisor_support_of_zero hd ?_ h0 ?_, hv'⟩
    · rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR]
      linarith
    · simp only [g, v, sub_add_cancel]
      exact hz c.1.1 hm hl
  have hn := Set.ncard_le_ncard him hfin
  rw [Set.ncard_image_of_injective _ hv, ← Finset.coe_univ, Set.ncard_coe_finset,
    Finset.card_univ, card_copies] at hn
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
  have hu : (Ncount 0 T : ℝ) ≤ (B / Real.log 2) * T := by
    have hZ : (Ncount 0 T : ℝ) ≤ (Z.ncard : ℝ) := by exact_mod_cast hn
    refine (hZ.trans hj).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    unfold B
    have hx := le_abs_self (Real.log C - Real.log ‖g 0‖)
    nlinarith [mul_le_mul_of_nonneg_left hT.le (abs_nonneg (Real.log C - Real.log ‖g 0‖))]
  have hh : B / Real.log 2 < 1 / (16 * Real.pi) * Real.log T := by
    rw [one_div, inv_mul_eq_div]
    exact (lt_div_iff₀ (by positivity)).mpr ht
  nlinarith only [hN, hu, mul_lt_mul_of_pos_right hh ht0]

/-- Every fixed nonzero scale works. In particular take k = 2π and
Lebesgue measure restricted to (0,1] for the Fourier band of the sine kernel. -/
theorem samples_unique (rh : RiemannHypothesis)
    (simple : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1)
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
  have he := entire_unique rh simple f hd (le_max_left _ _) (by positivity) hg hz
    ((x : ℂ) / k)
  simpa only [f, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk)] using he

/-- Trivial annihilator of the positive ordinate exponentials on the unit band.
This is the L² completeness criterion in the Fourier convention e^(2πiγu). -/
theorem unit_band (rh : RiemannHypothesis)
    (simple : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1)
    (b : ℝ → ℂ) (hb : MemLp b 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      (∫ u in Ioc (0:ℝ) 1, b u *
        Complex.exp (((-2 * Real.pi * ρ.im * u : ℝ) : ℂ) * Complex.I)) = 0) :
    b =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  apply samples_unique rh simple _ (T := 1) (by norm_num) _ b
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

end RiemannResearch.Analysis.OrdinateRigidity
