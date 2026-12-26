import RiemannResearch.RH.PrimeCellMellinLaw
import RiemannResearch.RH.MellinFrequencyLogUpper
import RiemannResearch.Analysis.MellinMovingHeight
import RiemannResearch.Analysis.GramWindowTraceLimit
import RiemannResearch.RH.ParetoResidueBandRows

/-!
# A uniform dip of the unfolding near an actual critical zero

The cutoff here is in the physical variable. The head retains the difference
of both critical multipliers. The complete two tails are bounded separately.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PrimeCell
open MellinFrequency CoefficientStabilization

private theorem chord_le (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ 2*|x| := by
  by_cases hx : |x| ≤ 1
  · have h : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa [norm_mul,Real.norm_eq_abs] using hx
    simpa [norm_mul,Real.norm_eq_abs] using Complex.norm_exp_sub_one_le h
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I,norm_one]
    linarith

private theorem critical_square (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖paretoMellinKernel (criticalPoint t) x‖ ^ 2 = x⁻¹ := by
  rw [paretoMellinKernel_norm_sq _ hx, criticalPoint_re]
  norm_num [Real.rpow_neg_one]

theorem critical_difference (t u : ℝ) {x X : ℝ} (hx : x ∈ Ioc 1 X) :
    ‖paretoMellinKernel (criticalPoint t) x - paretoMellinKernel (criticalPoint u) x‖ ^ 2 ≤
      (2 * |u - t| * Real.log X) ^ 2 * x⁻¹ := by
  have hp : 0 < x := zero_lt_one.trans hx.1
  have h0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : paretoMellinKernel (criticalPoint t) x =
      Complex.exp ((((u-t)*Real.log x : ℝ) : ℂ)*Complex.I) *
        paretoMellinKernel (criticalPoint u) x := by
    unfold paretoMellinKernel
    rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_add,
      ← Complex.ofReal_log hp.le]
    unfold criticalPoint
    push_cast
    congr 1
    ring
  rw [he, ← sub_one_mul, norm_mul, mul_pow, critical_square _ hp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (chord_le _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx.1.le), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hx.2) (by positivity)

private theorem head_difference (f : ThresholdHilbert) (t u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖∫ x : ℝ in Ioc 1 X, mellinWeightedStep f x *
      (paretoMellinKernel (criticalPoint t) x - paretoMellinKernel (criticalPoint u) x)‖ ≤
      ‖f‖ * (2 * |u-t| * Real.log X) * Real.sqrt (Real.log X) := by
  have hp : 0 < X := zero_lt_one.trans_le hX
  have hlog := Real.log_nonneg hX
  have hsub : Ioc (1 : ℝ) X ⊆ Ioi 1 := fun _ hx => hx.1
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 1 X) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 X) :=
      continuousOn_id.inv₀ fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let K (v : ℝ) := paretoMellinKernel (criticalPoint v)
  have hK (v : ℝ) : MemLp (K v) 2 (volume.restrict (Ioc 1 X)) := by
    have hm : Measurable (K v) := Complex.continuous_ofReal.measurable.pow_const _
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply hinv.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (critical_square v (zero_lt_one.trans hx.1)).symm
  have hd := (hK t).sub (hK u)
  let A := 2 * |u-t| * Real.log X
  have henergy : (∫ x in Ioc 1 X, ‖(K t - K u) x‖ ^ 2) ≤ A ^ 2 * Real.log X := by
    calc
      _ ≤ ∫ x : ℝ in Ioc 1 X, A ^ 2 * x⁻¹ := by
        apply integral_mono_ae
          ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd) (hinv.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact critical_difference t u hx
      _ = _ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hX,
          integral_inv_of_pos zero_lt_one hp, div_one]
  have hW := mellinWeightedStep_memLp f
  have hWi := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hcut : (∫ x : ℝ in Ioc 1 X, ‖mellinWeightedStep f x‖ ^ 2) ≤ ‖f‖ ^ 2 :=
    (setIntegral_mono_set hWi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans (mellinWeightedStep_energy f).le
  have hc := RemoteLaplaceTail.norm_integral_mul_sq_le
    (hW.mono_measure (Measure.restrict_mono hsub le_rfl)) hd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖f‖ * (2 * |u-t| * Real.log X) *
    Real.sqrt (Real.log X))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hlog, mul_assoc]
  exact hc.trans (mul_le_mul hcut henergy (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))

/-- Two complete tails and a head controlled by the change in critical phase. -/
theorem cutoff_difference (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (t u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖paretoMellin f (criticalPoint t) - paretoMellin f (criticalPoint u)‖ ≤
      ‖f‖ * (2 * |u-t| * Real.log X) * Real.sqrt (Real.log X) + 4 * B / Real.sqrt X := by
  let F (v x : ℝ) := (hilbertSequence f ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-criticalPoint v - 1)
  have hi (v : ℝ) : IntegrableOn (F v) (Ioi 1) :=
    @paretoMellin_step_integrable_of_bounded f _ hf (criticalPoint v)
      (by rw [criticalPoint_re]; norm_num)
  have hsub : Ioc (1 : ℝ) X ⊆ Ioi 1 := fun _ hx => hx.1
  have hd : Disjoint (Ioc 1 X) (Ioi X) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have he (v : ℝ) : paretoMellin f (criticalPoint v) =
      (∫ x in Ioc 1 X, F v x) + ∫ x in Ioi X, F v x := by
    rw [paretoMellin_eq_step_integral, ← setIntegral_union hd measurableSet_Ioi
      ((hi v).mono_set hsub) ((hi v).mono_set (Ioi_subset_Ioi hX)), Ioc_union_Ioi_eq_Ioi hX]
  have ht (v : ℝ) : ‖∫ x in Ioi X, F v x‖ ≤ 2 * B / Real.sqrt X := by
    have h := critical_complex_step_tail_bound (fun j => (hilbertSequence f j : ℂ))
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) (norm_nonneg f)
      (mellinWeightedStep_memLp f) (mellinWeightedStep_energy f).le v hX le_rfl
    simpa only [div_self (zero_lt_one.trans_le hX).ne', Real.log_one, Real.sqrt_zero,
      mul_zero, zero_add] using h
  have hb : (∫ x in Ioc 1 X, F t x) - (∫ x in Ioc 1 X, F u x) =
      ∫ x : ℝ in Ioc 1 X, mellinWeightedStep f x *
        (paretoMellinKernel (criticalPoint t) x - paretoMellinKernel (criticalPoint u) x) := by
    rw [← integral_sub ((hi t).mono_set hsub) ((hi u).mono_set hsub)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx.1).ne'
    dsimp [F, paretoMellinKernel, mellinWeightedStep]
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    ring
  rw [he t, he u, add_sub_add_comm, hb]
  refine (norm_add_le _ _).trans (add_le_add (head_difference f t u hX) ?_)
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (ht t) (ht u)).trans_eq (by ring)

/-- A real bound for either component on the prime span controls its squared
evaluation norm. -/
private theorem component_bound (n : ℕ) (t : ℝ) (J : ℂ →L[ℝ] ℝ)
    (hJ : ∀ z, |J z| ≤ ‖z‖) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ f ∈ primeSpan n, ‖paretoMellin f (criticalPoint t)‖ ≤ A * ‖f‖) :
    ∑ i : Fin n, (J (primeFeature i.val t))^2 ≤ A^2 := by
  let w := ∑ i : Fin n, J (primeFeature i.val t) • mode i.val
  have hw : w ∈ primeSpan n := (primeSpan n).sum_mem fun i _ =>
    (primeSpan n).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have he (i : Fin n) : inner ℝ w (mode i.val) = J (primeFeature i.val t) := by
    rw [real_inner_comm]
    exact (orth.comp (fun j : Fin n => j.val) Fin.val_injective).inner_right_fintype
      (fun j => J (primeFeature j.val t)) i
  have hs : ‖w‖ ^ 2 = ∑ i : Fin n, (J (primeFeature i.val t))^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ w (∑ i : Fin n, J (primeFeature i.val t) • mode i.val) = _
    simp only [inner_sum, real_inner_smul_right, he, pow_two]
  have hb : ‖w‖ ^ 2 ≤ A * ‖w‖ := by
    rw [← real_inner_self_eq_norm_sq, ← eval_real J t w n he w hw]
    exact ((le_abs_self _).trans (hJ _)).trans (h w hw)
  rw [← hs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg w) with h0|h0
  · rwa [← h0]
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using hb) h0

theorem prime_diagonal_bound (n : ℕ) (t : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ f ∈ primeSpan n, ‖paretoMellin f (criticalPoint t)‖ ≤ A * ‖f‖) :
    (primeKernel n t t).re ≤ 2 * A ^ 2 := by
  rw [diagonal, two_mul]
  have he (z : ℂ) : ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z)^2 := by
    change ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp_rw [he, Finset.sum_add_distrib]
  exact add_le_add (component_bound n t _ Complex.abs_re_le_norm hA h)
    (component_bound n t _ Complex.abs_im_le_norm hA h)

def width (n : ℕ) := Real.log ((((n : ℝ) + 1) ^ 2) ^ 2)

theorem width_nonneg (n : ℕ) : 0 ≤ width n :=
  Real.log_nonneg (one_le_pow₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))

theorem legal_at_pin {u : ℝ} (hz : riemannZeta (criticalPoint u) = 0)
    (n : ℕ) (f : ThresholdHilbert) (hf : f ∈ finiteSpace n) (t : ℝ) :
    ‖paretoMellin f (criticalPoint t)‖ ≤
      (2 * |u-t| * width n * Real.sqrt (width n) + 16) * ‖f‖ := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hX : 1 ≤ (a ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ ha)
  have h := cutoff_difference f (finiteSpace_sequence_abs_le n f hf) t u hX
  rw [finiteLegalFeature_at_criticalZero _ hf hz, sub_zero] at h
  rw [Real.sqrt_sq (sq_nonneg a)] at h
  have hn : Real.sqrt (n : ℝ) ≤ a := by
    have hc := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [a]
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1)]
  have hb : 2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) ≤ 4 * a ^ 2 := by
    calc
      _ ≤ 2 * (2 * (n : ℝ) + 1) * a := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ _ := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htail : 4 * (2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) * ‖f‖) / a ^ 2 ≤ 16 * ‖f‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ha))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg f)]
  change _ ≤ (2 * |u-t| * Real.log ((a^2)^2) * Real.sqrt (Real.log ((a^2)^2)) + 16) * ‖f‖
  linarith only [h, htail]

theorem prime_at_pin {u : ℝ} (hz : riemannZeta (criticalPoint u) = 0)
    (n : ℕ) (t : ℝ) :
    (primeKernel n t t).re ≤
      2 * (2 * |u-t| * width (prime n) * Real.sqrt (width (prime n)) + 16)^2 := by
  have := width_nonneg (prime n)
  exact prime_diagonal_bound n t (by positivity) fun f hf =>
    legal_at_pin hz _ f (primeSpan_le n hf) t

/-- Density with respect to dx when the angular frequency is y + 2πx/D. -/
def unfolded (n : ℕ) (D y x : ℝ) : ℝ :=
  (primeKernel n (y + 2 * Real.pi * x / D) (y + 2 * Real.pi * x / D)).re / D

theorem unfolded_continuous (n : ℕ) (D y : ℝ) : Continuous (unfolded n D y) := by
  unfold unfolded
  simp_rw [diagonal]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact (((primeFeature_continuous i.val).comp (by fun_prop :
    Continuous fun x : ℝ => y + 2 * Real.pi * x / D)).norm).pow 2

theorem unfolded_half {D C r y z x : ℝ} {n : ℕ}
    (hD : 64 ≤ Real.sqrt D) (hp : 0 < D) (hC : 0 ≤ C)
    (hw : width (prime n) ≤ C * D)
    (hr : 0 ≤ r) (hs : 4 * Real.pi * r * C * Real.sqrt C ≤ 1 / 4)
    (hz : riemannZeta (criticalPoint (y + 2 * Real.pi * z / D)) = 0)
    (hx : |z - x| ≤ r) :
    unfolded n D y x ≤ 1 / 2 := by
  let w := width (prime n)
  have h0 : 0 ≤ w := width_nonneg _
  have ha : |y + 2 * Real.pi * z / D - (y + 2 * Real.pi * x / D)| ≤ 2 * Real.pi * r / D := by
    rw [show y + 2 * Real.pi * z / D - (y + 2 * Real.pi * x / D) =
      2 * Real.pi * (z - x) / D by ring, abs_div, abs_mul, abs_of_pos hp,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hp.le
  have hb : 2 * |y + 2 * Real.pi * z / D - (y + 2 * Real.pi * x / D)| * w *
      Real.sqrt w + 16 ≤ Real.sqrt D / 2 := by
    calc
      _ ≤ 2 * (2 * Real.pi * r / D) * (C * D) * Real.sqrt (C * D) + 16 := by
        have hw' : w ≤ C * D := hw
        gcongr
      _ = 4 * Real.pi * r * C * Real.sqrt C * Real.sqrt D + 16 := by
        rw [Real.sqrt_mul hC]; field_simp; ring
      _ ≤ _ := by linarith only [hD, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg D)]
  unfold unfolded
  apply (div_le_iff₀ hp).mpr
  refine (prime_at_pin hz n _).trans ?_
  have h2 := pow_le_pow_left₀ (by positivity) hb 2
  change 2 * (2 * _ * w * Real.sqrt w + 16)^2 ≤ _
  nlinarith only [h2, Real.sq_sqrt hp.le]

/-- A whole interval loses at least r units of trace relative to sine.
The result permits any phase gauge since it only uses the diagonal. -/
theorem trace_deficit {D C r y z : ℝ} {n : ℕ}
    (hD : 64 ≤ Real.sqrt D) (hp : 0 < D) (hC : 0 ≤ C)
    (hw : width (prime n) ≤ C * D)
    (hr : 0 ≤ r) (hs : 4 * Real.pi * r * C * Real.sqrt C ≤ 1 / 4)
    (hz : riemannZeta (criticalPoint (y + 2 * Real.pi * z / D)) = 0) :
    r ≤ ∫ x in Icc (z - r) (z + r), (1 - unfolded n D y x) := by
  have hv : (∫ _x : ℝ in Icc (z - r) (z + r), (1 / 2 : ℝ)) = r := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : z - r ≤ z + r),
      smul_eq_mul]
    ring
  refine hv.ge.trans ?_
  apply setIntegral_mono_on (continuous_const.integrableOn_Icc)
    ((continuous_const.sub (unfolded_continuous n D y)).integrableOn_Icc) measurableSet_Icc
  intro x hx
  have hu := unfolded_half hD hp hC hw hr hs hz
    (show |z - x| ≤ r from abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  change (1 : ℝ) / 2 ≤ 1 - unfolded n D y x
  linarith only [hu]

open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.MontgomeryPositiveGap RiemannResearch.Analysis.VerticalDisk
open RiemannResearch.Analysis.MellinMovingHeight Zeta23

/-- Recover the unfolded pin from a hit, using the actual ordinate count. -/
theorem pin_of_hit (hRH : RiemannHypothesis) {T y : ℝ} (hp : 0 < Real.log T)
    (hh : translatedCount T 0 1 y ≠ 0) :
    ∃ z ∈ Icc (0 : ℝ) 1, riemannZeta (criticalPoint (y + 2 * Real.pi * z / Real.log T)) = 0 := by
  have hn : Ncount y (y + 2*Real.pi / Real.log T) ≠ 0 := by
    simpa [translatedCount, unfoldingScale, one_div] using hh
  have hs : (zerosIn y (y + 2*Real.pi / Real.log T)).Nonempty := by
    by_contra he
    rw [Ncount, Set.not_nonempty_iff_eq_empty.mp he] at hn
    simp at hn
  obtain ⟨ρ, hρ, hl, hu⟩ := hs
  have hc := RH_implies_on_line hRH hρ
  have hpi : 0 < 2 * Real.pi := by positivity
  let z := (ρ.im-y) * Real.log T / (2 * Real.pi)
  have h1 : z ≤ 1 := by
    have h := (le_div_iff₀ hp).mp (show ρ.im-y ≤ 2*Real.pi / Real.log T by linarith)
    exact (div_le_one hpi).mpr h
  refine ⟨z, ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) hp.le) hpi.le, h1⟩, ?_⟩
  have he : y + 2 * Real.pi * z / Real.log T = ρ.im := by
    unfold z
    field_simp
    ring
  have he' : criticalPoint ρ.im = ρ := by
    apply Complex.ext
    · rw [criticalPoint_re, hc]
    · simp [criticalPoint]
  rw [he, he']
  exact hρ.1

/-- On a fixed compact interval containing [-r,1+r], any nonnegative measurable
error dominating all these subinterval trace defects has a positive expected
truncation. This applies in particular to a local trace norm by compression. -/
theorem moving_deficit (hRH : RiemannHypothesis) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hs : 4 * Real.pi * r * C * Real.sqrt C ≤ 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ∀ n : ℕ, width (prime n) ≤ C * Real.log T →
      ∀ E : ℝ → ℝ, (∀ y, 0 ≤ E y) → Integrable (fun y => min r (E y)) (heightMeasure T) →
        (∀ y, ∀ z ∈ Icc (0 : ℝ) 1,
          (∫ x in Icc (z - r) (z + r), (1 - unfolded n (Real.log T) y x)) ≤ E y) →
        c ≤ ∫ y, min r (E y) ∂heightMeasure T := by
  obtain ⟨b,hb,h⟩ := zeroHit_positive
  refine ⟨r*b, mul_pos hr hb, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4096 : ℝ))]
    with T hT hD
  have hp : 0 < Real.log T := by linarith
  have h64 : 64 ≤ Real.sqrt (Real.log T) := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (Real.log T)]
  intro n hw E hE hi hdom
  let F (y : ℝ) := min 1 (translatedCount T 0 1 y : ℝ)
  have hF : Integrable F (heightMeasure T) := by
    by_contra hno
    change b ≤ ∫ y, F y ∂heightMeasure T at hT
    rw [integral_undef hno] at hT
    exact hb.not_ge hT
  refine (mul_le_mul_of_nonneg_left hT hr.le).trans ?_
  change r * (∫ y, F y ∂heightMeasure T) ≤ _
  rw [← integral_const_mul]
  apply integral_mono (hF.const_mul r) hi
  intro y
  by_cases hh : translatedCount T 0 1 y = 0
  · change r * min 1 (translatedCount T 0 1 y : ℝ) ≤ min r (E y)
    rw [hh, Nat.cast_zero, min_eq_right zero_le_one, mul_zero]
    exact le_min hr.le (hE y)
  obtain ⟨z,hz,he⟩ := pin_of_hit hRH hp hh
  have hle := (trace_deficit h64 hp hC hw hr.le hs he).trans (hdom y z hz)
  change r * F y ≤ min r (E y)
  rw [min_eq_left hle]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show F y ≤ 1 from min_le_left _ _) hr.le

open scoped ENNReal
open RiemannResearch.Analysis HilbertNuclear
open ResidueMellin (bandRow bandRow_inner residueSine_diag continuous_bandRow
  exists_countable_band_basis)

/-- Spatial Gram row for a choice of phase g on the unfolded window. -/
def row (n : ℕ) (D y : ℝ) (g : ℝ → ℂ) (x : ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => star (g x * primeFeature i.val (y + 2 * Real.pi * x / D)) /
    (Real.sqrt D : ℂ)

theorem row_norm (n : ℕ) {D : ℝ} (hp : 0 < D) (y : ℝ) {g : ℝ → ℂ}
    (hg : ∀ x, ‖g x‖ = 1) (x : ℝ) : ‖row n D y g x‖ ^ 2 = unfolded n D y x := by
  rw [EuclideanSpace.norm_sq_eq, unfolded, diagonal, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change ‖star (g x * primeFeature i.val (y + 2 * Real.pi * x / D)) /
    (Real.sqrt D : ℂ)‖ ^ 2 = _
  rw [norm_div, norm_star, norm_mul, hg, one_mul, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le]

theorem row_continuous (n : ℕ) (D y : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (row n D y g) := by
  unfold row
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (hg.mul ((primeFeature_continuous i.val).comp (by fun_prop :
    Continuous fun x : ℝ => y + 2 * Real.pi * x / D))).star.div_const _

private theorem on_interval {F : Type*} [NormedAddCommGroup F] {v : ℝ → F}
    (hv : Continuous v) (a b : ℝ) : MemLp v 2 (volume.restrict (Icc a b)) := by
  apply (integrable_norm_rpow_iff hv.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp
  have hc : Continuous (fun x => ‖v x‖ ^ 2) := by fun_prop
  have hi : Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict (Icc a b)) := hc.integrableOn_Icc
  simpa using hi

def spatial (n : ℕ) (D y a b : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :=
  GramWindow.operator (on_interval (row_continuous n D y hg) a b)

def sineSpatial (a b : ℝ) := GramWindow.operator (on_interval continuous_bandRow a b)

/-- Lower bound in the project's nuclear norm, for the true prime projection
and a band of width one. A continuous unit-modulus phase is arbitrary. -/
theorem nuclear_deficit {D C r y z : ℝ} {n : ℕ} {g : ℝ → ℂ}
    (hg : Continuous g) (h1 : ∀ x, ‖g x‖ = 1)
    (hD : 64 ≤ Real.sqrt D) (hp : 0 < D) (hC : 0 ≤ C)
    (hw : width (prime n) ≤ C * D)
    (hr : 0 ≤ r) (hs : 4 * Real.pi * r * C * Real.sqrt C ≤ 1 / 4)
    (hz : riemannZeta (criticalPoint (y + 2 * Real.pi * z / D)) = 0) :
    ENNReal.ofReal r ≤ traceNorm (spatial n D y (z - r) (z + r) hg -
      sineSpatial (z - r) (z + r)) := by
  obtain ⟨J,hJ,⟨d⟩⟩ := exists_countable_band_basis
  let : Countable J := hJ
  have hband (x : ℝ) : ‖bandRow x‖^2 = 1 := by
    have reC (w : ℂ) : RCLike.re w = w.re := rfl
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), bandRow_inner, residueSine_diag, reC, Complex.one_re]
  have h := trace_deficit hD hp hC hw hr hs hz
  rw [integral_sub (continuous_const.integrableOn_Icc)
    ((unfolded_continuous n D y).integrableOn_Icc)] at h
  have hpos : 0 ≤ ∫ x in Icc (z - r) (z + r), unfolded n D y x := by
    apply integral_nonneg
    intro x
    rw [← row_norm n hp y h1]
    exact sq_nonneg _
  let A := spatial n D y (z - r) (z + r) hg
  let B := sineSpatial (z - r) (z + r)
  have ht := traceNorm_add_le (B - A) A
  rw [sub_add_cancel, traceNorm_sub_comm B] at ht
  have hb : traceNorm B = ENNReal.ofReal (∫ _x : ℝ in Icc (z - r) (z + r), (1 : ℝ)) := by
    unfold B sineSpatial
    rw [GramWindow.traceNorm_operator d]
    simp_rw [hband]
  have ha : traceNorm A = ENNReal.ofReal
      (∫ x in Icc (z - r) (z + r), unfolded n D y x) := by
    unfold A spatial
    rw [GramWindow.traceNorm_operator
      (stdOrthonormalBasis ℂ (EuclideanSpace ℂ (Fin n))).toHilbertBasis]
    simp_rw [row_norm n hp y h1]
  rw [hb, ha] at ht
  exact (ENNReal.ofReal_le_ofReal h).trans (by
    rw [ENNReal.ofReal_sub _ hpos]
    exact tsub_le_iff_right.mpr ht)

/-- A sufficient condition on the actual finite Gram rows, with no determinant
limit or extra mass limit assumed. The uniform Gram estimate is an input. -/
theorem spatial_limit_of_rows {N : ℕ → ℕ} {D y : ℕ → ℝ} {a b : ℝ}
    {g : ℕ → ℝ → ℂ} (hg : ∀ j, Continuous (g j)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hK : ∀ᶠ j in atTop, ∀ x ∈ Icc a b, ∀ z ∈ Icc a b,
      ‖inner ℂ (row (N j) (D j) (y j) (g j) x) (row (N j) (D j) (y j) (g j) z) -
        ResidueMellin.residueSine x z‖ ≤ e j) :
    Tendsto (fun j => traceNorm (spatial (N j) (D j) (y j) a b (hg j) -
      sineSpatial a b)) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc a b)
  let : IsFiniteMeasure μ := ⟨by
    simp [μ]⟩
  obtain ⟨J,hJ,⟨d⟩⟩ := exists_countable_band_basis
  let : Countable J := hJ
  unfold spatial sineSpatial
  simp_rw [← bandRow_inner] at hK
  apply GramWindow.traceNorm_tendsto_of_kernel_error
    (fun j => (stdOrthonormalBasis ℂ (EuclideanSpace ℂ (Fin (N j)))).toHilbertBasis) d _ _ he
  · exact hK.mono fun j hj => (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (ae_restrict_mem measurableSet_Icc).mono fun z hz => hj x hx z hz
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using he.mul_const (μ.real univ))
    filter_upwards [hK] with j hj
    have hu : Continuous (fun x => ‖bandRow x‖ ^ 2) := continuous_bandRow.norm.pow 2
    have hv : Continuous (fun x => ‖row (N j) (D j) (y j) (g j) x‖ ^ 2) :=
      (row_continuous _ _ _ (hg j)).norm.pow 2
    rw [← integral_sub hv.integrableOn_Icc hu.integrableOn_Icc]
    apply norm_integral_le_of_norm_le_const (μ := μ)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h := (Complex.abs_re_le_norm _).trans (hj x hx x hx)
    have hu' : (inner ℂ (bandRow x) (bandRow x)).re = ‖bandRow x‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (bandRow x)).symm
    have hv' : (inner ℂ (row (N j) (D j) (y j) (g j) x)
        (row (N j) (D j) (y j) (g j) x)).re =
        ‖row (N j) (D j) (y j) (g j) x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.sub_re, hu', hv'] at h
    simpa only [Real.norm_eq_abs] using h

/-- Annealed Laplace transform of the actual count in the one-sided window
of length b in ordinary unfolded coordinates, at Laplace parameter one. -/
def countLaplace (T b : ℝ) : ℝ :=
  ∫ y, Real.exp (-(translatedCount T 0 b y : ℝ)) ∂heightMeasure T

private theorem countLaplace_integrable {T b : ℝ} (hT : 1 < T) (hb : 0 ≤ b) :
    Integrable (fun y => Real.exp (-(translatedCount T 0 b y : ℝ))) (heightMeasure T) := by
  have hp := zero_lt_one.trans hT
  let _ := heightMeasure_probability hp
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hi : Integrable (fun y => (translatedCount T 0 b y : ℝ)^2) (heightMeasure T) := by
    have h := fullCount_integrable 0 hp.le (show T ≤ 2*T by linarith) (div_nonneg hb hL.le)
    rw [heightMeasure]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    simp only [translatedCount, zero_div, add_zero]
    exact h.1.mono_set Ioo_subset_Ioc_self
  have he : AEStronglyMeasurable (fun y => Real.exp (-(translatedCount T 0 b y : ℝ)))
      (heightMeasure T) := by
    have hc : Continuous (fun t => Real.exp (-Real.sqrt t)) := by fun_prop
    have hm := hc.comp_aestronglyMeasurable hi.aestronglyMeasurable
    simpa only [Function.comp_def, Real.sqrt_sq (Nat.cast_nonneg _)] using hm
  refine (integrable_const (μ := heightMeasure T) (1 : ℝ)).mono' he ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- In particular b(T) = 1/log T gives the unit window at prime bandwidth
(log T)^2. Its true zeta count has Laplace transform tending to one. -/
theorem fine_laplace {b : ℝ → ℝ} (hb : ∀ᶠ T in atTop, 0 ≤ b T)
    (hb0 : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun T => countLaplace T (b T)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  have hlim := translatedCount_first_intensity hδ.le
  filter_upwards [eventually_gt_atTop (1 : ℝ), hb, hb0.eventually_lt_const hδ,
    hlim.eventually_const_lt (show 0 < ε / 2 - 0 by linarith),
    hlim.eventually_lt_const (show ε / 2 - 0 < ε by linarith)] with T hT hl hu hpos hsmall
  have hp := zero_lt_one.trans hT
  let _ := heightMeasure_probability hp
  let X (y : ℝ) := (translatedCount T 0 (ε / 2) y : ℝ)
  let V (y : ℝ) := Real.exp (-(translatedCount T 0 (b T) y : ℝ))
  have hX : Integrable X (heightMeasure T) := by
    by_contra hn
    change 0 < ∫ y, X y ∂heightMeasure T at hpos
    rw [integral_undef hn] at hpos
    exact lt_irrefl _ hpos
  have hV : Integrable V (heightMeasure T) := countLaplace_integrable hT hl
  have h1 := integrable_const (μ := heightMeasure T) (1 : ℝ)
  have hle : countLaplace T (b T) ≤ 1 := by
    have h := integral_mono hV h1 fun y =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  have hbound : (∫ y, 1 - V y ∂heightMeasure T) ≤ ∫ y, X y ∂heightMeasure T := by
    apply integral_mono (h1.sub hV) hX
    intro y
    have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
    have hmono : translatedCount T 0 (b T) y ≤ translatedCount T 0 (ε / 2) y := by
      unfold translatedCount
      exact Ncount_mono le_rfl (add_le_add_right (div_le_div_of_nonneg_right hu.le hL.le) y)
    change 1 - Real.exp (-(translatedCount T 0 (b T) y : ℝ)) ≤ _
    have hcast : (translatedCount T 0 (b T) y : ℝ) ≤ X y := Nat.cast_le.mpr hmono
    linarith only [hcast, Real.one_sub_le_exp_neg (translatedCount T 0 (b T) y : ℝ)]
  rw [integral_sub h1 hV, integral_const, probReal_univ, one_smul] at hbound
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  change -(countLaplace T (b T) - 1) < ε
  rw [neg_sub]
  exact hbound.trans_lt hsmall

theorem log_squared_laplace :
    Tendsto (fun T => countLaplace T (Real.log T)⁻¹) atTop (𝓝 1) :=
  fine_laplace ((eventually_gt_atTop (1 : ℝ)).mono fun _ h =>
    (inv_pos.mpr (Real.log_pos h)).le) Real.tendsto_log_atTop.inv_tendsto_atTop

/-- On the ordinary zeta scale the very same Laplace statistic stays
strictly below one, by the project's positive probability of a hit. -/
theorem ordinary_laplace_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, countLaplace T 1 ≤ 1 - c := by
  obtain ⟨b,hb,h⟩ := RiemannResearch.Analysis.MellinMovingHeight.zeroHit_positive
  refine ⟨b / 2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hT ht
  let _ := heightMeasure_probability (zero_lt_one.trans ht)
  let F (y : ℝ) := min 1 (translatedCount T 0 1 y : ℝ)
  let V (y : ℝ) := Real.exp (-(translatedCount T 0 1 y : ℝ))
  have hF : Integrable F (heightMeasure T) := by
    by_contra hn
    change b ≤ ∫ y, F y ∂heightMeasure T at hT
    rw [integral_undef hn] at hT
    exact hb.not_ge hT
  have hV : Integrable V (heightMeasure T) := countLaplace_integrable ht zero_le_one
  have h1 := integrable_const (μ := heightMeasure T) (1 : ℝ)
  have hle : (∫ y, F y / 2 ∂heightMeasure T) ≤ ∫ y, 1 - V y ∂heightMeasure T := by
    apply integral_mono (hF.div_const _) (h1.sub hV)
    intro y
    change min 1 (translatedCount T 0 1 y : ℝ) / 2 ≤
      1 - Real.exp (-(translatedCount T 0 1 y : ℝ))
    by_cases h0 : translatedCount T 0 1 y = 0
    · simp [h0]
    have hx : 1 ≤ (translatedCount T 0 1 y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have he : 2 ≤ Real.exp (translatedCount T 0 1 y : ℝ) := by
      linarith [Real.add_one_le_exp (translatedCount T 0 1 y : ℝ)]
    rw [min_eq_left hx, Real.exp_neg]
    have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
    rw [one_div (Real.exp _)] at hu
    linarith only [hu]
  rw [integral_div, integral_sub h1 hV, integral_const, probReal_univ, one_smul] at hle
  change b ≤ ∫ y, F y ∂heightMeasure T at hT
  change (∫ y, V y ∂heightMeasure T) ≤ _
  linarith only [hT, hle]

end RiemannResearch.RH.Pareto.PrimeCell
