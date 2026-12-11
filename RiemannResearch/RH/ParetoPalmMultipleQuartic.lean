import RiemannResearch.RH.ParetoComplexClassRowBound
import RiemannResearch.RH.ParetoPalmQuarticWindow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds
import RiemannResearch.RH.ParetoTrialMellinJets

/-! # A multiple critical zero forces a fixed-window deficit

Complexifying the unfolded height gives a disk of uniform radius. On that
disk every legal pairing inherits all vanishing Mellin jets. Schwarz's
lemma gives the order 2m bound, uniformly in the anchor. The disk radius
may be enlarged once the log period reaches four.
-/

noncomputable section
open Filter Set Metric
open scoped Topology Asymptotics
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

private def diskPoint (N : ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  criticalPoint c + ((2 * Real.pi / Real.log ((N : ℝ) + 1) : ℝ) : ℂ) * (z * Complex.I)

private theorem diskPoint_real (N : ℕ) (c x : ℝ) :
    diskPoint N c x = criticalPoint (c + 2 * Real.pi * x / Real.log ((N : ℝ) + 1)) := by
  simp only [diskPoint, MellinFrequency.criticalPoint, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv]
  ring

private theorem diskPoint_strip {N : ℕ} (c : ℝ) {z : ℂ} {R : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hR : 2*Real.pi*R ≤ 1)
    (hRL : 2*Real.pi*R ≤ Real.log ((N : ℝ) + 1)/4) (hz : z ∈ ball 0 R) :
    1/4 < (diskPoint N c z).re ∧
      (1/2 - (diskPoint N c z).re)*Real.log ((N : ℝ) + 1) ≤ 1 := by
  let L := Real.log ((N : ℝ) + 1)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hzim : z.im < R := (le_abs_self _).trans_lt
    ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have hi := mul_lt_mul_of_pos_left hzim (show 0 < 2*Real.pi by positivity)
  have hr : (diskPoint N c z).re = 1/2 - (2*Real.pi*z.im)/L := by
    simp only [diskPoint, Complex.add_re, MellinFrequency.criticalPoint_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_sub, div_eq_mul_inv, L]
    ring
  rw [hr]
  have hidiv : (2*Real.pi*z.im)/L < 1/4 :=
    (div_lt_iff₀ hL0).mpr (by dsimp [L]; linarith only [hi, hRL])
  constructor
  · linarith
  · change (1/2 - (1/2 - 2*Real.pi*z.im/L))*L ≤ 1
    calc
      _ = 2*Real.pi*z.im := by field_simp [hL0.ne'] <;> ring
      _ ≤ 1 := by linarith

private def diskPair (N : ℕ) (c : ℝ) (v : ClassFiber N) (z : ℂ) : ℂ :=
  ((Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)⁻¹) *
    inner ℂ (complexClassRow N (diskPoint N c z)) v

private theorem diskPair_real (N : ℕ) (c : ℝ) (v : ClassFiber N) (x : ℝ) :
    diskPair N c v x = inner ℂ (chartClassVector N c x) v := by
  simp only [diskPair, diskPoint_real, chartClassVector, inner_smul_left, map_inv₀,
    Complex.conj_ofReal]
  rfl

private theorem diskPair_differentiable {N : ℕ} (c : ℝ) (v : ClassFiber N) {R : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hR : 2*Real.pi*R ≤ 1)
    (hRL : 2*Real.pi*R ≤ Real.log ((N : ℝ) + 1)/4) :
    DifferentiableOn ℂ (diskPair N c v) (ball 0 R) := by
  have he (s : ℂ) : inner ℂ (complexClassRow N s) v = ∑ r, v r * complexFeature N r s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro r _
    change v r * star (star (complexFeature N r s)) = _
    rw [star_star]
  intro z hz
  have hs := (diskPoint_strip c hL hR hRL hz).1
  have hchart : DifferentiableAt ℂ (diskPoint N c) z := by unfold diskPoint; fun_prop
  have hf (r : Fin N) : DifferentiableAt ℂ
      (fun w => v r * complexFeature N r (diskPoint N c w)) z :=
    ((complexFeature_differentiableAt N r hs).comp z hchart).const_mul _
  have hsum : DifferentiableAt ℂ (fun w => ∑ r, v r * complexFeature N r (diskPoint N c w)) z := by
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => hf i)
  have hpair : diskPair N c v = fun w =>
      ((Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)⁻¹) *
        ∑ r, v r * complexFeature N r (diskPoint N c w) := by
    funext w
    rw [diskPair, he]
  rw [hpair]
  exact (hsum.const_mul _).differentiableWithinAt

/-- A physical generator on the complex chart agrees as a germ with its
normalized Mellin transform. Agreement on the real diameter suffices. -/
private theorem diskPair_trial {N : ℕ} {c : ℝ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N+1))
    (ha : AnalyticAt ℂ (diskPair N c (legalClassVector N f)) 0)
    (hm : AnalyticAt ℂ (paretoMellin f) (criticalPoint c)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), diskPair N c (legalClassVector N f) z =
      ((Real.sqrt (Real.log ((N : ℝ)+1)) : ℂ)⁻¹) * paretoMellin f (diskPoint N c z) := by
  have hp : AnalyticAt ℂ (diskPoint N c) 0 := by
    unfold diskPoint
    fun_prop
  have hh : AnalyticAt ℂ (paretoMellin f) (diskPoint N c 0) := by
    simpa [diskPoint] using hm
  have hb : AnalyticAt ℂ (fun z => ((Real.sqrt (Real.log ((N : ℝ)+1)) : ℂ)⁻¹) *
      paretoMellin f (diskPoint N c z)) 0 := analyticAt_const.mul (hh.comp hp)
  apply (ha.frequently_eq_iff_eventually_eq hb).mp
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  intro h
  obtain ⟨x,hx⟩ := (ht.eventually h).exists
  apply hx
  simp only [diskPair_real, chartClassVector, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    classEvaluationVector_inner_legal hf, diskPoint_real]

private theorem diskPair_factor {N m : ℕ} {c : ℝ} {v : ClassFiber N}
    (ha : ∀ w, AnalyticAt ℂ (diskPair N c w) 0) (hv : v ∈ complexLegalClassSpace N)
    (hm : m ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), diskPair N c v z = z^m * g z := by
  unfold complexLegalClassSpace at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f,rfl⟩ := hv
    have hn := MellinFrequency.criticalPoint_ne_one c
    obtain ⟨_, hg, he⟩ := trial_mellin_zeta_germ f.property (s := criticalPoint c) (by simp) hn
    have hf : AnalyticAt ℂ (paretoMellin f.val) (criticalPoint c) :=
      ((Zeta23.riemannZeta_analyticOnNhd_compl_one _ hn).mul hg).congr he.symm
    have hord := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
      (trial_mellin_zero_jets f.property (by simp) hn hm)
    obtain ⟨g,hg,hge⟩ := (natCast_le_analyticOrderAt hf).mp hord
    let a : ℂ := ((2 * Real.pi / Real.log ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    let b : ℂ := ((Real.sqrt (Real.log ((N : ℝ)+1)) : ℂ)⁻¹)
    have hp : Tendsto (diskPoint N c) (𝓝 0) (𝓝 (criticalPoint c)) := by
      have ht : Continuous (diskPoint N c) := by unfold diskPoint; fun_prop
      simpa [diskPoint] using ht.tendsto 0
    refine ⟨fun z => b * a^m * g (diskPoint N c z), ?_, ?_⟩
    · have hc : ContinuousAt (fun z => g (diskPoint N c z)) 0 := by
        simpa [ContinuousAt, diskPoint, Function.comp_def] using hg.continuousAt.tendsto.comp hp
      exact continuousAt_const.mul hc
    filter_upwards [diskPair_trial f.property (ha _) hf, hp.eventually hge] with z hz heq
    have hd : diskPoint N c z - criticalPoint c = z*a := by unfold diskPoint a; ring
    rw [hz, heq, hd, smul_eq_mul, mul_pow]
    unfold b
    ring
  | zero =>
    exact ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun z => by simp [diskPair]⟩
  | add u v _ _ hu hv =>
    obtain ⟨g,hg,he⟩ := hu
    obtain ⟨k,hk,hf⟩ := hv
    refine ⟨fun z => g z + k z, hg.add hk, ?_⟩
    filter_upwards [he, hf] with z h1 h2
    rw [mul_add, ← h1, ← h2]
    simp only [diskPair, inner_add_right, mul_add]
  | smul a u _ hu =>
    obtain ⟨g,hg,he⟩ := hu
    refine ⟨fun z => a*g z, continuousAt_const.mul hg, ?_⟩
    filter_upwards [he] with z h
    rw [mul_left_comm, ← h]
    simp only [diskPair, inner_smul_right]
    ring

/-- Order m+1 at the anchor forces order 2(m+1) in the actual legal
diagonal, for any disk fitting the controlled strip. -/
theorem legal_diagonal_of_mellin_jets {N m : ℕ} {c R x : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hR : 2*Real.pi*R ≤ 1)
    (hRL : 2*Real.pi*R ≤ Real.log ((N : ℝ) + 1)/4)
    (hm : ((m+1 : ℕ) : ENat) ≤ analyticOrderAt riemannZeta (criticalPoint c))
    (hx : |x| < R) :
    legalQuotientDiagonal N c x ≤ 784 * (|x| / R)^(2*(m+1)) := by
  let W := complexLegalClassSpace N
  let y := W.starProjection (chartClassVector N c x)
  have hy : y ∈ W := W.starProjection_apply_mem _
  have hpos := (abs_nonneg x).trans_lt hx
  have ha (w : ClassFiber N) : AnalyticAt ℂ (diskPair N c w) 0 :=
    (diskPair_differentiable c w hL hR hRL).analyticAt (ball_mem_nhds _ hpos)
  obtain ⟨g,hg,he⟩ := diskPair_factor ha hy hm
  have hzero : diskPair N c y 0 = 0 := by simpa using he.self_of_nhds
  have maps : MapsTo (diskPair N c y) (ball 0 R)
      (closedBall (diskPair N c y 0) (28 * ‖y‖)) := by
    intro z hz
    have hs := diskPoint_strip c hL hR hRL hz
    have hn := complexClassRow_le_28 hL hs.1 hs.2
    rw [hzero, mem_closedBall_zero_iff]
    rw [diskPair, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt (Real.log ((N : ℝ) + 1)))⁻¹ *
          (‖complexClassRow N (diskPoint N c z)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (by positivity)
      _ = (‖complexClassRow N (diskPoint N c z)‖ /
          Real.sqrt (Real.log ((N : ℝ) + 1))) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have ho : (fun z => diskPair N c y z - diskPair N c y 0) =o[𝓝 (0 : ℂ)]
      (fun z => ‖z - 0‖^m) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have ht : Tendsto (fun z : ℂ => ‖z * g z‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id.mul hg).norm.tendsto
    filter_upwards [he, ht.eventually (gt_mem_nhds hε)] with z hz hsmall
    rw [hzero, sub_zero, hz, pow_succ, mul_assoc, norm_mul, norm_pow, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm ε]
    exact mul_le_mul_of_nonneg_left hsmall.le (by positivity)
  have hxb : (x : ℂ) ∈ ball 0 R := mem_ball_zero_iff.mpr
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx)
  have H := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (diskPair_differentiable c y hL hR hRL) maps ho hxb
  simp only [hzero, dist_zero_right, diskPair_real, Complex.norm_real, Real.norm_eq_abs] at H
  have hpr : W.starProjection y = y := Submodule.starProjection_eq_self_iff.mpr hy
  have hid : inner ℂ (chartClassVector N c x) y = inner ℂ y y := by
    have he := W.inner_starProjection_left_eq_right (chartClassVector N c x) y
    rw [hpr] at he
    exact he.symm
  rw [hid, inner_self_eq_norm_sq_to_K] at H
  have HH : ‖y‖^2 ≤ (28 * ‖y‖) * (|x| / R)^(m+1) := by simpa using H
  have hyy : ‖y‖ ≤ 28 * (|x| / R)^(m+1) := by
    by_cases h : ‖y‖ = 0
    · rw [h]; positivity
    have hposy := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h)
    apply le_of_mul_le_mul_left _ hposy
    rw [← sq]
    exact HH.trans_eq (by ring)
  have hdiag : legalQuotientDiagonal N c x = ‖y‖^2 := by
    rw [← legalClassKernel_diag_eq_legalQuotientDiagonal]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [hdiag, Nat.mul_comm 2, pow_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hyy 2).trans_eq (by ring)

/-- A bound on the actual legal projection diagonal, uniform over all
periods with logarithm at least one and all critical zeros of order ≥2. -/
theorem multiple_legal_diagonal_quartic :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {c : ℝ}, 1 ≤ Real.log ((N : ℝ) + 1) →
      2 ≤ analyticOrderAt riemannZeta (criticalPoint c) → ∀ x : ℝ, |x| < 1/32 →
      legalQuotientDiagonal N c x ≤ C*x^4 := by
  refine ⟨784 * 32^4, by norm_num, ?_⟩
  intro N c hL hm x hx
  have h := legal_diagonal_of_mellin_jets (m := 1) (c := c) hL
    (by linarith [Real.pi_lt_four] : 2*Real.pi*(1/32) ≤ 1)
    (by linarith [Real.pi_lt_four]) (by simpa using hm) hx
  apply h.trans_eq
  rw [div_pow, pow_mul, sq_abs]
  ring

end RiemannResearch.RH.Pareto.ResidueMellin

namespace RiemannResearch.RH.Pareto.SparseComposite
open MeasureTheory QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)

/-- On the actual running-LCM tower a critical zero of order at least two
forces a positive eventual deficit on one particular fixed bounded interval. -/
theorem lcmPalmDeficit_floor_of_multiple {c : ℝ}
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ 1/64 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc a (2*a)) := by
  obtain ⟨C,hC,hq⟩ := multiple_legal_diagonal_quartic
  apply lcmPalmDeficit_floor_of_quartic hC.le (by norm_num : 0 < (1/64 : ℝ))
  have hl : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
        (compositeIndex j : ℝ) + 1 by linarith)
        (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  filter_upwards [hl.eventually (eventually_ge_atTop (1:ℝ))] with j hj
  intro x hx
  exact hq hj hm x (hx.trans_lt (by norm_num))

/-- A single prescribed window detects a multiple zero at any critical anchor. -/
theorem lcmPalmDeficit_smallWindow_floor {c : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0)
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  obtain ⟨a, ha, hb, ε, hε, hf⟩ := lcmPalmDeficit_floor_of_multiple hm
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hf] with j hj
  apply hj.trans
  have hi : Icc a (2 * a) ⊆ Icc (0 : ℝ) (1 / 64) := Icc_subset_Icc ha.le hb
  exact setIntegral_mono_set
    (((continuous_unfoldedPalm_diag _ _).sub
      (continuous_legalQuotientDiagonal _ _)).continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun x => sub_nonneg.mpr (legal_le_palm_diagonal hz (compositeIndex j) x))
    (Eventually.of_forall fun x => @hi x)

/-- Vanishing on [0,1/64] already forces simplicity at this anchor. -/
theorem critical_simple_of_smallWindow {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (h : Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0)) :
    analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  apply le_antisymm
  · apply ENat.lt_two_iff.mp
    apply lt_of_not_ge
    intro hm
    obtain ⟨ε, hε, hf⟩ := lcmPalmDeficit_smallWindow_floor hz hm
    exact (not_le_of_gt hε) (ge_of_tendsto h hf)
  · apply Order.one_le_iff_ne_zero.mpr
    intro hzero
    have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one (criticalPoint c)
      (MellinFrequency.criticalPoint_ne_one c)
    exact (analyticOrderAt_eq_zero.mp hzero).elim (fun hn => hn ha) (fun hn => hn hz)

/-- Vanishing of all the actual bounded-window deficits at this critical
zero forces it to be simple. The converse is a separate lower estimate. -/
theorem critical_simple_of_lcmPalmDeficit_tendsto {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (h : ∀ (W : Set ℝ) (R : ℝ), MeasurableSet W → W ⊆ Icc (-R) R →
      Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 0)) :
    analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  exact critical_simple_of_smallWindow hz
    (h _ (1 / 64) measurableSet_Icc (Icc_subset_Icc (by norm_num) le_rfl))

end RiemannResearch.RH.Pareto.SparseComposite
