import RiemannResearch.Analysis.DyadicCentralShapeEnergy

/-! # Actual wave energy on growing microscopic frequency boxes
An arbitrary radius Y(T) is allowed when Y tends to infinity and its cube is
little-o of T squared. This includes the square-root radius of the Atlas.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

def boxEnergy (Y : ℝ) (f : ℝ → ℂ) : ℝ := ∫ y in -Y..Y, ‖f y‖^2

private theorem boxEnergy_nonneg {Y : ℝ} (hY : 0 ≤ Y) (f : ℝ → ℂ) : 0 ≤ boxEnergy Y f :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

private theorem norm_toLp_square {μ : Measure ℝ} (u : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖^2 ∂μ) = ‖u‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact h.symm

/-- Finite-window reverse triangle inequality for the square roots of energies. -/
theorem boxEnergy_sqrt_sub_le {Y : ℝ} (hY : 0 ≤ Y) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    |Real.sqrt (boxEnergy Y f)-Real.sqrt (boxEnergy Y g)| ≤ Real.sqrt (boxEnergy Y (f-g)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Y) Y)
  have hm {F : ℝ → ℂ} (h : Continuous F) : MemLp F 2 μ :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      (((h.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have h1 := hm hf
  have h2 := hm hg
  have he {F : ℝ → ℂ} (h : MemLp F 2 μ) : Real.sqrt (boxEnergy Y F) = ‖h.toLp F‖ := by
    unfold boxEnergy
    rw [intervalIntegral.integral_of_le (by linarith : -Y ≤ Y)]
    change Real.sqrt (∫ x, ‖F x‖^2 ∂μ) = _
    have h3 : (∫ x, ‖F x‖^2 ∂μ) = ∫ x, ‖(h.toLp F) x‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    rw [h3,norm_toLp_square,Real.sqrt_sq (norm_nonneg _)]
  rw [he h1,he h2,he (h1.sub h2),h1.toLp_sub h2]
  exact abs_norm_sub_norm_le _ _

theorem centralWave_continuous {T : ℝ} (hT : 1 ≤ T) : Continuous (centralWave T) := by
  unfold centralWave
  simp_rw [contourAmplitude_eq_ordinate_sum hT]
  unfold ZeroOrdinate.phase
  fun_prop

theorem central_error_energy_tendsto {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => boxEnergy (Y i) (centralWave (T i)-dyadicPhaseShape)) l (𝓝 0) := by
  obtain ⟨K,hK,hm⟩ := central_wave_uniform_error
  have hl : Tendsto (fun i => Real.log (T i)) l atTop := Real.tendsto_log_atTop.comp ht
  have hL2 : Tendsto (fun i => (Real.log (T i))^2) l atTop := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_atTop (by norm_num : 0<((2:ℕ):ℝ))).comp hl
  have hs := (centralSlopeShape_energy hy).div_atTop hL2
  have hu : Tendsto (fun i => 2*boxEnergy (Y i) centralSlopeShape/(Real.log (T i))^2+
      16*K^2*((Y i)^3/(T i)^2)) l (𝓝 0) := by
    simpa only [boxEnergy,mul_div_assoc,mul_zero,add_zero] using (hs.const_mul 2).add (hr.const_mul (16*K^2))
  apply squeeze_zero' _ _ hu
  · filter_upwards [hy.eventually_ge_atTop 0] with i hi
    exact boxEnergy_nonneg hi _
  filter_upwards [ht.eventually hm,ht.eventually_ge_atTop 2,hy.eventually_ge_atTop 2] with i hh hT hY
  let t := T i
  let r := Y i
  let L := Real.log t
  let d := centralWave t-dyadicPhaseShape
  have ht0 : 0<t := by dsimp [t]; linarith
  have hL : 0<L := Real.log_pos (by dsimp [t]; linarith)
  have hr0 : -r ≤ r := by dsimp [r]; linarith
  have hd : Continuous d := (centralWave_continuous (by dsimp [t]; linarith)).sub dyadicPhaseShape_continuous
  have hpt (y : ℝ) (hyr : y ∈ Icc (-r) r) :
      ‖d y‖^2 ≤ (2/L^2)*‖centralSlopeShape y‖^2 + 2*(2*K*r/t)^2 := by
    let a := ‖centralSlopeShape y‖/L
    let b := 2*K*r/t
    have ha : 0≤a := div_nonneg (norm_nonneg _) hL.le
    have hb : 0≤b := by dsimp [b,r]; positivity
    have habs : |y| ≤ r := abs_le.mpr hyr
    have hcomp := hh y
    have h1 : ‖d y‖ ≤ a+b := by
      have he : d y = centralSlopeShape y/(L:ℂ) +
          (centralWave t y-(dyadicPhaseShape y+centralSlopeShape y/(L:ℂ))) := by
        dsimp [d]; ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
      apply add_le_add le_rfl (hcomp.trans ?_)
      apply div_le_div_of_nonneg_right _ ht0.le
      have hr2 : 2 ≤ r := hY
      nlinarith only [mul_nonneg hK (sub_nonneg.mpr habs),mul_nonneg hK (sub_nonneg.mpr hr2)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a-b)]
    apply (h2.trans h3).trans_eq
    dsimp [a,b]
    ring
  have he : boxEnergy r d ≤ (2/L^2)*boxEnergy r centralSlopeShape + 2*r*(2*(2*K*r/t)^2) := by
    unfold boxEnergy
    have hc : Continuous (fun y => (2/L^2)*‖centralSlopeShape y‖^2 + 2*(2*K*r/t)^2) :=
      ((continuous_const.mul (centralSlopeShape_continuous.norm.pow 2)).add continuous_const)
    apply (intervalIntegral.integral_mono_on hr0 ((hd.norm.pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) hpt).trans_eq
    have hx1 : IntervalIntegrable (fun y => (2/L^2)*‖centralSlopeShape y‖^2) volume (-r) r :=
      ((centralSlopeShape_continuous.norm.pow 2).intervalIntegrable _ _).const_mul _
    have hx2 : IntervalIntegrable (fun _ : ℝ => 2*(2*K*r/t)^2) volume (-r) r := intervalIntegrable_const
    rw [intervalIntegral.integral_add hx1 hx2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  apply he.trans_eq
  dsimp [L,t,r]
  ring

theorem central_wave_energy_limit {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => boxEnergy (Y i) (centralWave (T i))) l (𝓝 (2*Real.pi)) := by
  have he := (central_error_energy_tendsto ht hy hr).sqrt
  have hs : Tendsto (fun i => Real.sqrt (boxEnergy (Y i) (centralWave (T i))) -
      Real.sqrt (boxEnergy (Y i) dyadicPhaseShape)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa only [Real.sqrt_zero] using he)
    filter_upwards [hy.eventually_ge_atTop 0,ht.eventually_ge_atTop 1] with i hyi hti
    simpa only [Real.norm_eq_abs] using boxEnergy_sqrt_sub_le hyi (centralWave_continuous hti) dyadicPhaseShape_continuous
  have hp : Tendsto (fun i => Real.sqrt (boxEnergy (Y i) dyadicPhaseShape)) l (𝓝 (Real.sqrt (2*Real.pi))) :=
    (dyadicPhaseShape_energy hy).sqrt
  have h := (hs.add hp).pow 2
  simp only [zero_add,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)] at h
  apply h.congr'
  filter_upwards [hy.eventually_ge_atTop 0] with i hi
  simp only [sub_add_cancel,Real.sq_sqrt (boxEnergy_nonneg hi _)]

end RiemannResearch.Analysis.DyadicSignedPairRemainder
