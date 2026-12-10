import RiemannResearch.Analysis.DyadicCentralEnergy

/-! # Unit signed mass at the central dyadic frequency
The peak of the raw dyadic spectrum carries one unit of mass. The Cauchy
comparison has vanishing absolute mass there. The proof allows every
diverging microscopic radius Y such that Y³/T² tends to zero.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open DyadicZeroWasserstein

def centralRadius (T Y : ℝ) : ℝ := Y/(T*Real.log T)

theorem central_raw_norm (T u : ℝ) :
    ‖rawPower T u‖ = ‖contourAmplitude T (u*Real.log T)‖^2/mass T := by
  rw [rawPower_eq_norm_sq]
  change ‖((‖contourAmplitude T (u*Real.log T)‖^2:ℝ):ℂ)/((mass T:ℝ):ℂ)‖ = _
  rw [← Complex.ofReal_div]
  exact Complex.norm_of_nonneg (div_nonneg (sq_nonneg _) (show 0 ≤ mass T from Nat.cast_nonneg _))

theorem central_raw_ofReal (T u : ℝ) : (‖rawPower T u‖:ℂ) = rawPower T u := by
  rw [central_raw_norm,rawPower_eq_norm_sq,Complex.ofReal_div]
  rfl

theorem actual_raw_continuous {T : ℝ} (hT : 1 ≤ T) : Continuous (rawPower T) := by
  unfold rawPower
  simp_rw [contourAmplitude_eq_ordinate_sum hT]
  unfold ZeroOrdinate.phase
  fun_prop

theorem central_raw_energy_eq {T : ℝ} (hT : 1 < T) (Y : ℝ) :
    (∫ u in -(centralRadius T Y)..centralRadius T Y, ‖rawPower T u‖) =
      (T*Real.log T/(mass T*(2*Real.pi)^2))*boxEnergy Y (centralWave T) := by
  let L := Real.log T
  let M := T*L
  let b := M/(2*Real.pi)
  have ht0 := zero_lt_one.trans hT
  have hL : 0 < L := Real.log_pos hT
  have hM : 0 < M := mul_pos ht0 hL
  have hb : 0 < b := div_pos hM (by positivity)
  have he (u : ℝ) : ‖rawPower T u‖ = (b^2/mass T)*‖centralWave T (u*M)‖^2 := by
    rw [central_raw_norm]
    have hf : centralWave T (u*M) = contourAmplitude T (u*Real.log T)/(b:ℂ) := by
      unfold centralWave
      rw [show u*M/T=u*Real.log T by dsimp [M,L]; field_simp <;> ring]
    rw [hf,norm_div,Complex.norm_real,Real.norm_of_nonneg hb.le,div_pow]
    dsimp [b]
    field_simp [hM.ne',ht0.ne',hL.ne',Real.pi_ne_zero]
    <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right
    (fun y => ‖centralWave T y‖^2) hM.ne']
  change b^2/mass T*(M⁻¹ • (∫ y in (-(Y/M))*M..(Y/M)*M, ‖centralWave T y‖^2)) = _
  rw [neg_mul,div_mul_cancel₀ _ hM.ne']
  simp only [smul_eq_mul,boxEnergy]
  change b^2/mass T * (M⁻¹ * _) = (M/(mass T*(2*Real.pi)^2))*_
  dsimp [b]
  ring_nf
  field_simp [hM.ne',Real.pi_ne_zero]
  <;> ring

theorem central_raw_mass_tendsto {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => ∫ u in -(centralRadius (T i) (Y i))..centralRadius (T i) (Y i), ‖rawPower (T i) u‖)
      l (𝓝 1) := by
  have hx := (dyadic_mass_limit.comp ht).inv₀ (by positivity : (1/(2*Real.pi):ℝ) ≠ 0)
  have h := (hx.div_const ((2*Real.pi)^2)).mul (central_wave_energy_limit ht hy hr)
  have hc : (1/(2*Real.pi):ℝ)⁻¹/(2*Real.pi)^2*(2*Real.pi)=1 := by field_simp [Real.pi_ne_zero] <;> ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 1] with i hi
  rw [central_raw_energy_eq hi]
  simp only [Function.comp_apply,inv_div,div_div]

theorem central_physical_radius_tendsto {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => Y i/T i) l (𝓝 0) := by
  have h := (hr.div_atTop hy).sqrt
  simp only [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 0,hy.eventually_gt_atTop 0] with i hti hyi
  rw [show (Y i)^3/(T i)^2/Y i = (Y i/T i)^2 by field_simp [hyi.ne',hti.ne'] <;> ring]
  exact Real.sqrt_sq (div_nonneg hyi.le hti.le)

theorem centralRadius_tendsto {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => centralRadius (T i) (Y i)) l (𝓝 0) := by
  simpa only [centralRadius,div_div,Function.comp_def] using
    (central_physical_radius_tendsto ht hy hr).div_atTop (Real.tendsto_log_atTop.comp ht)

theorem central_comparison_absolute_mass {ι : Type*} {l : Filter ι} {T Y : ι → ℝ}
    (ht : Tendsto T l atTop) (hy : Tendsto Y l atTop)
    (hr : Tendsto (fun i => (Y i)^3/(T i)^2) l (𝓝 0)) :
    Tendsto (fun i => ∫ u in -(centralRadius (T i) (Y i))..centralRadius (T i) (Y i), ‖complexPower (T i) u‖)
      l (𝓝 0) := by
  obtain ⟨C,hC,henv⟩ := exists_complexPower_physical_envelope
  let K := 8*Real.exp 1*C
  have hphys := central_physical_radius_tendsto ht hy hr
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hphys.const_mul K)
  · filter_upwards [hy.eventually_ge_atTop 0,ht.eventually_gt_atTop 1] with i hi hi'
    have hR : 0 ≤ centralRadius (T i) (Y i) := div_nonneg hi (mul_nonneg (zero_lt_one.trans hi').le (Real.log_pos hi').le)
    exact intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => norm_nonneg _)
  filter_upwards [ht.eventually_ge_atTop 4,hy.eventually_ge_atTop 0,hphys.eventually_le_const zero_lt_one] with i hti hyi hri
  let t := T i
  let r := centralRadius t (Y i)
  have ht4 : 4 ≤ t := hti
  have ht0 : 0<t := by linarith
  have hL := Real.log_pos (show 1<t by linarith)
  have hr0 : 0 ≤ r := div_nonneg hyi (mul_nonneg ht0.le hL.le)
  have htr : -r ≤ r := by linarith
  have hlog : Real.log (2*t+3) ≤ 2*Real.log t := by
    have h := Real.log_le_log (by linarith : 0 < 2*t+3) (show 2*t+3≤t*t by nlinarith)
    simpa only [Real.log_mul ht0.ne' ht0.ne',two_mul] using h
  let B := 4*Real.exp 1*C*Real.log t
  have hup (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖complexPower t u‖ ≤ B := by
    have hu1 : |u*Real.log t| ≤ 1 := by
      rw [abs_mul,abs_of_pos hL]
      apply (mul_le_mul_of_nonneg_right (abs_le.mpr hu) hL.le).trans
      change Y i/(t*Real.log t)*Real.log t ≤ _
      rwa [← div_div,div_mul_cancel₀ _ hL.ne']
    have hE := Real.exp_le_exp.mpr hu1
    have h1 := henv (u*Real.log t) t (by linarith) u rfl
    apply h1.trans
    dsimp [B]
    calc
      _ ≤ (2*Real.exp 1*C)*(2*Real.log t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hC.le) hlog
          (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hci : IntervalIntegrable (fun u => ‖complexPower t u‖) volume (-r) r :=
    (continuous_complexPower t).norm.intervalIntegrable _ _
  have hcb : IntervalIntegrable (fun _ : ℝ => B) volume (-r) r := intervalIntegrable_const
  have hcomp := intervalIntegral.integral_mono_on htr hci hcb hup
  rw [intervalIntegral.integral_const,smul_eq_mul] at hcomp
  apply hcomp.trans_eq
  change (r- -r)*B = K*(Y i/t)
  dsimp only [r,centralRadius,B,K]
  field_simp [ht0.ne',hL.ne']
  <;> ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
