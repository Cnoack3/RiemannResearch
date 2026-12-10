import RiemannResearch.Analysis.DyadicMovingPrimePeak
import RiemannResearch.Analysis.ActualWeightedZeroAbel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The microscopic profile of the actual dyadic prime peaks

Exact weighted Abel summation converts a prime prefix estimate valid
throughout the dyadic block into a sinc profile at frequency offsets y/T.
The inequality is uniform in the prime and keeps both signed endpoints.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open ActualZeroOrdinate ActualZeroAbelPairing MontgomeryPrimeTrace IntegratedCountingPairing
open DyadicZeroWasserstein

def dyadicPhaseShape (y : ℝ) : ℂ := ∫ s in (1:ℝ)..2, ZeroOrdinate.phase y s

private theorem wave (v s : ℝ) :
    ZeroOrdinate.phase v s = Complex.exp ((v:ℂ)*(s:ℂ)*Complex.I) := by simp [ZeroOrdinate.phase]

private theorem phase_sum (v u t : ℝ) :
    ZeroOrdinate.phase (v+u) t = ZeroOrdinate.phase v t * ZeroOrdinate.phase u t := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem phase_translate (y a b : ℝ) :
    ZeroOrdinate.phase y (a+b) = ZeroOrdinate.phase y a*ZeroOrdinate.phase y b := by
  simp only [wave,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

private theorem centered_phase_integral (y : ℝ) :
    (∫ s in (-(1:ℝ)/2)..(1/2:ℝ), ZeroOrdinate.phase y s) = (Real.sinc (y/2):ℂ) := by
  by_cases hy : y = 0
  · subst y
    norm_num [wave]
  let f := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
  have H := intervalIntegral.integral_comp_mul_left (a := -(1:ℝ)/2) (b := (1:ℝ)/2) f hy
  have he (s : ℝ) : f (y*s) = ZeroOrdinate.phase y s := by simp [f,wave]
  simp_rw [he] at H
  rw [show y*(-(1:ℝ)/2) = -(y/2) by ring,show y*((1:ℝ)/2) = y/2 by ring] at H
  change (∫ s in (-(1:ℝ)/2)..(1/2:ℝ), ZeroOrdinate.phase y s) =
    y⁻¹ • (∫ t in -(y/2)..y/2, Complex.exp ((t:ℂ)*Complex.I)) at H
  rw [integral_exp_mul_I_eq_sinc] at H
  rw [H,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
  have hc : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [show ((2:ℝ):ℂ) = (2:ℂ) by norm_num]
  field_simp
  <;> ring

theorem dyadicPhaseShape_eq (y : ℝ) :
    dyadicPhaseShape y = ZeroOrdinate.phase y (3/2)*(Real.sinc (y/2):ℂ) := by
  have h := intervalIntegral.integral_comp_add_right (a := -(1:ℝ)/2) (b := (1:ℝ)/2)
    (ZeroOrdinate.phase y) (3/2)
  norm_num only [show -(1:ℝ)/2+3/2 = 1 by norm_num,show (1:ℝ)/2+3/2 = 2 by norm_num] at h
  change (∫ s in (1:ℝ)..2, ZeroOrdinate.phase y s) = _
  rw [← h]
  simp_rw [phase_translate]
  have hc := centered_phase_integral y
  rw [show -(1:ℝ)/2 = -(1/2:ℝ) by norm_num] at hc
  rw [intervalIntegral.integral_mul_const,hc,mul_comm]

theorem dyadicPhaseShape_norm_sq (y : ℝ) : ‖dyadicPhaseShape y‖^2 = (Real.sinc (y/2))^2 := by
  rw [dyadicPhaseShape_eq,norm_mul,ZeroOrdinate.phase_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

private theorem modulated_abel {T : ℝ} (hT : 1 ≤ T) (v u : ℝ) :
    contourAmplitude T (v+u) =
      abelPairing (fun t => ordinateSum t v) (ZeroOrdinate.phase u) (ordinateWaveDerivative u) T (2*T) := by
  have hw := abelPairing_weighted_eq_actual_sum_sub (fun ρ => ZeroOrdinate.phase v ρ.im)
    (le_trans zero_le_one hT) (by linarith : T ≤ 2*T) (fun t _ => hasDerivAt_ordinateWave u t)
    ((continuous_ordinateWaveDerivative u).intervalIntegrable 0 (2*T))
  rw [contourAmplitude,ordinateAbelAmplitude_primePrefix (by linarith : 1 ≤ 2*T),
    ordinateAbelAmplitude_primePrefix hT]
  simpa only [ordinateSum,phase_sum] using hw.symm

private theorem shape_from_linear {T : ℝ} (hT : 0 < T) (y : ℝ) :
    abelPairing ((↑) : ℝ → ℂ) (ZeroOrdinate.phase (y/T)) (ordinateWaveDerivative (y/T)) T (2*T) =
      (T:ℂ)*dyadicPhaseShape y := by
  let u := y/T
  have hA := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := ((↑) : ℝ → ℂ)) (v := ZeroOrdinate.phase u) (a := T) (b := 2*T)
    Complex.continuous_ofReal.continuousOn (show Continuous (ZeroOrdinate.phase u) by unfold ZeroOrdinate.phase; fun_prop).continuousOn
    (fun t _ => Complex.ofRealCLM.hasDerivAt (x := t))
    (fun t _ => hasDerivAt_ordinateWave u t)
    (intervalIntegrable_const (c := (1:ℂ))) ((continuous_ordinateWaveDerivative u).intervalIntegrable T (2*T))
  change abelPairing ((↑) : ℝ → ℂ) (ZeroOrdinate.phase u) (ordinateWaveDerivative u) T (2*T) = _
  unfold abelPairing
  rw [hA]
  simp only [show Complex.ofRealCLM (1:ℝ) = (1:ℂ) by rfl,one_mul,sub_sub_cancel]
  have he (t : ℝ) : ZeroOrdinate.phase u t = ZeroOrdinate.phase y (t/T) := by
    simp only [wave,u,Complex.ofReal_div]
    congr 1
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_div (ZeroOrdinate.phase y) hT.ne']
  simp only [div_self hT.ne',mul_div_cancel_right₀ _ hT.ne',Complex.real_smul,dyadicPhaseShape]

/-- Uniform signed profile error on the entire microscopic frequency line. -/
theorem prime_peak_amplitude_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (Real.log T)^2 →
      ∀ y : ℝ,
        ‖contourAmplitude T (Real.log p+y/T)/((T:ℂ)*(primeBias p:ℂ)) + dyadicPhaseShape y‖ ≤
          C*(2+|y|)*relativePrimeScale T p := by
  obtain ⟨C,hC,h⟩ := prime_prefix_window_error
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with T H hT
  intro p hp hc y
  let v := Real.log (p:ℝ)
  let u := y/T
  let r := primeBias p
  let E := fun t : ℝ => ordinateSum t v+(t:ℂ)*(r:ℂ)
  let B := C*(T*r)*relativePrimeScale T p
  have hT0 : 0 < T := by linarith
  have hr : 0 < r := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)))
  have hb (t : ℝ) (ht : t ∈ Set.Icc T (2*T)) : ‖E t‖ ≤ B := H p hp hc t ht
  have hw : IntervalIntegrable (ordinateWaveDerivative u) volume 0 (2*T) :=
    (continuous_ordinateWaveDerivative u).intervalIntegrable 0 (2*T)
  have hN : IntervalIntegrable (fun t => ordinateSum t v*ordinateWaveDerivative u t) volume T (2*T) :=
    (weighted_mul_intervalIntegrable (fun ρ => ZeroOrdinate.phase v ρ.im)
      (by linarith : 0 ≤ 2*T) hw).mono_set
      (by rw [Set.uIcc_of_le (by linarith : T≤2*T),Set.uIcc_of_le (by linarith : 0≤2*T)]
          exact Set.Icc_subset_Icc hT0.le le_rfl)
  have hlin : IntervalIntegrable (fun t : ℝ => (t:ℂ)*ordinateWaveDerivative u t) volume T (2*T) :=
    (Complex.continuous_ofReal.mul (continuous_ordinateWaveDerivative u)).intervalIntegrable _ _
  have hcorr : contourAmplitude T (v+u)+(T:ℂ)*(r:ℂ)*dyadicPhaseShape y =
      abelPairing E (ZeroOrdinate.phase u) (ordinateWaveDerivative u) T (2*T) := by
    rw [modulated_abel (by linarith : 1 ≤ T)]
    have hlinear := shape_from_linear hT0 y
    change abelPairing ((↑) : ℝ → ℂ) (ZeroOrdinate.phase u) (ordinateWaveDerivative u) T (2*T) =
      (T:ℂ)*dyadicPhaseShape y at hlinear
    rw [show (T:ℂ)*(r:ℂ)*dyadicPhaseShape y = (r:ℂ)*((T:ℂ)*dyadicPhaseShape y) by ring,← hlinear]
    unfold abelPairing E
    have hi : (∫ t in T..2*T, (ordinateSum t v+(t:ℂ)*(r:ℂ))*ordinateWaveDerivative u t) =
        (∫ t in T..2*T, ordinateSum t v*ordinateWaveDerivative u t) +
          (r:ℂ)*(∫ t in T..2*T, (t:ℂ)*ordinateWaveDerivative u t) := by
      simp_rw [add_mul,show ∀ t : ℝ, (t:ℂ)*(r:ℂ)*ordinateWaveDerivative u t =
        (r:ℂ)*((t:ℂ)*ordinateWaveDerivative u t) from fun _ => by ring]
      rw [intervalIntegral.integral_add hN (hlin.const_mul _),intervalIntegral.integral_const_mul]
    rw [hi]
    ring
  have htr : T ≤ 2*T := by linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb T ⟨le_rfl,htr⟩)
  have hd (t : ℝ) : ‖ordinateWaveDerivative u t‖ = |y|/T := by
    simp [ordinateWaveDerivative,ZeroOrdinate.phase_norm,u,norm_mul,Real.norm_eq_abs,
      abs_div,abs_of_pos hT0]
  have hi : ‖∫ t in T..2*T, E t*ordinateWaveDerivative u t‖ ≤ B*|y| := by
    have hg (t : ℝ) (ht : t ∈ Set.uIoc T (2*T)) :
        ‖E t*ordinateWaveDerivative u t‖ ≤ B*(|y|/T) := by
      rw [Set.uIoc_of_le htr] at ht
      rw [norm_mul,hd]
      exact mul_le_mul_of_nonneg_right (hb t ⟨ht.1.le,ht.2⟩) (div_nonneg (abs_nonneg _) hT0.le)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hg).trans_eq
    rw [show 2*T-T=T by ring,abs_of_pos hT0]
    field_simp
  have hn : ‖abelPairing E (ZeroOrdinate.phase u) (ordinateWaveDerivative u) T (2*T)‖ ≤ B*(2+|y|) := by
    unfold abelPairing
    apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add (norm_sub_le _ _) hi)
    simp only [norm_mul,ZeroOrdinate.phase_norm,mul_one]
    linarith [hb T ⟨le_rfl,htr⟩,hb (2*T) ⟨htr,le_rfl⟩]
  have hD : (T:ℂ)*(r:ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hT0.ne')
    (Complex.ofReal_ne_zero.mpr hr.ne')
  change ‖contourAmplitude T (v+u)/((T:ℂ)*(r:ℂ))+dyadicPhaseShape y‖ ≤ _
  rw [show contourAmplitude T (v+u)/((T:ℂ)*(r:ℂ))+dyadicPhaseShape y =
    (contourAmplitude T (v+u)+(T:ℂ)*(r:ℂ)*dyadicPhaseShape y)/((T:ℂ)*(r:ℂ)) by
      rw [add_div,mul_comm ((T:ℂ)*(r:ℂ)) (dyadicPhaseShape y),mul_div_cancel_right₀ _ hD],
    hcorr,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hT0.le,Real.norm_of_nonneg hr.le]
  apply (div_le_iff₀ (mul_pos hT0 hr)).mpr
  exact hn.trans_eq (by dsimp [B]; ring)

/-- At any bounded frequency offset, the actual arithmetic amplitude converges to
the negative dyadic phase transform, uniformly along the allowed moving primes. -/
theorem moving_prime_peak_profile {ι : Type*} {l : Filter ι} {T y : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hc : ∀ᶠ i in l, (p i:ℝ) ≤ (Real.log (T i))^2)
    (hs : Tendsto (fun i => (2+|y i|)*relativePrimeScale (T i) (p i)) l (𝓝 0)) :
    Tendsto (fun i => contourAmplitude (T i) (Real.log (p i)+y i/T i)/
      (((T i:ℝ):ℂ)*(primeBias (p i):ℂ))+dyadicPhaseShape (y i)) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := prime_peak_amplitude_error
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using hs.const_mul C)
  filter_upwards [hT.eventually h,hp,hc] with i hi hpr hcap
  simpa only [mul_assoc] using hi _ hpr hcap (y i)

/-- The diagonal comparison is uniform over a full unit of physical frequency. -/
theorem prime_shifted_complex_envelope :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 3 ≤ T → ∀ p : ℕ, p.Prime →
      (p:ℝ) ≤ (Real.log T)^2 → ∀ d : ℝ, |d| ≤ 1 →
      primePowerNormalization T p * ‖complexPower T ((Real.log p+d)/Real.log T)‖ ≤
        D*(Real.log T)^6/T := by
  obtain ⟨C,hC,hrow⟩ := exists_complexPower_physical_envelope
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  refine ⟨4*Real.exp 1*C/a^2,by positivity,?_⟩
  intro t ht p hp hcap d hd
  let P := (p:ℝ)
  let L := Real.log t
  let v := Real.log P
  have ht0 : 0 < t := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hP : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hav : a ≤ v := Real.log_le_log (by norm_num) (by dsimp [P]; exact_mod_cast hp.two_le)
  have hv : 0 < v := ha.trans_le hav
  have hlg : Real.log (2*t+3) ≤ 2*L := by
    calc
      _ ≤ Real.log (t*t) := Real.log_le_log (by linarith)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+1 by linarith)])
      _ = _ := by rw [Real.log_mul ht0.ne' ht0.ne']; dsimp [L]; ring
  have hexp : Real.exp |v+d| ≤ P*Real.exp 1 := by
    rw [← Real.exp_log hP, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (abs_add_le v d).trans (add_le_add (by rw [abs_of_pos hv]) hd)
  have hrow' := hrow (v+d) t (by linarith) ((v+d)/L) (div_mul_cancel₀ _ hL.ne')
  have hw : 0 ≤ primePowerNormalization t p := div_nonneg (mul_nonneg hP.le hL.le)
    (mul_nonneg ht0.le (sq_nonneg _))
  change primePowerNormalization t p * ‖complexPower t ((v+d)/L)‖ ≤ _
  calc
    _ ≤ primePowerNormalization t p * (2*(P*Real.exp 1)*C*(2*L)) := by
      apply mul_le_mul_of_nonneg_left (hrow'.trans ?_) hw
      apply mul_le_mul _ hlg (Real.log_nonneg (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hC.le
    _ = (4*Real.exp 1*C)*(P^2*L^2)/(t*v^2) := by dsimp [primePowerNormalization,P,L,v]; ring
    _ ≤ (4*Real.exp 1*C)*((L^2)^2*L^2)/(t*a^2) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hP.le hcap 2) (sq_nonneg _)) (by positivity)
      · positivity
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hav 2) ht0.le
    _ = _ := by ring

theorem dyadicPhaseShape_norm_le (y : ℝ) : ‖dyadicPhaseShape y‖ ≤ 1 := by
  unfold dyadicPhaseShape
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1:ℝ)) (b := (2:ℝ)) (C := (1:ℝ))
    (fun t _ => (ZeroOrdinate.phase_norm y t).le)
  simpa only [show |(2:ℝ)-1| = 1 by norm_num,one_mul,mul_one] using h

private theorem square_shape_error {ι : Type*} {l : Filter ι} {Z S : ι → ℂ}
    (h : Tendsto (fun i => Z i+S i) l (𝓝 0)) (hS : ∀ i, ‖S i‖ ≤ 1) :
    Tendsto (fun i => ‖Z i‖^2-‖S i‖^2) l (𝓝 0) := by
  have hz : Tendsto (fun i => ‖Z i+S i‖) l (𝓝 0) := by simpa using h.norm
  have hbound (i : ι) : |‖Z i‖-‖S i‖| ≤ ‖Z i+S i‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using abs_norm_sub_norm_le (Z i) (-S i)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _
    (by simpa using hz.mul (hz.add (tendsto_const_nhds (x := (2:ℝ)))))
  intro i
  have hsum : ‖Z i‖+‖S i‖ ≤ ‖Z i+S i‖+2 := by
    have ha := (abs_le.mp (hbound i)).2
    linarith [hS i]
  rw [sq_sub_sq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖Z i‖+‖S i‖)]
  exact mul_le_mul (hbound i) hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Uniform microscopic power profile along moving primes, including variable offsets.
The signed ordinate-minus-complex power has the actual squared sinc shape. -/
theorem moving_prime_peak_power_profile {ι : Type*} {l : Filter ι} {T y : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hc : ∀ᶠ i in l, (p i:ℝ) ≤ (Real.log (T i))^2)
    (hshift : ∀ᶠ i in l, |y i/T i| ≤ 1)
    (hs : Tendsto (fun i => (2+|y i|)*relativePrimeScale (T i) (p i)) l (𝓝 0)) :
    Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (rawPower (T i) ((Real.log (p i)+y i/T i)/Real.log (T i)) -
        complexPower (T i) ((Real.log (p i)+y i/T i)/Real.log (T i))).re -
        (Real.sinc (y i/2))^2/(2*Real.pi)) l (𝓝 0) := by
  let Z := fun i => contourAmplitude (T i) (Real.log (p i)+y i/T i)/
    (((T i:ℝ):ℂ)*(primeBias (p i):ℂ))
  let S := fun i => dyadicPhaseShape (y i)
  let D := fun i => (2*Real.pi)^2*(mass (T i)/(T i*Real.log (T i)))
  have hA : Tendsto (fun i => ‖Z i‖^2-‖S i‖^2) l (𝓝 0) :=
    square_shape_error (moving_prime_peak_profile hT hp hc hs) (fun i => dyadicPhaseShape_norm_le _)
  have hD : Tendsto D l (𝓝 (2*Real.pi)) := by
    have h := (dyadic_mass_limit.comp hT).const_mul ((2*Real.pi)^2)
    have he : (2*Real.pi)^2*(1/(2*Real.pi)) = 2*Real.pi := by field_simp <;> ring
    rwa [he] at h
  have hpi : (2*Real.pi) ≠ 0 := by positivity
  have hdiff : Tendsto (fun i => (D i)⁻¹-(2*Real.pi)⁻¹) l (𝓝 0) := by
    simpa using (hD.inv₀ hpi).sub (tendsto_const_nhds (x := (2*Real.pi)⁻¹))
  have hsD : Tendsto (fun i => ‖S i‖^2*((D i)⁻¹-(2*Real.pi)⁻¹)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [norm_zero] using hdiff.norm)
    intro i
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have hsn : ‖S i‖ ≤ 1 := dyadicPhaseShape_norm_le (y i)
    have hs2 := pow_le_pow_left₀ (norm_nonneg (S i)) hsn 2
    exact mul_le_of_le_one_left (norm_nonneg ((D i)⁻¹-(2*Real.pi)⁻¹)) (by simpa only [one_pow] using hs2)
  have hraw : Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (rawPower (T i) ((Real.log (p i)+y i/T i)/Real.log (T i))).re -
      (Real.sinc (y i/2))^2/(2*Real.pi)) l (𝓝 0) := by
    apply (show Tendsto (fun i => (‖Z i‖^2-‖S i‖^2)/D i + ‖S i‖^2*((D i)⁻¹-(2*Real.pi)⁻¹))
      l (𝓝 0) by simpa using (hA.div hD hpi).add hsD).congr'
    obtain ⟨d,_,hd,_,hm⟩ := dyadic_mass_bounds
    filter_upwards [hp,hT.eventually_gt_atTop 1,hT.eventually hm] with i hi ht hm'
    have hmpos : 0 < mass (T i) := (mul_pos (mul_pos hd (by linarith)) (Real.log_pos ht)).trans_le hm'.1
    rw [prime_normalized_raw_eq _ hi ht hmpos,div_div,← dyadicPhaseShape_norm_sq]
    dsimp [Z,S,D]
    ring
  obtain ⟨K,hK,hrow⟩ := prime_shifted_complex_envelope
  have hbase : Tendsto (fun t : ℝ => (Real.log t)^(6:ℕ)/t) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have hc0 : Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (complexPower (T i) ((Real.log (p i)+y i/T i)/Real.log (T i))).re) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa only [Function.comp_def,mul_div_assoc, mul_zero] using (hbase.comp hT).const_mul K)
    filter_upwards [hT.eventually_ge_atTop 3,hp,hc,hshift] with i ht hpr hcap hδ
    have hw : 0 ≤ primePowerNormalization (T i) (p i) := by
      unfold primePowerNormalization
      apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
        (mul_nonneg (by linarith) (sq_nonneg _))
    rw [norm_mul,Real.norm_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hw).trans
      (by simpa [mul_div_assoc] using hrow (T i) ht (p i) hpr hcap (y i/T i) hδ)
  have hfull := hraw.sub hc0
  simpa only [Complex.sub_re,mul_sub,sub_zero,sub_right_comm] using hfull

end RiemannResearch.Analysis.DyadicSignedPairRemainder
