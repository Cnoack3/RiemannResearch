import RiemannResearch.Analysis.DyadicPrimePeakProfile
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Total absolute mass of the microscopic prime peaks

A finite union can have overlapping intervals. The bound below applies to
arbitrary subfamilies of the allowable positive primes and arbitrary bounded
Fourier weights, in the actual sharp dyadic spectrum.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ENNReal Nat
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open DyadicZeroWasserstein

def primePeakWindow (T R : ℝ) (p : ℕ) : Set ℝ :=
  Set.Icc ((Real.log (p:ℝ)-R/T)/Real.log T) ((Real.log (p:ℝ)+R/T)/Real.log T)

def primePeakWindows (T R : ℝ) (D : Finset ℕ) : Set ℝ := ⋃ p ∈ D, primePeakWindow T R p

private theorem raw_norm_eq_re (T u : ℝ) : ‖rawPower T u‖ = (rawPower T u).re := by
  rw [rawPower_eq_norm_sq]
  let a := ‖contourAmplitude T (u*Real.log T)‖^2
  change ‖(a:ℂ)/((mass T:ℝ):ℂ)‖ = ((a:ℂ)/((mass T:ℝ):ℂ)).re
  simp only [← Complex.ofReal_div,Complex.ofReal_re]
  exact Complex.norm_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

private theorem normalized_window_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime →
      (p:ℝ) ≤ (Real.log T)^2 → relativePrimeScale T p ≤ 1 →
      ∀ u ∈ primePeakWindow T R p, primePowerNormalization T p * ‖rawPower T u-complexPower T u‖ ≤ A := by
  obtain ⟨C,hC,hA⟩ := prime_peak_amplitude_error
  obtain ⟨K,hK,hKrow⟩ := prime_shifted_complex_envelope
  obtain ⟨d,_,hd,_,hM⟩ := dyadic_mass_bounds
  let U := C*(2+R)+1
  let B := (2*Real.pi)^2*d
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hz : Tendsto (fun t : ℝ => K*(Real.log t)^(6:ℕ)/t) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (Real.log t)^(6:ℕ)/t) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [mul_zero,mul_div_assoc] using hbase.const_mul K
  refine ⟨U^2/B+1,by positivity,?_⟩
  filter_upwards [hA,hM,hz.eventually_le_const zero_lt_one,eventually_ge_atTop (3:ℝ),eventually_ge_atTop R]
    with T ha hm hz ht hRT
  intro p hp hcap hs u hu
  let L := Real.log T
  let v := Real.log (p:ℝ)
  let y := (u*L-v)*T
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlog : 0 < v := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu' : (v-R/T)/L ≤ u ∧ u ≤ (v+R/T)/L := hu
  have hΔ : |u*L-v| ≤ R/T := abs_le.mpr
    ⟨by linarith [(div_le_iff₀ hL).mp hu'.1],by linarith [(le_div_iff₀ hL).mp hu'.2]⟩
  have hy : |y| ≤ R := by
    change |(u*L-v)*T| ≤ R
    rw [abs_mul,abs_of_pos hT0]
    exact (le_div_iff₀ hT0).mp hΔ
  have hδ : |y/T| ≤ 1 := by rw [abs_div,abs_of_pos hT0,div_le_one hT0]; exact hy.trans hRT
  have hv : v+y/T = u*L := by dsimp [y]; rw [mul_div_cancel_right₀ _ hT0.ne']; ring
  have hu0 : (v+y/T)/L = u := by rw [hv,mul_div_cancel_right₀ _ hL.ne']
  let z := contourAmplitude T (v+y/T)/((T:ℂ)*(primeBias p:ℂ))
  have hZ : ‖z‖ ≤ U := by
    have h := ha p hp hcap y
    have hshape := dyadicPhaseShape_norm_le y
    calc
      ‖z‖ ≤ ‖z+dyadicPhaseShape y‖+‖dyadicPhaseShape y‖ := by
        simpa only [add_neg_cancel_right,norm_neg] using norm_add_le (z+dyadicPhaseShape y) (-dyadicPhaseShape y)
      _ ≤ C*(2+|y|)*relativePrimeScale T p+1 := add_le_add h hshape
      _ ≤ U := by
        change C*(2+|y|)*relativePrimeScale T p+1 ≤ C*(2+R)+1
        apply add_le_add _ le_rfl
        exact (mul_le_of_le_one_right (by positivity) hs).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have hmpos : 0 < mass T := (mul_pos (mul_pos hd hT0) hL).trans_le hm.1
  have hd' : d ≤ mass T/(T*L) := (le_div_iff₀ (mul_pos hT0 hL)).mpr (by simpa [mul_assoc] using hm.1)
  have hraw : primePowerNormalization T p * ‖rawPower T u‖ ≤ U^2/B := by
    rw [raw_norm_eq_re,← hu0,prime_normalized_raw_eq (v+y/T) hp (by linarith) hmpos,div_div]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg z) hZ 2) hB
      (mul_le_mul_of_nonneg_left hd' (sq_nonneg _))
  have hcomp : primePowerNormalization T p * ‖complexPower T u‖ ≤ 1 := by
    rw [← hu0]
    exact (hKrow T ht p hp hcap (y/T) hδ).trans hz
  have hw : 0 ≤ primePowerNormalization T p :=
    div_nonneg (mul_nonneg hP.le hL.le) (mul_nonneg hT0.le (sq_nonneg _))
  calc
    _ ≤ primePowerNormalization T p*(‖rawPower T u‖+‖complexPower T u‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ ≤ _ := by rw [mul_add]; exact add_le_add hraw hcomp

private theorem sum_log_weights {X : ℝ} (hX : 1 ≤ X) (D : Finset ℕ)
    (hd : ∀ p ∈ D, (p:ℝ) ≤ X ∧ 1 ≤ p) :
    ∑ p ∈ D, (Real.log (p:ℝ))^2/(p:ℝ) ≤ (Real.log X)^2*(1+Real.log X) := by
  have hsub : D ⊆ Finset.Icc 1 ⌊X⌋₊ := fun p hp =>
    Finset.mem_Icc.mpr ⟨(hd p hp).2,Nat.le_floor (hd p hp).1⟩
  have hh : ∑ p ∈ D, (p:ℝ)⁻¹ ≤ 1+Real.log X := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_floor_le_one_add_log X hX
  calc
    _ ≤ ∑ p ∈ D, (Real.log X)^2*(p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hd p hp).2
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log (by linarith) (hd p hp).1) 2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Real.log X)^2*∑ p ∈ D, (p:ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)

private theorem union_bound (T R : ℝ) (D : Finset ℕ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in primePeakWindows T R D, f u) ≤ ∑ p ∈ D, ∫⁻ u in primePeakWindow T R p, f u := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [primePeakWindows]
  | @insert p D hp ih =>
    rw [Finset.sum_insert hp]
    have he : primePeakWindows T R (insert p D) = primePeakWindow T R p ∪ primePeakWindows T R D := by
      ext u
      simp [primePeakWindows]
    rw [he]
    exact (lintegral_union_le f _ _).trans (add_le_add le_rfl ih)

/-- Uniform absolute mass on arbitrary subfamilies of all positive
polylogarithmic prime peaks. The overlap of different peaks is allowed. -/
theorem prime_peak_union_bound {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ D : Finset ℕ,
      (∀ p ∈ D, p.Prime ∧ (p:ℝ) ≤ (Real.log T)^(2-η)) →
      (∫⁻ u in primePeakWindows T R D, ENNReal.ofReal ‖rawPower T u-complexPower T u‖) ≤
        ENNReal.ofReal (C*(Real.log (Real.log T))^3/(Real.log T)^2) := by
  obtain ⟨A,hA,ha⟩ := normalized_window_bound hR
  refine ⟨24*(R+1)*A,by positivity,?_⟩
  have hs : Tendsto (fun T : ℝ => (Real.log (Real.log T))^3/(Real.log T)^(η/2)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (Real.log t)^(3:ℕ)/t^(η/2)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (half_pos hη)).tendsto_div_nhds_zero
    simpa only [Function.comp_def] using hbase.comp Real.tendsto_log_atTop
  filter_upwards [ha,hs.eventually_le_const zero_lt_one,eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T H hscale ht hL hℓ
  intro D hD
  let L := Real.log T
  change 1 ≤ Real.log L at hℓ
  let f := fun u => ENNReal.ofReal ‖rawPower T u-complexPower T u‖
  let w := fun p : ℕ => (Real.log (p:ℝ))^2/(p:ℝ)
  have ht0 : 0 < T := by linarith
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hpc (p : ℕ) (hp : p ∈ D) : (p:ℝ) ≤ L^2 :=
    (hD p hp).2.trans (by rw [← Real.rpow_natCast L 2]; apply Real.rpow_le_rpow_of_exponent_le hL.le; norm_num <;> linarith)
  have hweights := sum_log_weights (X := L^2) (by simpa using one_le_pow₀ hL.le (n := 2)) D
    (fun p hp => ⟨hpc p hp,(hD p hp).1.one_lt.le⟩)
  have hlocal (p : ℕ) (hp : p ∈ D) :
      (∫⁻ u in primePeakWindow T R p, f u) ≤ ENNReal.ofReal ((2*R*A/L^2)*w p) := by
    have hpr := (hD p hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hv : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    let b := A*T*w p/L
    have hb : 0 ≤ b := by dsimp [b,w]; positivity
    have hval (u : ℝ) (hu : u ∈ primePeakWindow T R p) : f u ≤ ENNReal.ofReal b := by
      apply ENNReal.ofReal_le_ofReal
      have hh := H p hpr (hpc p hp) ((relativePrimeScale_le_polylog hL (hD p hp).2).trans hscale) u hu
      have hnorm : 0 < primePowerNormalization T p :=
        div_pos (mul_pos hp0 hL0) (mul_pos ht0 (sq_pos_of_pos hv))
      have hcancel : primePowerNormalization T p*b = A := by
        dsimp [primePowerNormalization,b,w,L]
        field_simp [ht0.ne',hL0.ne',hp0.ne',hv.ne']
        <;> ring
      by_contra! hn
      have hlt := mul_lt_mul_of_pos_left hn hnorm
      rw [hcancel] at hlt
      exact (not_lt_of_ge hh) hlt
    calc
      _ ≤ ∫⁻ _u in primePeakWindow T R p, ENNReal.ofReal b := setLIntegral_mono' measurableSet_Icc hval
      _ = ENNReal.ofReal b * volume (primePeakWindow T R p) := by simp
      _ = _ := by
        rw [primePeakWindow,Real.volume_Icc,← ENNReal.ofReal_mul hb]
        congr 1
        dsimp [b,w,L]
        field_simp [ht0.ne',(Real.log_pos (by linarith : 1 < T)).ne',hp0.ne']
        <;> ring
  calc
    _ ≤ ∑ p ∈ D, ∫⁻ u in primePeakWindow T R p, f u := union_bound T R D f
    _ ≤ ∑ p ∈ D, ENNReal.ofReal ((2*R*A/L^2)*w p) := Finset.sum_le_sum hlocal
    _ = ENNReal.ofReal ((2*R*A/L^2)*∑ p ∈ D, w p) := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
      intro p _
      dsimp [w]
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_pow] at hweights
      change (2*R*A/L^2)*∑ p ∈ D, w p ≤ (24*(R+1)*A)*(Real.log L)^3/L^2
      have hx : (2*Real.log L)^2*(1+2*Real.log L) ≤ 12*(Real.log L)^3 := by
        have hm := mul_le_mul_of_nonneg_left (show 1+2*Real.log L ≤ 3*Real.log L by linarith)
          (sq_nonneg (2*Real.log L))
        nlinarith only [hm]
      have hsum : (∑ p ∈ D, w p) ≤ 12*(Real.log L)^3 := by
        exact (by simpa [w] using hweights : (∑ p ∈ D, w p) ≤ (2*Real.log L)^2*(1+2*Real.log L)).trans hx
      apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
      field_simp [hL0.ne']
      nlinarith [mul_nonneg hA.le (pow_nonneg (by linarith : 0 ≤ Real.log L) 3)]

/-- Uniformly bounded tests may vary with the height. Their absolute contribution
from any selected subfamily of microscopic prime peaks tends to zero. -/
theorem prime_peak_test_union_tendsto {ι : Type*} {l : Filter ι} {T : ι → ℝ}
    {R η M : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hM : 0 ≤ M) (hT : Tendsto T l atTop)
    (P : ι → Finset ℕ) (hp : ∀ᶠ i in l, ∀ p ∈ P i, p.Prime ∧ (p:ℝ) ≤ (Real.log (T i))^(2-η))
    (test : ι → ℝ → ℂ) (hw : ∀ᶠ i in l, ∀ u ∈ primePeakWindows (T i) R (P i), ‖test i u‖ ≤ M) :
    Tendsto (fun i => ∫⁻ u in primePeakWindows (T i) R (P i),
      ENNReal.ofReal ‖test i u*(rawPower (T i) u-complexPower (T i) u)‖) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := prime_peak_union_bound hR hη
  have hb : Tendsto (fun v : ℝ => (Real.log v)^(3:ℕ)/v^(2:ℕ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : 0 < ((2:ℕ):ℝ))).tendsto_div_nhds_zero
  have hz : Tendsto (fun i => ENNReal.ofReal (M*(C*(Real.log (Real.log (T i)))^3/(Real.log (T i))^2))) l (𝓝 0) := by
    have h0 := ((hb.comp (Real.tendsto_log_atTop.comp hT)).const_mul C).const_mul M
    simpa only [ENNReal.ofReal_zero,mul_zero,Function.comp_def,mul_div_assoc] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (Eventually.of_forall fun _ => bot_le) _
  filter_upwards [hT.eventually h,hp,hw] with i hi hpr htest
  let W := primePeakWindows (T i) R (P i)
  have hm : MeasurableSet W := MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => measurableSet_Icc
  let f := fun u => ENNReal.ofReal ‖rawPower (T i) u-complexPower (T i) u‖
  calc
    _ ≤ ∫⁻ u in W, ENNReal.ofReal M*f u := by
      apply setLIntegral_mono' hm
      intro u hu
      rw [norm_mul,← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (htest u hu) (norm_nonneg _))
    _ = ENNReal.ofReal M * ∫⁻ u in W, f u := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C*(Real.log (Real.log (T i)))^3/(Real.log (T i))^2) :=
      mul_le_mul_of_nonneg_left (hi (P i) hpr) bot_le
    _ = _ := (ENNReal.ofReal_mul hM).symm

end RiemannResearch.Analysis.DyadicSignedPairRemainder
