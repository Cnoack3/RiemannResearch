import RiemannResearch.Analysis.DyadicPrimeAxisCounterexample

/-!
# Uniform moving-prime bias in the actual dyadic zero spectrum

At the physical prime frequency the true dyadic ordinate amplitude has a
uniform negative main term. The threshold below allows the prime to approach
the squared logarithmic scale up to a power of the iterated logarithm.
The normalization and the Cauchy row estimate use the same sharp dyadic block.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open MontgomeryPrimeTrace PrimeCountingWindow ActualZeroOrdinate DyadicZeroWasserstein

def primeBias (p : ℕ) : ℝ := Real.log p / (2 * Real.pi * Real.sqrt p)

def relativePrimeScale (T : ℝ) (p : ℕ) : ℝ :=
  Real.sqrt p * (Real.log (Real.log T))^3 / Real.log T

def normalizedPrimeAmplitude (T : ℝ) (p : ℕ) : ℂ :=
  (contourAmplitude T (Real.log p) / (T : ℂ)) / (primeBias p : ℂ)

def primePowerNormalization (T : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * Real.log T / (T * (Real.log p)^2)

private theorem primeBias_pos {p : ℕ} (hp : p.Prime) : 0 < primeBias p :=
  div_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)))

private theorem twice_height : Tendsto (fun T : ℝ => 2*T) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b/2)] with T h using (by linarith)

private theorem contour_integer_split {T : ℝ} (hT : 1 ≤ T) (p : ℕ) (bias : ℝ) :
    contourAmplitude T (Real.log p)/(T : ℂ)+(bias : ℂ) =
      2*(ordinateSum (2*T) (Real.log p)/((2*T : ℝ):ℂ)+(bias:ℂ)) -
        (ordinateSum T (Real.log p)/(T:ℂ)+(bias:ℂ)) := by
  rw [contourAmplitude,ordinateAbelAmplitude_primePrefix (by linarith : 1 ≤ 2*T),
    ordinateAbelAmplitude_primePrefix hT]
  have hn : (T:ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by linarith)
  push_cast
  field_simp [hn]
  <;> ring

/-- Uniform dyadic amplitude error at every integer frequency. -/
private theorem integer_contour_remainder :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, 1 < p →
      ‖contourAmplitude T (Real.log p)/(T:ℂ)+(rationalLandauMain p 1:ℂ)‖ ≤
        K*(2*horizontalLogRate (2*T)+horizontalLogRate T)*(1+Real.log p)^2 := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [h,twice_height.eventually h,eventually_ge_atTop (1:ℝ)] with T ht ht' hT
  intro p hp
  have a := ht p 1 (by decide) hp
  have a' := ht' p 1 (by decide) hp
  simp only [Nat.cast_one,div_one] at a a'
  rw [contour_integer_split hT p (rationalLandauMain p 1)]
  calc
    _ ≤ ‖(2:ℂ)*_‖+‖_‖ := norm_sub_le _ _
    _ ≤ 2*(K*horizontalLogRate (2*T)*(1+Real.log p)^2) +
        K*horizontalLogRate T*(1+Real.log p)^2 := by
      rw [norm_mul,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left a' (by norm_num)) a
    _ = _ := by ring

/-- Uniform dyadic amplitude error for every prime at once. -/
theorem prime_contour_remainder :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime →
      ‖contourAmplitude T (Real.log p)/(T:ℂ)+(primeBias p:ℂ)‖ ≤
        K*(2*horizontalLogRate (2*T)+horizontalLogRate T)*(1+Real.log p)^2 := by
  obtain ⟨K,hK,h⟩ := integer_contour_remainder
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht p hp
  have hb : rationalLandauMain p 1 = primeBias p := by
    simpa only [pow_one,primeBias] using prime_axis_main (p := p) (r := 1) hp (by decide)
  simpa only [hb] using ht p hp.one_lt

private theorem relativePrimeScale_nonneg {T : ℝ} {p : ℕ}
    (hL : 0 ≤ Real.log T) (hℓ : 0 ≤ Real.log (Real.log T)) : 0 ≤ relativePrimeScale T p :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hℓ _)) hL

private theorem twice_log_rate {T : ℝ} (hT : 2 ≤ T)
    (hℓ : 1 ≤ Real.log (Real.log T)) : horizontalLogRate (2*T) ≤ 4*horizontalLogRate T := by
  let L := Real.log T
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hadd : Real.log (2*T) = Real.log 2 + L := Real.log_mul (by norm_num) hT0.ne'
  have ht : L ≤ Real.log (2*T) := by rw [hadd]; linarith
  have hl2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hT
  have hu : Real.log (2*T) ≤ 2*L := by rw [hadd]; linarith
  have hlo : 0 ≤ Real.log (Real.log (2*T)) :=
    (by linarith : 0 ≤ Real.log L).trans (Real.log_le_log hL ht)
  have hh : Real.log (Real.log (2*T)) ≤ 2*Real.log L := by
    calc
      _ ≤ Real.log (2*L) := Real.log_le_log (hL.trans_le ht) hu
      _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL.ne'
      _ ≤ _ := by linarith
  change Real.log (Real.log (2*T))^2/Real.log (2*T) ≤ 4*(Real.log L^2/L)
  calc
    _ ≤ (2*Real.log L)^2/L := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hlo hh 2) hL ht
    _ = _ := by ring

/-- Absolute amplitude error with the von Mangoldt main term. The constant is
uniform in the integer, including powers with unbounded exponent. -/
theorem integer_axis_amplitude_error :
    ∃ K > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 1 < n →
      ‖contourAmplitude T (Real.log n)/(T:ℂ) +
        ((ArithmeticFunction.vonMangoldt n / (2*Real.pi*Real.sqrt n) : ℝ):ℂ)‖ ≤
        K * horizontalLogRate T * (Real.log n)^2 := by
  obtain ⟨K,hK,h⟩ := integer_contour_remainder
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  refine ⟨9*K*(1+a⁻¹)^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T ht hT hℓ n hn
  have hm := rationalLandauMain_eq_vonMangoldt_div_sqrt (m := 1) (by decide) hn
  simp only [one_dvd,if_true,Nat.div_one,Nat.cast_one,div_one] at hm
  have hb := ht n hn
  rw [hm] at hb
  have hv : a ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlin : 1 + Real.log n ≤ (1+a⁻¹)*Real.log n := by
    have e := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)
    rw [inv_mul_cancel₀ ha.ne'] at e
    linarith
  have hrate : 0 ≤ horizontalLogRate T :=
    div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
  have hr := twice_log_rate hT hℓ
  calc
    _ ≤ _ := hb
    _ ≤ (K*(9*horizontalLogRate T))*(((1+a⁻¹)*Real.log n)^2) := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by linarith) hlin 2) (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = _ := by ring

private theorem relative_weight_bound {T : ℝ} {p : ℕ} (hp : p.Prime) (hT : 2 ≤ T)
    (hℓ : 1 ≤ Real.log (Real.log T)) (hcap : (p:ℝ) ≤ (Real.log T)^2) :
    (2*horizontalLogRate (2*T)+horizontalLogRate T)*(1+Real.log p)^2 / primeBias p ≤
      (18*Real.pi*(4+(Real.log 2)⁻¹))*relativePrimeScale T p := by
  let L := Real.log T
  let ℓ := Real.log L
  let v := Real.log (p:ℝ)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hv0 : 0 < v := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvlo : Real.log 2 ≤ v := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hvhi : v ≤ 2*ℓ := by
    calc
      _ ≤ Real.log (L^2) := Real.log_le_log (by exact_mod_cast hp.pos) hcap
      _ = _ := by simp [ℓ,Real.log_pow]
  have ha : (1+v)^2/v ≤ (4+(Real.log 2)⁻¹)*ℓ := by
    have hi := inv_anti₀ hlog2 hvlo
    have hz : (1+v)^2/v = v+2+v⁻¹ := by field_simp; ring
    rw [hz]
    have hm : (Real.log 2)⁻¹ ≤ (Real.log 2)⁻¹*ℓ :=
      le_mul_of_one_le_right (inv_nonneg.mpr hlog2.le) hℓ
    linarith
  have hr := twice_log_rate hT hℓ
  have hs : 2*horizontalLogRate (2*T)+horizontalLogRate T ≤ 9*(ℓ^2/L) := by
    change horizontalLogRate (2*T) ≤ 4*(ℓ^2/L) at hr
    change 2*horizontalLogRate (2*T)+ℓ^2/L ≤ _
    linarith
  have hp0 : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  calc
    _ = (2*horizontalLogRate (2*T)+horizontalLogRate T) *
      ((1+v)^2/v) * (2*Real.pi*Real.sqrt p) := by
        unfold primeBias
        dsimp [v]
        field_simp
        <;> ring
    _ ≤ (9*(ℓ^2/L)) * ((4+(Real.log 2)⁻¹)*ℓ) * (2*Real.pi*Real.sqrt p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hs ha (div_nonneg (sq_nonneg _) hv0.le) (by positivity)
    _ = _ := by unfold relativePrimeScale; dsimp [ℓ,L]; ring

/-- A sharp logarithmic envelope for normalized amplitudes. -/
theorem normalized_prime_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (Real.log T)^2 →
      ‖normalizedPrimeAmplitude T p+1‖ ≤ C*relativePrimeScale T p := by
  obtain ⟨K,hK,h⟩ := prime_contour_remainder
  refine ⟨K*(18*Real.pi*(4+(Real.log 2)⁻¹)),by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T ht hT hℓ
  intro p hp hc
  have hr := primeBias_pos hp
  have hn : (primeBias p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : normalizedPrimeAmplitude T p+1 =
      (contourAmplitude T (Real.log p)/(T:ℂ)+(primeBias p : ℂ))/(primeBias p:ℂ) := by
    rw [normalizedPrimeAmplitude,add_div,div_self hn]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  calc
    _ ≤ (K*(2*horizontalLogRate (2*T)+horizontalLogRate T)*(1+Real.log p)^2)/primeBias p :=
      div_le_div_of_nonneg_right (ht p hp) hr.le
    _ = K*((2*horizontalLogRate (2*T)+horizontalLogRate T)*(1+Real.log p)^2/primeBias p) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (relative_weight_bound hp hT hℓ hc) hK.le

theorem prime_below_log_sq {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hs : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0)) :
    ∀ᶠ i in l, (p i : ℝ) ≤ (Real.log (T i))^2 := by
  filter_upwards [hs.eventually_le_const zero_lt_one, (Real.tendsto_log_atTop.comp hT).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hT)).eventually_ge_atTop 1]
    with i hi hL hℓ
  change Real.sqrt (p i)*(Real.log (Real.log (T i)))^3/Real.log (T i) ≤ 1 at hi
  have ht : Real.sqrt (p i) ≤ Real.log (T i) :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hℓ)).trans
      (by simpa using (div_le_iff₀ hL).mp hi)
  simpa [Real.sq_sqrt (Nat.cast_nonneg (p i))] using pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2

theorem normalized_prime_amplitude_limit {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0)) :
    Tendsto (fun i => normalizedPrimeAmplitude (T i) (p i)) l (𝓝 (-1)) := by
  obtain ⟨C,hC,hb⟩ := normalized_prime_error
  have hz : Tendsto (fun i => normalizedPrimeAmplitude (T i) (p i)+1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa using hs.const_mul C)
    filter_upwards [hT.eventually hb,hp,prime_below_log_sq hT hs] with i hi hpr hc
    exact hi _ hpr hc
  simpa using hz.sub (tendsto_const_nhds (x := (1:ℂ)))

theorem prime_normalized_raw_eq {T : ℝ} {p : ℕ} (v : ℝ) (hp : p.Prime) (hT : 1 < T)
    (hD : 0 < mass T) :
    primePowerNormalization T p * (rawPower T (v/Real.log T)).re =
      ‖(contourAmplitude T v/(T:ℂ))/(primeBias p:ℂ)‖^2 / ((2*Real.pi)^2*(mass T/(T*Real.log T))) := by
  have hL := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hv : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hr := primeBias_pos hp
  have hsqrt := Real.sqrt_pos.mpr hp0
  have hc : (p:ℝ)*(primeBias p)^2 = (Real.log p)^2/(2*Real.pi)^2 := by
    rw [primeBias,div_pow,mul_pow,Real.sq_sqrt hp0.le]
    field_simp
    <;> ring
  have hn : ‖(contourAmplitude T v/(T:ℂ))/(primeBias p:ℂ)‖ =
      ‖contourAmplitude T v‖/T/primeBias p := by
    simp [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hT0,abs_of_pos hr]
  rw [rawPower_eq_norm_sq,div_mul_cancel₀ _ hL.ne',hn]
  change primePowerNormalization T p * ((↑(‖contourAmplitude T v‖^2) / ↑(mass T)):ℂ).re = _
  rw [← Complex.ofReal_div,Complex.ofReal_re]
  have hconst : (p:ℝ)*(primeBias p)^2/(Real.log p)^2 = 1/(2*Real.pi)^2 := by
    rw [hc]
    field_simp
    <;> ring
  calc
    _ = (‖contourAmplitude T v‖/T/primeBias p)^2 *
        ((p:ℝ)*(primeBias p)^2/(Real.log p)^2) / (mass T/(T*Real.log T)) := by
          unfold primePowerNormalization
          field_simp [hT0.ne',hL.ne',hr.ne',hv.ne',hD.ne']
          <;> ring
    _ = _ := by rw [hconst]; ring

private theorem normalized_raw_eq {T : ℝ} {p : ℕ} (hp : p.Prime) (hT : 1 < T)
    (hD : 0 < mass T) :
    primePowerNormalization T p * (rawPower T (Real.log p/Real.log T)).re =
      ‖normalizedPrimeAmplitude T p‖^2 / ((2*Real.pi)^2*(mass T/(T*Real.log T))) :=
  prime_normalized_raw_eq _ hp hT hD

private theorem complex_normalized_small {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hc : ∀ᶠ i in l, (p i:ℝ) ≤ (Real.log (T i))^2) :
    Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (complexPower (T i) (Real.log (p i)/Real.log (T i))).re) l (𝓝 0) := by
  obtain ⟨C,hC,hrow⟩ := exists_complexPower_physical_envelope
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hslow : Tendsto (fun i => (Real.log (T i))^6/T i) l (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => (Real.log t)^(6:ℕ)/t) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [Function.comp_def] using hbase.comp hT
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using hslow.const_mul (4*C/a^2))
  filter_upwards [hT.eventually_ge_atTop 3,hp,hc] with i ht hpr hcap
  let t := T i
  let P := (p i:ℝ)
  let L := Real.log t
  let v := Real.log P
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hL : 0 < L := Real.log_pos (by dsimp [t]; linarith)
  have hP : 0 < P := by dsimp [P]; exact_mod_cast hpr.pos
  have hav : a ≤ v := Real.log_le_log (by norm_num) (by dsimp [P]; exact_mod_cast hpr.two_le)
  have hv : 0 < v := ha.trans_le hav
  have hlg : Real.log (2*t+3) ≤ 2*L := by
    calc
      _ ≤ Real.log (t*t) := Real.log_le_log (by linarith)
        (by dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ T i+1 by linarith)])
      _ = _ := by rw [Real.log_mul ht0.ne' ht0.ne']; dsimp [L]; ring
  have hw : 0 ≤ primePowerNormalization t (p i) := div_nonneg (mul_nonneg hP.le hL.le)
    (mul_nonneg ht0.le (sq_nonneg _))
  have hh := hrow v t (by dsimp [t]; linarith) (v/L) (div_mul_cancel₀ _ hL.ne')
  rw [abs_of_pos hv,show Real.exp v = P from Real.exp_log hP] at hh
  have hcre : ‖(complexPower t (v/L)).re‖ ≤ (2*P)*C*(2*L) := by
    calc
      _ ≤ ‖complexPower t (v/L)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left hlg (by positivity))
  change ‖primePowerNormalization t (p i)*(complexPower t (v/L)).re‖ ≤ (4*C/a^2)*(L^6/t)
  rw [norm_mul,Real.norm_of_nonneg hw]
  calc
    _ ≤ primePowerNormalization t (p i)*((2*P)*C*(2*L)) :=
      mul_le_mul_of_nonneg_left hcre hw
    _ = 4*C*(P^2*L^2)/(t*v^2) := by dsimp [primePowerNormalization,P,L,v]; ring
    _ ≤ 4*C*((L^2)^2*L^2)/(t*a^2) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hP.le hcap 2) (sq_nonneg _)) (by positivity)
      · positivity
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hav 2) ht0.le
    _ = _ := by ring

/-- Unconditional normalized difference at moving prime frequencies, for arbitrary
sampling filters with sqrt(p) (log log T)^3 / log T tending to zero. -/
theorem moving_prime_axis_power_limit {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0)) :
    Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (rawPower (T i) (Real.log (p i)/Real.log (T i)) -
        complexPower (T i) (Real.log (p i)/Real.log (T i))).re) l (𝓝 (1/(2*Real.pi))) := by
  have hA := (normalized_prime_amplitude_limit hT hp hs).norm.pow 2
  have hM := dyadic_mass_limit.comp hT
  have hden : (2*Real.pi)^2*(1/(2*Real.pi)) ≠ 0 := by positivity
  have hraw : Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (rawPower (T i) (Real.log (p i)/Real.log (T i))).re) l (𝓝 (1/(2*Real.pi))) := by
    have he := hA.div (hM.const_mul ((2*Real.pi)^2)) hden
    have he0 : ‖(-1:ℂ)‖^2/((2*Real.pi)^2*(1/(2*Real.pi))) = 1/(2*Real.pi) := by
      simp only [norm_neg,norm_one,one_pow]
      field_simp
      <;> ring
    rw [he0] at he
    apply he.congr'
    obtain ⟨d,D,hd,_,hm⟩ := dyadic_mass_bounds
    filter_upwards [hp,hT.eventually_gt_atTop 1,hT.eventually hm] with i hi ht hm'
    have hmass : 0 < mass (T i) :=
      (mul_pos (mul_pos hd (by linarith)) (Real.log_pos ht)).trans_le hm'.1
    exact (normalized_raw_eq hi ht hmass).symm
  have hcomplex := complex_normalized_small hT hp (prime_below_log_sq hT hs)
  simpa only [Complex.sub_re,mul_sub,sub_zero] using hraw.sub hcomplex

theorem relativePrimeScale_le_polylog {T η : ℝ} {p : ℕ}
    (hL : 1 < Real.log T) (hcap : (p : ℝ) ≤ (Real.log T)^(2-η)) :
    relativePrimeScale T p ≤ (Real.log (Real.log T))^3/(Real.log T)^(η/2) := by
  let L := Real.log T
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hr : Real.sqrt (p:ℝ) ≤ L^(1-η/2) := by
    calc
      _ ≤ Real.sqrt (L^(2-η)) := Real.sqrt_le_sqrt hcap
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]; congr 1; ring
  calc
    relativePrimeScale T p ≤ L^(1-η/2)*(Real.log L)^3/L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (pow_nonneg (Real.log_nonneg hL.le) _)) hL0.le
    _ = _ := by
      rw [Real.rpow_sub hL0,Real.rpow_one]
      field_simp [hL0.ne',(Real.rpow_pos_of_pos hL0 (η/2)).ne']
      <;> ring

/-- The Atlas's polylogarithmic-prime regime follows for every fixed exponent below two. -/
theorem polylog_prime_axis_power_limit {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    {η : ℝ} (hη : 0 < η) (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hc : ∀ᶠ i in l, (p i:ℝ) ≤ (Real.log (T i))^(2-η)) :
    Tendsto (fun i => primePowerNormalization (T i) (p i) *
      (rawPower (T i) (Real.log (p i)/Real.log (T i)) -
        complexPower (T i) (Real.log (p i)/Real.log (T i))).re) l (𝓝 (1/(2*Real.pi))) := by
  apply moving_prime_axis_power_limit hT hp
  let L := fun i => Real.log (T i)
  have hl : Tendsto L l atTop := Real.tendsto_log_atTop.comp hT
  have hz : Tendsto (fun i => (Real.log (L i))^3/(L i)^(η/2)) l (𝓝 0) := by
    have hη' : 0 < η/2 := half_pos hη
    have hbase : Tendsto (fun t : ℝ => (Real.log t)^(3:ℕ)/t^(η/2)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) hη').tendsto_div_nhds_zero
    simpa only [Function.comp_def] using hbase.comp hl
  apply squeeze_zero' _ _ hz
  · filter_upwards [hl.eventually_gt_atTop 1] with i hi
    exact relativePrimeScale_nonneg (le_of_lt (zero_lt_one.trans hi)) (Real.log_nonneg hi.le)
  · filter_upwards [hc,hl.eventually_gt_atTop 1] with i h hi
    exact relativePrimeScale_le_polylog hi h

/-- The same relative scale bounds the signed prefix residual on every moving dyadic block. -/
theorem prime_prefix_window_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (Real.log T)^2 →
      ∀ t ∈ Set.Icc T (2*T),
        ‖ordinateSum t (Real.log p)+(t:ℂ)*(primeBias p:ℂ)‖ ≤
          C * (T*primeBias p) * relativePrimeScale T p := by
  obtain ⟨K,hK,hprev⟩ := eventually_rational_ordinate_remainder_loglog
  obtain ⟨H,hbound⟩ := eventually_atTop.1 hprev
  let C := 18*Real.pi*(4+(Real.log 2)⁻¹)
  have hC : 0 < C := by have := Real.log_pos (by norm_num : (1:ℝ)<2); dsimp [C]; positivity
  refine ⟨16*K*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T hH hT hℓ
  change 1 ≤ Real.log (Real.log T) at hℓ
  intro p hp hc t ht
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := hT0.trans_le ht.1
  have hLt : Real.log T ≤ Real.log t := Real.log_le_log hT0 ht.1
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hLt0 := hL0.trans_le hLt
  have hℓt : 1 ≤ Real.log (Real.log t) := hℓ.trans (Real.log_le_log hL0 hLt)
  have hdouble : Real.log t ≤ 2*Real.log T := by
    apply (Real.log_le_log ht0 ht.2).trans
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hT0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hT]
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hℓu : Real.log (Real.log t) ≤ 2*Real.log (Real.log T) := by
    apply (Real.log_le_log hLt0 hdouble).trans
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hL0.ne']
    linarith
  have hscale : relativePrimeScale t p ≤ 8*relativePrimeScale T p := by
    unfold relativePrimeScale
    calc
      _ ≤ Real.sqrt p*(2*Real.log (Real.log T))^3/Real.log T :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hℓu 3) (Real.sqrt_nonneg _)) hL0 hLt
      _ = _ := by ring
  have hpc : (p:ℝ) ≤ (Real.log t)^2 := hc.trans (pow_le_pow_left₀ hL0.le hLt 2)
  have hr := primeBias_pos hp
  have hm : rationalLandauMain p 1 = primeBias p := by
    simpa only [pow_one,primeBias] using prime_axis_main (p := p) (r := 1) hp (by decide)
  have he := hbound t (hH.trans ht.1) p 1 (by decide) hp.one_lt
  simp only [Nat.cast_one,div_one,hm] at he
  have hr2 : 0 ≤ horizontalLogRate (2*t) := by
    unfold horizontalLogRate
    exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith only [hT,ht.1]))
  have hw := relative_weight_bound hp (hT.trans ht.1) hℓt hpc
  have hw' : horizontalLogRate t*(1+Real.log (p:ℝ))^2 ≤ (C*relativePrimeScale t p)*primeBias p := by
    apply le_trans _ ((div_le_iff₀ hr).mp hw)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have heq : ordinateSum t (Real.log p)+(t:ℂ)*(primeBias p:ℂ) =
      (t:ℂ)*(ordinateSum t (Real.log p)/(t:ℂ)+(primeBias p:ℂ)) := by field_simp
  rw [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht0.le]
  have hTscale := relativePrimeScale_nonneg (p := p) hL0.le (by linarith : 0 ≤ Real.log (Real.log T))
  calc
    _ ≤ t*(K*(horizontalLogRate t*(1+Real.log (p:ℝ))^2)) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using he) ht0.le
    _ ≤ (2*T)*(K*((C*(8*relativePrimeScale T p))*primeBias p)) := by
      apply mul_le_mul ht.2 _ (by unfold horizontalLogRate; positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact hw'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC.le) hr.le)
    _ = _ := by ring


end RiemannResearch.Analysis.DyadicSignedPairRemainder
