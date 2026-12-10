import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.ActualPrimeTorusFMZWeakTail

/-!
# Critical Sobolev tests on a finite prime torus

The rational contour controls the signed remainder in the linear frequency band.
The one-log Selberg density estimate is explicit throughout. The finite-prime
specialization uses Ford–Meng–Zaharescu's normalization (arXiv:1511.06814).
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

/-- On positive rational modes the horizontal comparison and the rational
Landau remainder together cost one power of the logarithmic height. -/
theorem eventually_rational_ordinate_linear_band
    (hDensity : UniformSelbergDensity (1 / 4)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ m → m < n → Real.log (n : ℝ) ≤ Real.log T / 8 →
      let v := Real.log ((n : ℝ) / (m : ℝ))
      ‖ordinateSum T v / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
        K * ((1 + v ^ 2) / Real.log T) := by
  obtain ⟨A, hA, hLand⟩ := eventually_rational_landau_error_le_inv_log
  obtain ⟨D, hD, hTransfer⟩ := eventually_ordinate_landau_error_of_uniform_density_width
    (1 / 4) (1 / 8) (by norm_num) (by norm_num) hDensity
  refine ⟨A + D, add_pos_of_pos_of_nonneg hA hD, ?_⟩
  filter_upwards [hLand, hTransfer, eventually_gt_atTop (1 : ℝ)] with T hQT hZT hT
  intro n m hm hmn hn
  let v := Real.log ((n : ℝ) / (m : ℝ))
  let b := rationalLandauMain n m
  have hL := Real.log_pos hT
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hT).ne'
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) < n := by exact_mod_cast hmn
  have hmp := zero_lt_one.trans_le hmR
  have hvEq : v = Real.log (n : ℝ) - Real.log (m : ℝ) :=
    Real.log_div (hmp.trans hmnR).ne' hmp.ne'
  have hv : 0 ≤ v := by
    rw [hvEq]
    exact sub_nonneg.mpr (Real.log_le_log hmp hmnR.le)
  have hband : |v| ≤ (1 / 8 : ℝ) * Real.log T := by
    rw [abs_of_nonneg hv, hvEq]
    linarith [Real.log_nonneg hmR]
  change ‖ordinateSum T v / (T : ℂ) + (b : ℂ)‖ ≤
    (A + D) * ((1 + v ^ 2) / Real.log T)
  calc
    _ = ‖(ordinateSum T v - landauSum T v) / (T : ℂ) +
        (landauSum T v + ((T * b : ℝ) : ℂ)) / (T : ℂ)‖ := by
      congr 1
      push_cast
      field_simp [hTc] <;> ring
    _ ≤ ‖(ordinateSum T v - landauSum T v) / (T : ℂ)‖ +
        ‖(landauSum T v + ((T * b : ℝ) : ℂ)) / (T : ℂ)‖ := norm_add_le _ _
    _ ≤ D * v ^ 2 / Real.log T + A / Real.log T :=
      add_le_add (hZT v hband) (hQT n m hm hmn hn)
    _ = (D * v ^ 2 + A) / Real.log T := (add_div ..).symm
    _ ≤ ((A + D) * (1 + v ^ 2)) / Real.log T :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hA.le (sq_nonneg v)]) hL.le
    _ = _ := mul_div_assoc ..


/-- Uniform bound in both orientations, including the exactly centered diagonal. -/
private theorem rational_remainder_bands (hD : UniformSelbergDensity (1 / 4)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      let z := centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m
      let v := Real.log ((n : ℝ) / m)
      (Real.log n ≤ Real.log T / 8 → Real.log m ≤ Real.log T / 8 →
        ‖z‖ ≤ K * ((1 + v ^ 2) / Real.log T)) ∧ ‖z‖ ≤ K * Real.log T := by
  obtain ⟨B,hB,hband⟩ := eventually_rational_ordinate_linear_band hD
  obtain ⟨A,hA,hraw⟩ := eventually_centeredRationalOrdinate_fractional
  let K := max B A
  refine ⟨K,hB.trans_le (le_max_left ..),?_⟩
  filter_upwards [hband,hraw,eventually_gt_atTop (1:ℝ)] with T hb hr hT
  intro n m hn hm
  dsimp only
  have hL := Real.log_pos hT
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · intro hnL hmL
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left B A) (by positivity))
    rcases lt_trichotomy m n with h | h | h
    · simpa [centeredRationalOrdinate, rationalFMZMain, h, h.ne'] using hb n m hm h hnL
    · subst n
      simp [centeredRationalOrdinate, rationalFMZMain, hm0.ne'] <;> positivity
    · have hv : Real.log ((n:ℝ)/m) = -Real.log ((m:ℝ)/n) := by
        rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
      have he : centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m =
          star (ordinateSum T (Real.log ((m:ℝ)/n)) / (T:ℂ) + (rationalLandauMain m n:ℂ)) := by
        simp [centeredRationalOrdinate, rationalFMZMain, not_lt_of_gt h, h, h.ne, hv,
          ordinateSum_neg]
      rw [he, norm_star, hv, neg_sq]
      exact hb m n hn h hmL
  · calc
      _ ≤ A * Real.log T := by
        simpa [fmzWienerRate, Real.rpow_neg_one] using hr 0 (by norm_num) (by norm_num) n m hn hm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right B A) hL.le

/-- Products of integer powers of fixed positive integers give an integer
numerator and denominator with exponentially bounded height. -/
private def numerator {d : ℕ} (p : Fin d → ℕ) (k : Fin d → ℤ) : ℕ :=
  ∏ i, p i ^ (k i).toNat

private theorem numerator_pos {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (k : Fin d → ℤ) : 0 < numerator p k :=
  Finset.prod_pos fun i _ => pow_pos (hp i) _

private theorem log_numerator {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (k : Fin d → ℤ) : Real.log (numerator p k : ℝ) = ∑ i, ((k i).toNat:ℝ) * Real.log (p i) := by
  unfold numerator
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hp i).ne'))]
  simp only [Real.log_pow]

private theorem log_numerator_le {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (k : Fin d → ℤ) : Real.log (numerator p k : ℝ) ≤ (∑ i, Real.log (p i : ℝ)) * ‖k‖ := by
  have hlog (i) : 0 ≤ Real.log (p i : ℝ) := Real.log_nonneg (by exact_mod_cast hp i)
  rw [log_numerator p hp k, mul_comm (∑ i, Real.log (p i : ℝ))]
  apply le_trans _ (ActualPrimeTorusFMZ.weighted_logheight_le_norm _ hlog k)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (hlog i)
  by_cases h : 0 ≤ k i
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    exact_mod_cast (Int.toNat_of_nonneg h).le
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    exact abs_nonneg _

private theorem prime_angular_eq_log_ratio {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (k : Fin d → ℤ) : angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi)) k =
      Real.log ((numerator p k : ℝ) / numerator p (-k)) := by
  have hn (j : Fin d → ℤ) : (numerator p j : ℝ) ≠ 0 := by exact_mod_cast (numerator_pos p hp j).ne'
  rw [Real.log_div (hn k) (hn (-k)), log_numerator p hp k, log_numerator p hp (-k),
    ← Finset.sum_sub_distrib, angularFrequency, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ((k i).toNat : ℝ) - ((-k i).toNat : ℝ) = (k i:ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg (k i)
  simp only [Pi.neg_apply]
  rw [← sub_mul,h]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem log_ratio_zero_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Real.log ((n:ℝ)/m) = 0 ↔ n = m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · intro h
    have he := Real.eq_one_of_pos_of_log_eq_zero (div_pos hn' hm') h
    exact_mod_cast (div_eq_one_iff_eq hm'.ne').mp he
  · intro h
    subst n
    simp [hm'.ne']

private theorem ordinateMode_rational (T : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ordinateMode T (Real.log ((n:ℝ)/m)) = centeredRationalOrdinate T n m / (T:ℂ) := by
  simp only [ordinateMode_eq, centeredRationalOrdinate, log_ratio_zero_iff hn hm]

private theorem mainMode_rational {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hD : UniformSelbergDensity (1/4)) :
    mainMode (Real.log ((n:ℝ)/m)) = rationalFMZMain n m := by
  apply tendsto_nhds_unique (ordinateMode_limit _ hD)
  simp_rw [ordinateMode_rational _ hn hm]
  exact tendsto_centeredRationalOrdinate_div_of_uniformSelberg hn hm hD

/-- The signed finite-prime error retains the square of the actual frequency
on the head. The radius cutoff is strict on the tail. -/
theorem eventually_prime_critical_error {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (a : (Fin d → ℤ) → ℂ) (ha : Summable fun k => ‖a k‖)
    {M : ℝ} (hM : 0 < M) (hheight : (∑ i, Real.log (p i:ℝ)) ≤ M)
    (hD : UniformSelbergDensity (1 / 4)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
      let L := Real.log T
      let J := L / (8*M)
      ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T:ℂ) -
          ∑' k, a k * mainMode (v k)‖ ≤
        K * ((∑' k, ‖a k‖)/L + (∑' k, if ‖k‖ ≤ J then ‖a k‖ * (v k)^2 else 0)/L +
          L * modeTail a (fun k => ‖k‖) J) := by
  classical
  obtain ⟨K,hK,hbounds⟩ := rational_remainder_bands hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hbounds,eventually_gt_atTop (1:ℝ)] with T hT hT1
  let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
  let L := Real.log T
  let J := L/(8*M)
  let z := fun k => ordinateMode T (v k)
  let b := fun k => mainMode (v k)
  let f := fun k => if ‖k‖ ≤ J then ‖a k‖ * (v k)^2 else 0
  let t := fun k => if J < ‖k‖ then ‖a k‖ else 0
  have hL : 0 < L := Real.log_pos hT1
  have hlo (k : Fin d → ℤ) : Real.log (numerator p k:ℝ) ≤ M * ‖k‖ :=
    (log_numerator_le p hp k).trans (mul_le_mul_of_nonneg_right hheight (norm_nonneg _))
  have hln (k : Fin d → ℤ) : 0 ≤ Real.log (numerator p k:ℝ) :=
    Real.log_nonneg (by exact_mod_cast numerator_pos p hp k)
  have hfreq (k : Fin d → ℤ) : |v k| ≤ M * ‖k‖ := by
    have hn (j : Fin d → ℤ) : (numerator p j:ℝ) ≠ 0 := by exact_mod_cast (numerator_pos p hp j).ne'
    have hneg := hlo (-k)
    rw [norm_neg] at hneg
    dsimp only [v]
    rw [prime_angular_eq_log_ratio p hp, Real.log_div (hn k) (hn (-k))]
    exact abs_le.mpr ⟨by linarith [hln k], by linarith [hlo k,hln (-k)]⟩
  have hpair (k : Fin d → ℤ) : (‖k‖ ≤ J → ‖z k-b k‖ ≤ K*((1+(v k)^2)/L)) ∧
      ‖z k-b k‖ ≤ K*L := by
    have h := hT (numerator p k) (numerator p (-k)) (numerator_pos p hp k) (numerator_pos p hp (-k))
    dsimp only [z,b,v]
    rw [prime_angular_eq_log_ratio p hp, ordinateMode_rational _ (numerator_pos p hp k)
      (numerator_pos p hp (-k)), mainMode_rational (numerator_pos p hp k) (numerator_pos p hp (-k)) hD]
    refine ⟨fun hk => h.1 ?_ ?_, h.2⟩
    all_goals
      have hr := (le_div_iff₀ (show 0 < 8*M by positivity)).mp hk
    · change Real.log (numerator p k:ℝ) ≤ L/8
      nlinarith only [hr, hlo k]
    · change Real.log (numerator p (-k):ℝ) ≤ L/8
      have h' := hlo (-k)
      rw [norm_neg] at h'
      nlinarith only [hr,h']
  have hb : Summable (fun k => a k * b k) := by
    apply (ha.mul_right (1/(Real.pi*Real.exp 1))).of_norm_bounded
    intro k
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp only [b,v]
    rw [prime_angular_eq_log_ratio p hp, mainMode_rational (numerator_pos p hp k) (numerator_pos p hp (-k)) hD]
    exact rationalFMZMain_norm_le_exp_constant (numerator_pos p hp k) (numerator_pos p hp (-k))
  have he : Summable (fun k => a k * (z k-b k)) := by
    apply (ha.mul_right (K*L)).of_norm_bounded
    intro k; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpair k).2 (norm_nonneg _)
  have hz : Summable (fun k => a k * z k) := (he.add hb).congr (fun k => by ring)
  have hf : Summable f := by
    apply (ha.mul_right ((M*J)^2)).of_norm_bounded
    intro k
    by_cases hk : ‖k‖ ≤ J
    · have hu := (hfreq k).trans (mul_le_mul_of_nonneg_left hk hM.le)
      have hs := mul_self_le_mul_self (abs_nonneg _) hu
      have hs' : (v k)^2 ≤ (M*J)^2 := by simpa only [←sq, sq_abs] using hs
      simp only [f, if_pos hk, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hs' (norm_nonneg _)
    · simp only [f, if_neg hk, norm_zero]; positivity
  have ht : Summable t := modeTail_summable ha _ _
  change ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im)/(T:ℂ) - ∑' k, a k * b k‖ ≤ _
  rw [centeredOrbitTest_exchange a v ha]
  change ‖(∑' k, a k*z k) - ∑' k, a k*b k‖ ≤ _
  rw [←hz.tsum_sub hb]
  have H := ((ha.hasSum.mul_left (K/L)).add (hf.hasSum.mul_left (K/L))).add (ht.hasSum.mul_left (K*L))
  calc
    _ ≤ (K/L)*(∑' k, ‖a k‖) + (K/L)*(∑' k, f k) + (K*L)*(∑' k, t k) := by
      apply tsum_of_norm_bounded H
      intro k
      change ‖a k*z k-a k*b k‖ ≤ (K/L)*‖a k‖ + (K/L)*f k + (K*L)*t k
      rw [←mul_sub, norm_mul]
      by_cases hk : ‖k‖ ≤ J
      · simp only [f,t,if_pos hk,if_neg (not_lt_of_ge hk),mul_zero,add_zero]
        calc
          _ ≤ ‖a k‖*(K*((1+(v k)^2)/L)) := mul_le_mul_of_nonneg_left ((hpair k).1 hk) (norm_nonneg _)
          _ = _ := by ring
      · simp only [f,t,if_neg hk,if_pos (lt_of_not_ge hk),mul_zero,add_zero]
        have ht' := mul_le_mul_of_nonneg_left (hpair k).2 (norm_nonneg (a k))
        nlinarith only [ht', mul_nonneg (div_nonneg hK.le hL.le) (norm_nonneg (a k))]
    _ = _ := by dsimp only [f,t,L,J,v,modeTail]; ring

/-- The signed prime-vector law at bare critical energy. Only the quarter-slope
one-log density estimate occurs as an analytic input. The result also applies
to repeated or composite positive integer bases, with orbit Haar centering. -/
theorem primeVector_critical_limit {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (a : (Fin d → ℤ) → ℂ) (hE : Summable (FMZCriticalSobolev.energy a))
    (hD : UniformSelbergDensity (1/4)) :
    let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T:ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (v k))) := by
  classical
  let M := 1 + ∑ i, Real.log (p i:ℝ)
  let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
  let J := fun T : ℝ => Real.log T / (8*M)
  let cap := fun x : ℝ => ∑' k, ‖a k‖ * (min ‖k‖ x)^2
  have hlog (i) : 0 ≤ Real.log (p i:ℝ) := Real.log_nonneg (by exact_mod_cast hp i)
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hlog i)
  have hMsum : (∑ i, Real.log (p i:ℝ)) ≤ M := by dsimp only [M]; linarith
  have hfreq (k : Fin d → ℤ) : |v k| ≤ M*‖k‖ := by
    have hh : v k = ∑ i, (k i:ℝ)*Real.log (p i:ℝ) := by
      dsimp [v,angularFrequency]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i _; field_simp [Real.pi_ne_zero] <;> ring
    rw [hh]
    have hab := Finset.abs_sum_le_sum_abs (fun i => (k i:ℝ)*Real.log (p i:ℝ)) Finset.univ
    simp_rw [abs_mul, abs_of_nonneg (hlog _)] at hab
    have hw := ActualPrimeTorusFMZ.weighted_logheight_le_norm _ hlog k
    calc
      _ ≤ _ := hab.trans hw
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hMsum (norm_nonneg k)
  have ha := FMZCriticalSobolev.summable_norm_of_energy hE
  have ht := FMZCriticalSobolev.tendsto_radius_mul_tail hE
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 8*M)
  obtain ⟨K,hK,herror⟩ := eventually_prime_critical_error p hp a ha hM hMsum hD
  have hcap := (capped_second_weak_tail a (fun k => ‖k‖) ha norm_nonneg ht).comp hJ
  have htail := ht.comp hJ
  have h0 := Real.tendsto_log_atTop.const_div_atTop (∑' k, ‖a k‖)
  have hlim := ((h0.add (hcap.const_mul (M^2/(8*M)))).add (htail.const_mul (8*M))).const_mul K
  simp only [mul_zero,add_zero] at hlim
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm' _ hlim
  filter_upwards [herror,eventually_gt_atTop (1:ℝ)] with T he hT
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hJT : 0 < J T := div_pos hL (by positivity)
  have hc := capped_second_summable ha (w := fun k => ‖k‖) norm_nonneg hJT.le
  have hsum : (∑' k, if ‖k‖ ≤ J T then ‖a k‖*(v k)^2 else 0) ≤ M^2 * cap (J T) := by
    apply Real.tsum_le_of_sum_le (fun k => by split_ifs <;> positivity)
    intro s
    calc
      _ ≤ ∑ k ∈ s, M^2 * (‖a k‖*(min ‖k‖ (J T))^2) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hr : ‖k‖ ≤ J T
        · rw [if_pos hr, min_eq_left hr]
          have hs := mul_self_le_mul_self (abs_nonneg _) (hfreq k)
          have hs' : (v k)^2 ≤ M^2 * ‖k‖^2 := by simpa only [←sq,sq_abs,mul_pow] using hs
          nlinarith only [mul_le_mul_of_nonneg_left hs' (norm_nonneg (a k))]
        · rw [if_neg hr]; positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (hc.sum_le_tsum s fun _ _ => by positivity) (sq_nonneg _)
  change ‖_‖ ≤ K * ((∑' k, ‖a k‖)/L + M^2/(8*M)*(cap (J T)/(J T)) + 8*M*((J T)*modeTail a _ (J T)))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hcoef : M^2/(8*M)*(cap (J T)/(J T)) = M^2*cap (J T)/L := by
    dsimp only [J,L]; field_simp [hM.ne',hL.ne'] <;> ring
  have hJL : 8*M*(J T) = L := by
    dsimp only [J, L]
    field_simp [hM.ne'] <;> ring
  have htail' : 8*M*((J T)*modeTail a (fun k => ‖k‖) (J T)) =
      L*modeTail a (fun k => ‖k‖) (J T) := by rw [←mul_assoc, hJL]
  rw [hcoef,htail']
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hsum hL.le)) le_rfl

/-- Integer spacing for the signed logarithm, with the sharp elementary factor
one over the larger integer. -/
theorem rational_log_spacing {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    1 / max (n:ℝ) m ≤ |Real.log ((n:ℝ)/m)| := by
  have aux (a b : ℕ) (hab : a < b) (ha : 0 < a) :
      1/(b:ℝ) ≤ Real.log ((b:ℝ)/a) := by
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast ha.trans hab
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb' ha')
    rw [inv_div] at h
    have h' : 1/(b:ℝ) ≤ 1-(a:ℝ)/b := by
      apply (div_le_iff₀ hb').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hb'.ne']
      linarith
    exact h'.trans h
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right (by exact_mod_cast h.le)]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have he : Real.log ((n:ℝ)/m) = -Real.log ((m:ℝ)/n) := by
      rw [Real.log_div hn' hm',Real.log_div hm' hn']; ring
    rw [he, abs_neg]; exact (aux n m h hn).trans (le_abs_self _)
  · rw [max_eq_left (by exact_mod_cast h.le)]; exact (aux m n h hm).trans (le_abs_self _)

/-- Every active mode for fixed positive integer bases obeys the exponential
floor, even when the bases have integer relations. -/
theorem prime_angular_spacing {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (k : Fin d → ℤ) (hk : angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi)) k ≠ 0) :
    Real.exp (-((∑ i, Real.log (p i:ℝ))*‖k‖)) ≤
      |angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi)) k| := by
  rw [prime_angular_eq_log_ratio p hp] at hk ⊢
  have hne := mt ((log_ratio_zero_iff (numerator_pos p hp k) (numerator_pos p hp (-k))).2) hk
  have hmax : max (numerator p k:ℝ) (numerator p (-k):ℝ) ≤ Real.exp ((∑ i, Real.log (p i:ℝ))*‖k‖) := by
    apply max_le
    · have h' := Real.exp_le_exp.mpr (log_numerator_le p hp k)
      rwa [Real.exp_log (by exact_mod_cast numerator_pos p hp k)] at h'
    · have h' := Real.exp_le_exp.mpr (log_numerator_le p hp (-k))
      rwa [norm_neg, Real.exp_log (by exact_mod_cast numerator_pos p hp (-k))] at h'
  have hmax0 : 0 < max (numerator p k:ℝ) (numerator p (-k):ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast numerator_pos p hp k) (le_max_left ..)
  rw [Real.exp_neg,←one_div]
  exact (one_div_le_one_div_of_le hmax0 hmax).trans
    (rational_log_spacing (numerator_pos p hp k) (numerator_pos p hp (-k)) hne)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
