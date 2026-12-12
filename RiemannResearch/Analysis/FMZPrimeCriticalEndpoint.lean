import RiemannResearch.Analysis.ActualRationalFMZDomination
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
    {slope : ℝ} (hslope : 0 < slope) (hDensity : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ m → m < n → Real.log (n : ℝ) ≤ Real.log T / 8 →
      let v := Real.log ((n : ℝ) / (m : ℝ))
      ‖ordinateSum T v / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
        K * ((1 + v ^ 2) / Real.log T) := by
  let b := slope / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbs : b < slope := by dsimp [b]; linarith
  obtain ⟨C, H, hC, _, hd⟩ := hDensity
  obtain ⟨A, hA, hLand⟩ := eventually_rational_ordinate_band_width
    (θ := 5 / 16) (by norm_num) 1
  obtain ⟨N, hN, hcount⟩ := exists_normalized_ordinate_bound
  let D := 2 * C / (slope ^ 2 - b ^ 2)
  have hdiff : 0 < slope ^ 2 - b ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hbs) (add_pos hslope hb)]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := max (A + D) ((N + 1) * (b⁻¹) ^ 2)
  have hK : 0 < K := (add_pos_of_pos_of_nonneg hA hD).trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hLand, eventually_ge_atTop H, eventually_ge_atTop (9 : ℝ)]
    with T hl hH hT
  intro n m hm hmn hn v
  have hL := Real.log_pos (show 1 < T by linarith)
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < v ∧ v ≤ Real.log n ∧ _ at hu
  rw [← mul_div_assoc]
  by_cases hs : v ≤ b * Real.log T
  · have hw : Real.log n + 3 * v / 2 ≤ 5 / 16 * Real.log T := by linarith only [hn, hu.2.1]
    have he := hl n m hm hmn hw C slope b hC (hd T hH) hb.le hbs
      (by rw [abs_of_pos hu.1]; exact hs)
    rw [pow_one, ← add_div] at he
    apply he.trans
    apply div_le_div_of_nonneg_right _ hL.le
    change D * v ^ 2 + A ≤ K * (1 + v ^ 2)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show A + D ≤ K from le_max_left _ _) (show 0 ≤ 1 + v ^ 2 by positivity))
    linarith only [hD, mul_nonneg hA.le (sq_nonneg v)]
  · have hmain : ‖(rationalLandauMain n m : ℂ)‖ ≤ Real.log n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rationalLandauMain_nonneg n m)]
      exact rationalLandauMain_le_log hm hmn
    have hsq := pow_le_pow_left₀ hL.le (rational_band_complement hb hs) 2
    apply (norm_add_le _ _).trans
    apply (add_le_add (hcount T v hT) hmain).trans
    apply (le_div_iff₀ hL).mpr
    have hN1 : 0 ≤ N + 1 := by positivity
    have hK' : (N + 1) * (b⁻¹) ^ 2 ≤ K := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left hsq hN1,
      mul_le_mul_of_nonneg_right (show Real.log n ≤ Real.log T by linarith) hL.le,
      mul_le_mul_of_nonneg_right hK' (sq_nonneg v), hK]

/-- Uniform bound in both orientations, including the exactly centered diagonal. -/
private theorem rational_remainder_bands {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      let z := centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m
      let v := Real.log ((n : ℝ) / m)
      (Real.log n ≤ Real.log T / 8 → Real.log m ≤ Real.log T / 8 →
        ‖z‖ ≤ K * ((1 + v ^ 2) / Real.log T)) ∧ ‖z‖ ≤ K * Real.log T := by
  obtain ⟨B,hB,hband⟩ := eventually_rational_ordinate_linear_band hslope hD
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

/-- Every frequency has a rational representation whose numerator and
denominator satisfy the same height bound, including the zero frequency. -/
theorem exists_prime_rational_representation {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, 0 < p i) (k : Fin d → ℤ) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      angularFrequency (fun i => Real.log (p i : ℝ) / (2*Real.pi)) k =
        Real.log ((n : ℝ)/m) ∧
      Real.log (n : ℝ) ≤ (∑ i, Real.log (p i : ℝ)) * ‖k‖ ∧
      Real.log (m : ℝ) ≤ (∑ i, Real.log (p i : ℝ)) * ‖k‖ :=
  ⟨numerator p k, numerator p (-k), numerator_pos p hp k, numerator_pos p hp (-k),
    prime_angular_eq_log_ratio p hp k, log_numerator_le p hp k,
    by simpa only [norm_neg] using log_numerator_le p hp (-k)⟩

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

theorem mainMode_rational {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    : mainMode (Real.log ((n:ℝ)/m)) = rationalFMZMain n m := by
  apply tendsto_nhds_unique (ordinateMode_limit _)
  simp_rw [ordinateMode_rational _ hn hm]
  exact tendsto_centeredRationalOrdinate_div hn hm

/-- The signed angular frequency grows at most linearly in the lattice radius. -/
theorem prime_frequency_bound {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {M : ℝ} (hheight : (∑ i, Real.log (p i : ℝ)) ≤ M) (k : Fin d → ℤ) :
    |angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k| ≤ M * ‖k‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlog (i : Fin d) : 0 ≤ Real.log (p i : ℝ) := Real.log_nonneg (by exact_mod_cast hp i)
  have hc : (2 * Real.pi) * (∑ i, |Real.log (p i : ℝ) / (2 * Real.pi)|) =
      ∑ i, Real.log (p i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonneg (div_nonneg (hlog i) hpi.le)]
    field_simp [hpi.ne']
  have h := angularFrequency_bound (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_right hheight (norm_nonneg _))

/-- The unconditional rational contour and horizontal comparison provide a
global quadratic mode bound with a squared log-log loss. -/
theorem eventually_prime_mode_loglog {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Fin d → ℤ,
      let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
      ‖ordinateMode T v - mainMode v‖ ≤ K * horizontalLogRate T * (1 + ‖k‖) ^ 2 := by
  let M := ∑ i, Real.log (p i : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => Real.log_nonneg (by exact_mod_cast hp i))
  obtain ⟨K, hK, hb⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨K * (1 + 2 * M) ^ 2, by positivity, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T ht hT k
  have hr : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) (Real.log_pos hT).le
  let n := numerator p k
  let m := numerator p (-k)
  have hn : 0 < n := numerator_pos p hp k
  have hm : 0 < m := numerator_pos p hp (-k)
  have hw : rationalModeWeight n m ≤ (1 + 2 * M) * (1 + ‖k‖) := by
    rw [rationalModeWeight, abs_of_nonneg (add_nonneg
      (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg (by exact_mod_cast hm)))]
    have h1 := log_numerator_le p hp k
    have h2 := log_numerator_le p hp (-k)
    rw [norm_neg] at h2
    change Real.log (n : ℝ) ≤ M * ‖k‖ at h1
    change Real.log (m : ℝ) ≤ M * ‖k‖ at h2
    linarith [norm_nonneg k]
  dsimp only
  rw [prime_angular_eq_log_ratio p hp, ordinateMode_rational _ hn hm, mainMode_rational hn hm]
  refine (ht n m hn hm).trans ?_
  calc
    _ ≤ (K * horizontalLogRate T) * ((1 + 2 * M) * (1 + ‖k‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold rationalModeWeight; positivity) hw 2)
        (mul_nonneg hK.le hr)
    _ = _ := by ring

/-- One height threshold and constant work for all lattice modes. The fine
estimate costs the square of the signed angular frequency inside the band. -/
theorem eventually_prime_critical_mode_bounds {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {M : ℝ} (hM : 0 < M) (hheight : (∑ i, Real.log (p i : ℝ)) ≤ M)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Fin d → ℤ,
      let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
      let L := Real.log T
      let z := ordinateMode T v - mainMode v
      (‖k‖ ≤ L / (8 * M) → ‖z‖ ≤ K * ((1 + v ^ 2) / L)) ∧ ‖z‖ ≤ K * L := by
  obtain ⟨K, hK, hbounds⟩ := rational_remainder_bands hslope hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbounds] with T hT
  let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi))
  let L := Real.log T
  let J := L / (8 * M)
  let z := fun k => ordinateMode T (v k)
  let b := fun k => mainMode (v k)
  have hlo (k : Fin d → ℤ) : Real.log (numerator p k:ℝ) ≤ M * ‖k‖ :=
    (log_numerator_le p hp k).trans (mul_le_mul_of_nonneg_right hheight (norm_nonneg _))
  intro k
  have h := hT (numerator p k) (numerator p (-k)) (numerator_pos p hp k) (numerator_pos p hp (-k))
  change (‖k‖ ≤ J → ‖z k - b k‖ ≤ K * ((1 + (v k)^2) / L)) ∧ ‖z k - b k‖ ≤ K*L
  dsimp only [z,b,v]
  rw [prime_angular_eq_log_ratio p hp, ordinateMode_rational _ (numerator_pos p hp k)
    (numerator_pos p hp (-k)), mainMode_rational (numerator_pos p hp k) (numerator_pos p hp (-k))]
  refine ⟨fun hk => h.1 ?_ ?_, h.2⟩
  all_goals
    have hr := (le_div_iff₀ (show 0 < 8*M by positivity)).mp hk
  · change Real.log (numerator p k:ℝ) ≤ L/8
    nlinarith only [hr, hlo k]
  · change Real.log (numerator p (-k):ℝ) ≤ L/8
    have h' := hlo (-k)
    rw [norm_neg] at h'
    nlinarith only [hr,h']

/-- Beyond the linear band the count estimate is dominated by the same
global radial quadratic weight, with a constant depending on the bases. -/
theorem eventually_prime_mode_inv_log {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Fin d → ℤ,
      let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
      ‖ordinateMode T v - mainMode v‖ ≤ (K / Real.log T) * (1 + ‖k‖) ^ 2 := by
  let M := 1 + ∑ i, Real.log (p i : ℝ)
  have hm : 0 ≤ ∑ i, Real.log (p i : ℝ) :=
    Finset.sum_nonneg (fun i _ => Real.log_nonneg (by exact_mod_cast hp i))
  have hM : 0 < M := by dsimp [M]; linarith
  have hmM : (∑ i, Real.log (p i : ℝ)) ≤ M := by dsimp [M]; linarith
  obtain ⟨K, hK, h⟩ := eventually_prime_critical_mode_bounds p hp hM hmM hslope hD
  let D := 1 + (8 * M) ^ 2
  have hD0 : 0 < D := by dsimp [D]; positivity
  refine ⟨K * D, mul_pos hK hD0, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht hT k
  let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hr := norm_nonneg k
  have hb := ht k
  change ‖ordinateMode T v - mainMode v‖ ≤ (K * D / L) * (1 + ‖k‖) ^ 2
  by_cases hk : ‖k‖ ≤ L / (8 * M)
  · refine (hb.1 hk).trans ?_
    have hv : v ^ 2 ≤ (M * ‖k‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) (prime_frequency_bound p hp hmM k) 2
    have h1 : 1 + v ^ 2 ≤ D * (1 + ‖k‖) ^ 2 := by
      dsimp [D]
      nlinarith only [hv, hr, sq_nonneg ‖k‖, sq_nonneg M, mul_nonneg (sq_nonneg M) hr,
        mul_nonneg (sq_nonneg M) (sq_nonneg ‖k‖)]
    calc
      _ ≤ K * (D * (1 + ‖k‖) ^ 2 / L) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hL.le) hK.le
      _ = _ := by ring
  · refine hb.2.trans ?_
    have hlo := (div_lt_iff₀ (show 0 < 8 * M by positivity)).mp (lt_of_not_ge hk)
    have h1 : L ^ 2 ≤ D * (1 + ‖k‖) ^ 2 := by
      have hh := pow_le_pow_left₀ hL.le hlo.le 2
      dsimp [D]
      nlinarith only [hh, hr, sq_nonneg ‖k‖, sq_nonneg M, mul_nonneg (sq_nonneg M) hr]
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hK.le]

/-- The signed finite-prime error retains the square of the actual frequency
on the head. The radius cutoff is strict on the tail. -/
theorem eventually_prime_critical_error_uniform {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {M : ℝ} (hM : 0 < M) (hheight : (∑ i, Real.log (p i:ℝ)) ≤ M)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : (Fin d → ℤ) → ℂ), (Summable fun k => ‖a k‖) →
      let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
      let L := Real.log T
      let J := L / (8*M)
      ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T:ℂ) -
          ∑' k, a k * mainMode (v k)‖ ≤
        K * ((∑' k, ‖a k‖)/L + (∑' k, if ‖k‖ ≤ J then ‖a k‖ * (v k)^2 else 0)/L +
          L * modeTail a (fun k => ‖k‖) J) := by
  classical
  obtain ⟨K, hK, hb⟩ := eventually_prime_critical_mode_bounds p hp hM hheight hslope hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hpair hT1 a ha
  let v := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi))
  let L := Real.log T
  let J := L / (8 * M)
  let z := fun k => ordinateMode T (v k)
  let b := fun k => mainMode (v k)
  let f := fun k => if ‖k‖ ≤ J then ‖a k‖ * (v k)^2 else 0
  let t := fun k => if J < ‖k‖ then ‖a k‖ else 0
  have hL : 0 < L := Real.log_pos hT1
  have hfreq (k : Fin d → ℤ) : |v k| ≤ M * ‖k‖ := prime_frequency_bound p hp hheight k
  have hb : Summable (fun k => a k * b k) := by
    apply (ha.mul_right (1/(Real.pi*Real.exp 1))).of_norm_bounded
    intro k
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp only [b,v]
    rw [prime_angular_eq_log_ratio p hp, mainMode_rational (numerator_pos p hp k) (numerator_pos p hp (-k))]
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

/-- The signed finite-prime error retains the square of the actual frequency
on the head. The radius cutoff is strict on the tail. -/
theorem eventually_prime_critical_error {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (a : (Fin d → ℤ) → ℂ) (ha : Summable fun k => ‖a k‖)
    {M : ℝ} (hM : 0 < M) (hheight : (∑ i, Real.log (p i:ℝ)) ≤ M)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      let v := angularFrequency (fun i => Real.log (p i:ℝ)/(2*Real.pi))
      let L := Real.log T
      let J := L / (8*M)
      ‖ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T:ℂ) -
          ∑' k, a k * mainMode (v k)‖ ≤
        K * ((∑' k, ‖a k‖)/L + (∑' k, if ‖k‖ ≤ J then ‖a k‖ * (v k)^2 else 0)/L +
          L * modeTail a (fun k => ‖k‖) J) := by
  obtain ⟨K, hK, h⟩ := eventually_prime_critical_error_uniform p hp hM hheight hslope hD
  exact ⟨K, hK, h.mono (fun _ hT => hT a ha)⟩

/-- The signed prime-vector law at bare critical energy. Only the stated positive-slope
one-log density estimate occurs as an analytic input. The result also applies
to repeated or composite positive integer bases, with orbit Haar centering. -/
theorem primeVector_critical_limit {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (a : (Fin d → ℤ) → ℂ) (hE : Summable (FMZCriticalSobolev.energy a))
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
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
  have hfreq (k : Fin d → ℤ) : |v k| ≤ M * ‖k‖ := prime_frequency_bound p hp hMsum k
  have ha := FMZCriticalSobolev.summable_norm_of_energy hE
  have ht := FMZCriticalSobolev.tendsto_radius_mul_tail hE
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 8*M)
  obtain ⟨K,hK,herror⟩ := eventually_prime_critical_error p hp a ha hM hMsum hslope hD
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
