import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.Analysis.MontgomeryPrimeProbeSineKernel
import RiemannResearch.RH.MertensPrimeDiscrepancy

/-! # The centered logarithmic Fourier kernel of the primes

The weight is log p / p on primes. Removing the higher prime powers preserves
the sine limit, with a bound uniform in the evaluation point. The finite signed
difference and the distribution function of a sampled prime are kept explicit.
Mertens's first formula and the higher-power bound are supplied by the imports.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open RiemannResearch.RH

def centeredLogPhase (T h : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * h * (Real.log n / Real.log T - 1 / 2) : ℝ) : ℂ) * Complex.I)

/-- The arithmetic kernel, divided by log T. The weight vanishes at every nonprime. -/
def primeOnlyKernel (T h : ℝ) : ℂ :=
  ∑ n ∈ range (⌊T⌋₊ + 1), ((primeSquareWeight n / Real.log T : ℝ) : ℂ) * centeredLogPhase T h n

private theorem sum_pos_prefix {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A)
    (h0 : f 0 = 0) : ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ range (N + 1), f n := by
  apply Finset.sum_subset
  · intro n hn
    simp only [mem_Ioc, mem_range] at hn ⊢
    omega
  · intro n hn hnot
    simp only [mem_Ioc, mem_range] at hn hnot
    have : n = 0 := by omega
    simpa [this] using h0

private theorem centered_mangoldt_sum (T h : ℝ) :
    centeredPrimeProbeKernel T h 0 = ∑ n ∈ range (⌊T⌋₊ + 1),
      ((ArithmeticFunction.vonMangoldt n / n / Real.log T : ℝ) : ℂ) * centeredLogPhase T h n := by
  simp only [centeredPrimeProbeKernel, primeProbeKernel, primeFourierProbe, sub_zero, mul_sum]
  rw [← sum_pos_prefix ⌊T⌋₊ _ (by simp)]
  apply sum_congr rfl
  intro n _
  rw [centeredLogPhase, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem primeSquareWeight_le (n : ℕ) :
    primeSquareWeight n ≤ ArithmeticFunction.vonMangoldt n / n := by
  by_cases hp : n.Prime
  · simp [primeSquareWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeSquareWeight, hp,
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)]

private theorem prime_prefix_eq (T : ℝ) :
    primeReciprocalLogSum T = ∑ n ∈ range (⌊T⌋₊ + 1), primeSquareWeight n := by
  unfold primeReciprocalLogSum
  congr 1
  ext n
  simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
  omega

/-- The discarded reciprocal weights form a summable series over integer
indices. Its support consists of the proper prime powers. -/
theorem summable_removed_prime_power_weights :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / n - primeSquareWeight n) := by
  obtain ⟨B, _, hB⟩ := exists_nonprimeMangoldt_prefix_bound
  apply summable_of_sum_range_le (c := 3*B) (fun n => sub_nonneg.mpr (primeSquareWeight_le n))
  intro m
  have h := (hB (m+1) (by omega)).2
  rw [mangoldtReciprocalPrefix, prime_prefix_eq, Nat.floor_natCast, ← sum_sub_distrib] at h
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ m+1+1))
    (fun n _ _ => sub_nonneg.mpr (primeSquareWeight_le n))

/-- The entire discarded signed Fourier sum, including its phases. -/
theorem primeOnlyKernel_removed_powers (T h : ℝ) :
    centeredPrimeProbeKernel T h 0 - primeOnlyKernel T h =
      ∑ n ∈ range (⌊T⌋₊ + 1),
        (((ArithmeticFunction.vonMangoldt n / n - primeSquareWeight n) / Real.log T : ℝ) : ℂ) *
          centeredLogPhase T h n := by
  rw [centered_mangoldt_sum, primeOnlyKernel, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← sub_mul, sub_div, Complex.ofReal_sub]

theorem primeOnlyKernel_removed_norm {T : ℝ} (hT : 1 < T) (h : ℝ) :
    ‖centeredPrimeProbeKernel T h 0 - primeOnlyKernel T h‖ ≤
      (mangoldtReciprocalPrefix ⌊T⌋₊ - primeReciprocalLogSum T) / Real.log T := by
  rw [primeOnlyKernel_removed_powers, prime_prefix_eq, mangoldtReciprocalPrefix,
    ← sum_sub_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, centeredLogPhase, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (primeSquareWeight_le n))
      (Real.log_pos hT).le)]

/-- A single constant works for all heights T > 1 and all unfolded separations. -/
theorem exists_primeOnlyKernel_sine_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → ∀ h : ℝ,
      ‖primeOnlyKernel T h - (Real.sinc (Real.pi*h) : ℂ)‖ ≤
        C * (1 + |h|) / Real.log T := by
  obtain ⟨B, hB, hpower⟩ := exists_nonprimeMangoldt_prefix_bound
  let L := Real.log 4 + 4
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨3*B + L*(1+2*Real.pi), by positivity, ?_⟩
  intro T hT h
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr hT.le
  have hp := (hpower ⌊T⌋₊ (by omega)).2
  have hprefix : primeReciprocalLogSum (⌊T⌋₊ : ℕ) = primeReciprocalLogSum T := by
    simp only [primeReciprocalLogSum, Nat.floor_natCast]
  rw [hprefix] at hp
  have hn := primeOnlyKernel_removed_norm hT h
  rw [norm_sub_rev] at hn
  have hs := centeredPrimeProbeKernel_error hT h 0
  simp only [sub_zero] at hs
  calc
    _ ≤ ‖primeOnlyKernel T h - centeredPrimeProbeKernel T h 0‖ +
        ‖centeredPrimeProbeKernel T h 0 - (Real.sinc (Real.pi*h) : ℂ)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (primeOnlyKernel T h)
          (centeredPrimeProbeKernel T h 0) (Real.sinc (Real.pi*h) : ℂ)
    _ ≤ (3*B)/Real.log T + L/Real.log T * (1+2*Real.pi*|h|) :=
      add_le_add (hn.trans (div_le_div_of_nonneg_right hp (Real.log_pos hT).le)) hs
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (Real.log_pos hT).le
      nlinarith [mul_nonneg hB (abs_nonneg h), mul_nonneg hL.le (abs_nonneg h),
        mul_nonneg hL.le Real.pi_pos.le]

theorem primeOnlyKernel_tendsto (h : ℝ) :
    Tendsto (fun T => primeOnlyKernel T h) atTop (𝓝 (Real.sinc (Real.pi*h) : ℂ)) := by
  obtain ⟨C, _, hC⟩ := exists_primeOnlyKernel_sine_bound
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (a := fun T : ℝ => C*(1+|h|)/Real.log T)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT using hC T hT h
  · exact Real.tendsto_log_atTop.const_div_atTop _

/-- The diagonal records the actual total prime mass at finite height. -/
theorem primeOnlyKernel_zero (T : ℝ) :
    primeOnlyKernel T 0 = ((primeReciprocalLogSum T / Real.log T : ℝ) : ℂ) := by
  simp only [primeOnlyKernel, centeredLogPhase, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, prime_prefix_eq, sum_div, Complex.ofReal_sum]

/-- Characteristic function in the convention exp(2πihx), with the exact total
prime mass in the denominator. -/
theorem normalized_primeOnly_characteristic_tendsto (h : ℝ) :
    Tendsto (fun T : ℝ => primeOnlyKernel T h / primeOnlyKernel T 0) atTop
      (𝓝 (Real.sinc (Real.pi*h) : ℂ)) := by
  have hmass : Tendsto (fun T : ℝ => primeOnlyKernel T 0) atTop (𝓝 1) := by
    simpa using primeOnlyKernel_tendsto 0
  simpa only [Pi.div_def, div_one] using (primeOnlyKernel_tendsto h).div hmass one_ne_zero

/-- In the stated sampling law, the exact event log p / log T ≤ v has
unnormalized mass equal to the weighted prefix at T^v. -/
theorem primeOnly_cdf_event {T v : ℝ} (hT : 1 < T) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∑ n ∈ (range (⌊T⌋₊+1)).filter (fun n : ℕ => Real.log n / Real.log T ≤ v),
        primeSquareWeight n) = primeReciprocalLogSum (T^v) := by
  rw [prime_prefix_eq]
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hvT : T^v ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT.le hv.2
  have hpow : 0 < T^v := Real.rpow_pos_of_pos hT0 _
  have hf : (range (⌊T⌋₊+1)).filter (fun n : ℕ => Real.log n / Real.log T ≤ v) =
      range (⌊T^v⌋₊+1) := by
    ext n
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    by_cases hn : n=0
    · subst n
      simp [hv.1]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have he : Real.log n / Real.log T ≤ v ↔ n ≤ ⌊T^v⌋₊ := by
      rw [div_le_iff₀ (Real.log_pos hT), ← Real.log_rpow hT0,
        Real.log_le_log_iff hn0 hpow, Nat.le_floor_iff hpow.le]
    rw [he, and_iff_right_of_imp (fun h => h.trans (Nat.floor_le_floor hvT))]
  rw [hf]

/-- The normalized CDF on the unit interval of the prime sampled with weights log p / p. -/
theorem primeOnly_unfolded_cdf {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun T : ℝ => primeReciprocalLogSum (T^v) / primeReciprocalLogSum T)
      atTop (𝓝 v) := by
  obtain ⟨B, _, hB⟩ := exists_primeSquareDiscrepancy_bound
  have scaled (a : ℝ) (ha : 0 ≤ a) :
      Tendsto (fun T : ℝ => primeReciprocalLogSum (T^a) / Real.log T) atTop (𝓝 a) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm' (a := fun T : ℝ => B / Real.log T)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have h := hB (T^a) (Real.one_le_rpow hT.le ha)
      rw [primeSquareDiscrepancy, Real.log_rpow (zero_lt_one.trans hT)] at h
      rw [Real.norm_eq_abs, div_sub' (Real.log_pos hT).ne', abs_div,
        abs_of_pos (Real.log_pos hT)]
      simpa only [mul_comm a (Real.log T)] using div_le_div_of_nonneg_right h (Real.log_pos hT).le
    · exact Real.tendsto_log_atTop.const_div_atTop _
  have hone := scaled 1 zero_le_one
  simp only [Real.rpow_one] at hone
  have ratio := (scaled v hv.1).div hone one_ne_zero
  rw [div_one] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact div_div_div_cancel_right₀ (Real.log_pos hT).ne' _ _

theorem primeOnlyKernel_det_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Tendsto (fun T => Matrix.det (fun i j => primeOnlyKernel T (x i - x j))) atTop
      (𝓝 (Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)))) := by
  have he := tendsto_pi_nhds.mpr (fun i : ι => tendsto_pi_nhds.mpr
    (fun j : ι => primeOnlyKernel_tendsto (x i-x j)))
  exact (continuous_id.matrix_det.tendsto _).comp he

theorem primeOnlyKernel_two_point (h : ℝ) :
    Tendsto (fun T => Matrix.det (fun i j : Fin 2 =>
      primeOnlyKernel T (![0,h] i - ![0,h] j))) atTop
      (𝓝 (1 - (Real.sinc (Real.pi*h) : ℂ)^2)) := by
  have e : Matrix.det (fun i j : Fin 2 =>
      (Real.sinc (Real.pi*(![0,h] i - ![0,h] j)) : ℂ)) = 1 - (Real.sinc (Real.pi*h) : ℂ)^2 := by
    change (Matrix.of (fun i j : Fin 2 => (Real.sinc (Real.pi*(![0,h] i - ![0,h] j)) : ℂ))).det = _
    rw [Matrix.det_fin_two]
    simp [pow_two]
  simpa only [e] using primeOnlyKernel_det_tendsto (![0,h] : Fin 2 → ℝ)

#print axioms exists_primeOnlyKernel_sine_bound
#print axioms primeOnly_unfolded_cdf
#print axioms primeOnlyKernel_two_point

end RiemannResearch.Analysis.MontgomeryPrimeTrace
