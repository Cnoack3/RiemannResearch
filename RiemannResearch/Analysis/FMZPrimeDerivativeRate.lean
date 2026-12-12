import RiemannResearch.Analysis.FMZReflectedCubeMass
import RiemannResearch.Analysis.FMZReflectedDyadicTail

/-!
# Inverse-log signed FMZ bound at one additional Sobolev derivative

The exact signed dual energy is O((log T)⁻²). This estimate includes every
ordinate with its multiplicity, and the same threshold works for all tests.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

private theorem derivative_outer {d h : ℕ} (hh : 1 ≤ h) (f : Mode d → ℝ)
    {A L c : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hc : 0 ≤ c) (hcut : L ≤ 2 * c * h)
    (hb : ∀ k, f k ≤ A * L ^ 4) (s : Finset (Mode d)) (hs : ∀ k ∈ s, (h : ℝ) < ‖k‖) :
    (∑ k ∈ s, f k / derivativeWeight k) ≤ A * (2 * c) ^ 4 * (2 * 5 ^ d) := by
  let r := (h : ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hh
  have hpow := pow_le_pow_left₀ hL hcut 4
  have he (k : Mode d) (hk : k ∈ s) :
      f k / derivativeWeight k ≤ (A * (2 * c) ^ 4 * r ^ 2) * (weight k)⁻¹ := by
    have h1 : (1 + ‖k‖) ^ 2 ≥ r ^ 2 := pow_le_pow_left₀ hr.le (by linarith only [hs k hk] : r ≤ 1 + ‖k‖) 2
    rw [derivativeWeight_eq]
    calc
      _ ≤ (A * ((2 * c) * r) ^ 4) / (weight k * (1 + ‖k‖) ^ 2) :=
        div_le_div_of_nonneg_right ((hb k).trans (mul_le_mul_of_nonneg_left hpow hA)) (by
          have := (weight_pos k).le; positivity)
      _ ≤ (A * ((2 * c) * r) ^ 4) / (weight k * r ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (weight_pos k) (pow_pos hr _))
          (mul_le_mul_of_nonneg_left h1 (weight_pos k).le)
      _ = _ := by rw [mul_pow]; field_simp [(weight_pos k).ne'] <;> ring
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum]
  have h := inverse_weight_sum_le hh s hs
  change ∑ k ∈ s, (weight k)⁻¹ ≤ 2 * (5 : ℝ) ^ d / r ^ 2 at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp <;> ring

/-- A scaled central cube estimate and the unconditional count bound imply
the full signed dual estimate at one extra derivative. -/
theorem prime_derivative_dual_of_scale {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (U loss : ℝ → ℝ) (hU : Tendsto U atTop atTop)
    (hscale : ∀ᶠ T : ℝ in atTop, 1 ≤ loss T ∧ loss T * U T = Real.log T)
    (hcube : ∃ c K : ℝ, 1 ≤ c ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℕ, 1 ≤ h →
      c * h ≤ U T →
      (∑ k ∈ latticeCube d h, (U T / loss T)^2 * ‖signedMode T (primeHom p k)‖^2) ≤
        K * ((h:ℝ)^d + (h:ℝ)^4 + (h:ℝ)^(d+6)/(U T)^2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑' k, ‖signedMode T (primeHom p k)‖^2 / derivativeWeight k) ≤ C/(U T / loss T)^2 := by
  classical
  obtain ⟨c, K, hc, hK, hcube⟩ := hcube
  obtain ⟨A, hA, hcnt⟩ := exists_normalized_ordinate_bound
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let D := (A + b) ^ 2 * (2 * c) ^ 4 * (2 * 5 ^ d)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨K * (3 + 5 * (2 : ℝ) ^ (d + 6)) + D, by positivity, ?_⟩
  filter_upwards [hcube, eventually_ge_atTop (9 : ℝ), hU.eventually_ge_atTop c, hscale]
    with T hcube hT hcL hfac
  let L := U T
  let g := loss T
  have hg : 1 ≤ g := hfac.1
  have hg0 := zero_lt_one.trans_le hg
  have hprod : Real.log T = g * L := hfac.2.symm
  have hL1 : 1 ≤ L := hc.trans hcL
  have hL := zero_lt_one.trans_le hL1
  have hc0 := zero_lt_one.trans_le hc
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near ((one_le_div hc0).2 hcL)
    (by norm_num : (1 : ℝ) < 2)
  let H := (2 : ℝ) ^ m
  have hmH : c * H ≤ L := by simpa [H, mul_comm] using (le_div_iff₀ hc0).1 hm
  have hH := one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)
  have hHL : H ≤ L := (le_mul_of_one_le_left (by positivity) hc).trans hmH
  have hcut : L ≤ 2 * c * H := by
    have := (div_lt_iff₀ hc0).1 hm'
    rw [pow_succ] at this
    dsimp only [H]; linarith
  let f := fun k : Mode d => (L / g) ^ 2 * ‖signedMode T (primeHom p k)‖ ^ 2
  have hf (k) : 0 ≤ f k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hglobal (k : Mode d) : f k ≤ (A + b) ^ 2 * L ^ 4 := by
    have hraw := hcnt T (primeHom p k) hT
    change ‖rawMode T (primeHom p k)‖ ≤ A * Real.log T at hraw
    rw [hprod] at hraw
    have hbase : 1 ≤ g * L := one_le_mul_of_one_le_of_one_le hg hL1
    have hz : ‖signedMode T (primeHom p k)‖ ≤ (A + b) * (g * L) := by
      refine (norm_signedMode_le_raw T _).trans ?_
      change _ + b ≤ _
      nlinarith only [hraw, le_mul_of_one_le_right hb hbase]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (sq_nonneg (L / g))).trans_eq ?_
    field_simp <;> ring
  apply Real.tsum_le_of_sum_le (fun k => div_nonneg (sq_nonneg _) (derivativeWeight_pos k).le)
  intro s
  apply (le_div_iff₀ (pow_pos (div_pos hL hg0) 2)).2
  let P := fun k : Mode d => ‖k‖ ≤ H
  have hlow := reflected_dyadic_head hd f hf hK.le hL1 m hHL (fun n hn => by
    have hpn := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hc' := (mul_le_mul_of_nonneg_left hpn hc0.le).trans hmH
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcube (2 ^ n)
      (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc'))
    (s.filter P) (fun k hk => (Finset.mem_filter.mp hk).2)
  have htail := derivative_outer (h := 2 ^ m) (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) f
    (sq_nonneg (A + b)) hL.le hc0.le (by simpa [H] using hcut) hglobal
    (s.filter (fun k => ¬P k)) (fun k hk => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (show H < ‖k‖ from lt_of_not_ge (Finset.mem_filter.mp hk).2))
  calc
    _ = ∑ k ∈ s, f k / derivativeWeight k := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; dsimp [f, L, g]; ring
    _ ≤ _ := by
      rw [← Finset.sum_filter_add_sum_filter_not s P]
      exact add_le_add hlow htail

theorem eventually_prime_derivative_dual {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑' k, ‖signedMode T (primeHom p k)‖ ^ 2 / derivativeWeight k) ≤ C / (Real.log T) ^ 2 := by
  have hc := eventually_prime_reflected_cube_mass p hp hinj hslope hD
  simpa only [div_one] using prime_derivative_dual_of_scale hd p Real.log (fun _ => 1)
    Real.tendsto_log_atTop (Eventually.of_forall (fun _ => ⟨le_rfl, one_mul _⟩))
    (by simpa only [div_one] using hc)

/-- Inverse-logarithmic decay uniformly over the one-extra-derivative unit
ball for distinct primes. The density hypothesis is explicit. -/
theorem eventually_prime_one_derivative_signed_rate {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * derivativeWeight k) →
      ‖signedError T (primeHom p) a‖ ≤
        C * Real.sqrt (∑' k, ‖a k‖ ^ 2 * derivativeWeight k) / Real.log T := by
  obtain ⟨K, hK, hdual⟩ := eventually_prime_derivative_dual hd p hp hinj hslope hD
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  filter_upwards [hdual, eventually_gt_atTop (1 : ℝ)] with T hdual hT a ha
  have hT0 := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  have hw (k : Mode d) : weight k ≤ derivativeWeight k := by
    rw [derivativeWeight_eq]
    exact le_mul_of_one_le_right (weight_pos k).le
      (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖))
  have hi : Summable (fun k : Mode d => (derivativeWeight k)⁻¹) := by
    apply (inverse_summable d).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (derivativeWeight_pos k).le)]
    exact inv_anti₀ (weight_pos k) (hw k)
  have hmass := summable_norm_mul_of_weighted_energy a (fun _ => 1) derivativeWeight
    derivativeWeight_pos ha (by simpa [one_div] using hi)
  rw [signedError_eq_tsum hT0 _ _ (by simpa using hmass)]
  refine (signed_row_bound _ _ _ derivativeWeight_pos ha
    (summable_signed_dual hT0 _ _ derivativeWeight_pos hi)).trans ?_
  have hs := Real.sqrt_le_sqrt hdual
  rw [Real.sqrt_div hK.le, Real.sqrt_sq hL.le] at hs
  exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.eventually_prime_one_derivative_signed_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_prime_one_derivative_signed_rate

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
