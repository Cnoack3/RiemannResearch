import RiemannResearch.Analysis.FMZPrimeCubeBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dimension-dependent signed FMZ rates for distinct prime bases

For d primes the critical signed norm has exponent d/(d+4). The squared
log-log loss is unconditional. A positive-slope one-log density estimate
removes that loss. The arithmetic main modes are included in the bounds.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def cubeConstant (d : ℕ) : ℝ := 130 * latticeConstant d +
  Real.sqrt (2 ^ (d + 2) * cubeBlockConstant d * (2 * 5 ^ d))

theorem cubeConstant_pos (d : ℕ) : 0 < cubeConstant d := by
  unfold cubeConstant latticeConstant
  positivity

/-- The scaled signed square tail only needs the pointwise comparison in
the central cube. It is uniform over all translated high-frequency tails. -/
theorem signed_cube_tail_local {d h : ℕ} (hh : 1 ≤ h) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {T E V : ℝ} (hT : 0 < T)
    (hE : 0 ≤ E) (hV : 0 ≤ V)
    (herr : ∀ k, ‖k‖ ≤ 4 * (h : ℝ) → ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ (d + 2))
    (hbias : (1 / (Real.pi * Real.exp 1)) ^ 2 ≤ V ^ 2 * (h : ℝ) ^ d)
    (hscale : E * h ≤ V) :
    ∀ s : Finset (Mode d), (∀ k ∈ s, 2 * (h : ℝ) < ‖k‖) →
      (∑ k ∈ s, ‖signedMode T (primeHom p k)‖ ^ 2 / weight k) ≤
        (2 ^ (d + 2) * cubeBlockConstant d * (2 * 5 ^ d)) * V ^ 2 := by
  let r := (h : ℝ)
  let D : ℝ := 2 ^ (d + 2) * cubeBlockConstant d * (2 * 5 ^ d)
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hblock := prime_signed_cube_block_local hh p hp hinj hT hE hV herr hcount hbias hscale
  have hcard : 0 < ((latticeCube d h).card : ℝ) := by rw [latticeCube_card]; positivity
  intro s hs
  change (∑ k ∈ s, ‖signedMode T (primeHom p k)‖ ^ 2 / weight k) ≤ D * V ^ 2
  apply (mul_le_mul_iff_right₀ hcard).mp
  refine (finite_lattice_block_tail hh (latticeCube d h) (fun _ hk => norm_le_of_mem_latticeCube hk)
    (fun k => ‖signedMode T (primeHom p k)‖ ^ 2) (fun _ => sq_nonneg _) hblock s hs).trans_eq ?_
  change _ * (cubeBlockConstant d * V ^ 2 * r ^ 2 * _ * (2 * 5 ^ d / r ^ 2)) = _
  dsimp only [D]
  field_simp [hr.ne'] <;> ring

/-- Bare critical norm estimate with a freely chosen integer cutoff. -/
theorem signedError_le_cube_scale {d h : ℕ} (hh : 1 ≤ h) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {T E V : ℝ} (hT : 0 < T)
    (hE : 0 ≤ E) (hV : 0 ≤ V)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ (d + 2))
    (hbias : (1 / (Real.pi * Real.exp 1)) ^ 2 ≤ V ^ 2 * (h : ℝ) ^ d)
    (hscale : E * h ≤ V) (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ cubeConstant d * V * energyNorm a := by
  let r := (h : ℝ)
  let D : ℝ := 2 ^ (d + 2) * cubeBlockConstant d * (2 * 5 ^ d)
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have ht := signed_cube_tail_local hh p hp hinj hT hE hV (fun k _ => herr k) hcount hbias hscale
  have hs := signedError_le_head_tail hT (primeHom p) a ha (r := 2 * r)
    (by positivity) hE (fun k _ => herr k) ht
  refine hs.trans ?_
  have he1 : E ≤ E * r := le_mul_of_one_le_right hE hr1
  have hlo : 2 * (1 + 32 * (2 * r)) * E ≤ 130 * V := by linarith only [he1, hscale]
  have hD : 0 ≤ D := by
    dsimp only [D]
    have := cubeBlockConstant_nonneg d
    positivity
  change _ * (_ + Real.sqrt (D * V ^ 2)) ≤
    (130 * latticeConstant d + Real.sqrt D) * V * energyNorm a
  rw [Real.sqrt_mul hD, Real.sqrt_sq hV]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo
    (show 0 ≤ latticeConstant d from Real.sqrt_nonneg _))
    (show 0 ≤ energyNorm a from Real.sqrt_nonneg _)]

def cubeExponent (d : ℕ) : ℝ := (d : ℝ) / (d + 4)

theorem signedError_le_cube_height_parameter {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {T L A Q : ℝ} (hT : 0 < T) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hcount : ‖rawMode T 0‖ ≤ A * L)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ (Q / L) * (1 + ‖k‖) ^ 2)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ cubeConstant d *
      ((A + 1 / (Real.pi * Real.exp 1) + 2 * Q) / L ^ cubeExponent d) * energyNorm a := by
  let x := L ^ (1 / ((d : ℝ) + 4))
  let b := 1 / (Real.pi * Real.exp 1)
  let E := Q / L
  let V := (A + b + 2 * Q) / x ^ d
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := Real.one_le_rpow hL (by positivity)
  have hx0 := zero_lt_one.trans_le hx
  have hxd : x ^ d = L ^ cubeExponent d := by
    dsimp [x, cubeExponent]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hpL : x ^ (d + 4) = L := by
    dsimp only [x]
    rw [← Real.rpow_natCast _ (d + 4), ← Real.rpow_mul hL0.le]
    push_cast
    rw [one_div_mul_cancel (by positivity : ((d : ℝ) + 4) ≠ 0), Real.rpow_one]
  have hE : 0 ≤ E := div_nonneg hQ hL0.le
  have hV : 0 ≤ V := div_nonneg (by positivity) (pow_nonneg hx0.le d)
  have hVeq : V * x ^ d = A + b + 2 * Q := div_mul_cancel₀ _ (pow_ne_zero _ hx0.ne')
  have hEeq : E * x ^ (d + 4) = Q := by rw [hpL]; exact div_mul_cancel₀ _ hL0.ne'
  let h := ⌊x ^ 4⌋₊ + 1
  let r := (h : ℝ)
  have hh : 1 ≤ h := Nat.le_add_left 1 _
  have hl : x ^ 4 ≤ r := by
    dsimp only [r, h]; push_cast; exact (Nat.lt_floor_add_one (x ^ (4 : ℕ))).le
  have hu : r ≤ 2 * x ^ 4 := by
    dsimp only [r, h]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ x ^ 4), one_le_pow₀ hx (n := 4)]
  have hx2 : x ^ 2 ≤ r := (pow_le_pow_right₀ hx (by decide : 2 ≤ 4)).trans hl
  have hH : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * r ^ (d + 2) := by
    have h1 : A ≤ V * x ^ d := by rw [hVeq]; linarith
    have heq : ((V * x ^ d) * x ^ (d + 4)) ^ 2 = V ^ 2 * (x ^ 4) ^ (d + 2) := by
      rw [pow_add, pow_add, pow_right_comm x 4 d]
      ring
    calc
      _ ≤ ((V * x ^ d) * x ^ (d + 4)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact hcount.trans (by rw [hpL]; exact mul_le_mul_of_nonneg_right h1 hL0.le)
      _ = _ := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (sq_nonneg _)
  have hBi : b ^ 2 ≤ V ^ 2 * r ^ d := by
    have h1 : b ≤ V * x ^ d := by rw [hVeq]; linarith
    calc
      _ ≤ (V * x ^ d) ^ 2 := pow_le_pow_left₀ hb h1 2
      _ = V ^ 2 * (x ^ 2) ^ d := by rw [mul_pow, pow_right_comm x d 2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hx2 d) (sq_nonneg V)
  have hEs : E * r ≤ V := by
    apply (mul_le_mul_iff_left₀ (pow_pos hx0 d)).mp
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hE) (pow_nonneg hx0.le d)
    rw [pow_add] at hEeq
    rw [hVeq]
    nlinarith only [h1, hEeq, hA, hb]
  rw [← hxd]
  exact signedError_le_cube_scale hh p hp hinj hT hE hV herr hH hBi hEs a ha

theorem signedError_le_cube_height {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {T A Q : ℝ} (hT : 0 < T) (hL : 1 ≤ Real.log T)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hcount : ‖rawMode T 0‖ ≤ A * Real.log T)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ (Q / Real.log T) * (1 + ‖k‖) ^ 2)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ cubeConstant d *
      ((A + 1 / (Real.pi * Real.exp 1) + 2 * Q) / (Real.log T) ^ cubeExponent d) * energyNorm a :=
  signedError_le_cube_height_parameter p hp hinj hT hL hA hQ hcount herr a ha

/-- With the one-log density comparison, the signed critical norm on d distinct
prime coordinates decays as the inverse d/(d+4) power of log T. -/
theorem eventually_distinct_prime_signed_rate {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a / (Real.log T) ^ cubeExponent d := by
  obtain ⟨A, hA, hc⟩ := exists_normalized_ordinate_bound
  obtain ⟨K, hK, he⟩ := eventually_prime_mode_inv_log p (fun i => (hp i).pos) hslope hD
  refine ⟨cubeConstant d * (A + 1 / (Real.pi * Real.exp 1) + 2 * K),
    mul_pos (cubeConstant_pos d) (by positivity), ?_⟩
  filter_upwards [he, eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T herr hT hL a ha
  have h := signedError_le_cube_height p hp hinj (by linarith : 0 < T) hL hA.le hK.le
    (hc T 0 hT) herr a ha
  exact h.trans_eq (by ring)

/-- Without a density hypothesis the same signed power saving holds with
the squared log-log factor from the unconditional horizontal comparison. -/
theorem eventually_distinct_prime_signed_rate_loglog {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a * (1 + Real.log (Real.log T) ^ 2) /
        (Real.log T) ^ cubeExponent d := by
  obtain ⟨A, hA, hc⟩ := exists_normalized_ordinate_bound
  obtain ⟨K, hK, he⟩ := eventually_prime_mode_loglog p (fun i => (hp i).pos)
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨cubeConstant d * (A + b + 2 * K), mul_pos (cubeConstant_pos d) (by positivity), ?_⟩
  filter_upwards [he, eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hmode hT hL a ha
  let l := Real.log (Real.log T)
  have hs (k : Mode d) : ‖signedMode T (primeHom p k)‖ ≤
      (K * l ^ 2 / Real.log T) * (1 + ‖k‖) ^ 2 := by
    let u := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
    change ‖ordinateMode T u - mainMode u‖ ≤ _
    simpa only [horizontalLogRate, l, u, mul_div_assoc] using hmode k
  have h := signedError_le_cube_height p hp hinj (by linarith : 0 < T) hL hA.le
    (mul_nonneg hK.le (sq_nonneg l)) (hc T 0 hT) hs a ha
  refine h.trans ?_
  have hcoef : A + b + 2 * (K * l ^ 2) ≤ (A + b + 2 * K) * (1 + l ^ 2) := by
    nlinarith only [hK.le, mul_nonneg (add_nonneg hA.le hb) (sq_nonneg l)]
  have hden := Real.rpow_nonneg (zero_le_one.trans hL) (cubeExponent d)
  calc
    _ ≤ cubeConstant d * (((A + b + 2 * K) * (1 + l ^ 2)) /
        (Real.log T) ^ cubeExponent d) * energyNorm a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcoef hden) (cubeConstant_pos d).le) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [l, b]; ring

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
