import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZCriticalSignedRate
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.PrimeTorusFourierDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourier tests below the critical FMZ index

Source: the user-provided critical Sobolev endpoint note, §§4–5, for the
statistic and the endpoint question. Interpolate the unconditional fifth-power
estimate with the total zero count at radius (log T)^(6 / 5). No lower bound on
individual nonzero frequencies is needed for the truncation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint

variable {d : ℕ}

/-- Squared Sobolev norm density at order d/2 + s. -/
def sobolevDensity (s : ℝ) (a : Mode d → ℂ) (k : Mode d) : ℝ :=
  ‖a k‖ ^ 2 * (1 + ‖k‖) ^ ((d : ℝ) + 2 * s)

private theorem sobolev_moment_bound (s q : ℝ) (a : Mode d → ℂ) (k : Mode d) :
    ‖a k‖ * (1 + ‖k‖)^q ≤ sobolevDensity s a k + (1 + ‖k‖)^(2 * q - ((d : ℝ) + 2 * s)) := by
  let r := 1 + ‖k‖
  let D := (d : ℝ) + 2 * s
  have hr : 0 < r := by unfold r; positivity
  change ‖a k‖ * r^q ≤ ‖a k‖^2 * r^D + r^(2 * q - D)
  have he : r^D * r^(2 * q - D) = (r^q)^2 := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have h := sq_nonneg (‖a k‖ * r^D - r^q)
  apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hr D)).mp
  rw [mul_add, he]
  nlinarith only [h, show 0 ≤ r^D * (‖a k‖ * r^q) by positivity]

/-- A Fourier moment below the available Sobolev order. -/
theorem summable_sobolev_moment {s q : ℝ} (hq : q < s) {a : Mode d → ℂ}
    (ha : Summable (sobolevDensity s a)) :
    Summable (fun k => ‖a k‖ * (1 + ‖k‖) ^ q) := by
  have hi := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) (2 * q - ((d : ℝ) + 2 * s)) (by simp only [Fintype.card_fin]; linarith)
  apply (ha.add hi).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact sobolev_moment_bound s q a k

def lowModes (T : ℝ) (a : Mode d → ℂ) (k : Mode d) : ℂ :=
  if 1 + ‖k‖ ≤ (Real.log T) ^ (6 / 5 : ℝ) then a k else 0

private theorem density_nonneg (s : ℝ) (a : Mode d → ℂ) (k : Mode d) :
    0 ≤ sobolevDensity s a k := by unfold sobolevDensity; positivity

theorem lowModes_energy {s q T : ℝ} (hqs : q ≤ s) (hq : q ≤ 1)
    (hL : 1 ≤ Real.log T) {a : Mode d → ℂ} (ha : Summable (sobolevDensity s a)) :
    Summable (energy (lowModes T a)) ∧
    energyNorm (lowModes T a) ≤ (Real.log T)^((6 / 5)*(1 - q)) *
      Real.sqrt (∑' k, sobolevDensity s a k) := by
  let B := (Real.log T)^((6 / 5)*(1 - q))
  have hL0 : 0 < Real.log T := zero_lt_one.trans_le hL
  have hb : 0 ≤ B := Real.rpow_nonneg hL0.le _
  have hn (k) : 0 ≤ energy (lowModes T a) k := by unfold energy; positivity
  have h (k) : energy (lowModes T a) k ≤ B^2 * sobolevDensity s a k := by
    have hr : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg _)
    by_cases hk : 1 + ‖k‖ ≤ (Real.log T) ^ (6 / 5 : ℝ)
    · have hh : (1 + ‖k‖) ^ (1 - q) ≤ B := by
        unfold B
        rw [Real.rpow_mul hL0.le]
        exact Real.rpow_le_rpow (by positivity) hk (sub_nonneg.mpr hq)
      simp only [energy, lowModes, if_pos hk, sobolevDensity]
      calc
        _ ≤ ‖a k‖^2 * (1 + ‖k‖)^((d : ℝ)+2 * s+(1 - q)*2) := by
          rw [← Real.rpow_natCast (1 + ‖k‖) (d+2)]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Real.rpow_le_rpow_of_exponent_le hr
          push_cast
          linarith
        _ = ((1 + ‖k‖)^(1 - q))^2 * (‖a k‖^2 * (1 + ‖k‖)^((d : ℝ)+2 * s)) := by
          rw [Real.rpow_add (by positivity), Real.rpow_mul (by positivity) (1 - q), Real.rpow_two]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
    · simpa only [energy, lowModes, if_neg hk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
        using (mul_nonneg (sq_nonneg B) (density_nonneg s a k))
  have hs := Summable.of_nonneg_of_le hn h (ha.mul_left (B^2))
  refine ⟨hs, ?_⟩
  have ht := Real.sqrt_le_sqrt (hs.tsum_le_tsum h (ha.mul_left (B^2)))
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb] at ht
  exact ht

/-- Logarithmic saving after truncation. -/
def fractionalRate (q T : ℝ) : ℝ :=
  (1 + Real.log (Real.log T)^2) / (Real.log T)^((6 / 5) * q - 1)

theorem fractionalRate_zero {q : ℝ} (hq : 5 / 6 < q) :
    Tendsto (fractionalRate q) atTop (𝓝 0) := by
  have hp : 0 < (6 / 5) * q - 1 := by linarith
  have h₀ := (isLittleO_log_rpow_rpow_atTop (0 : ℝ) hp).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop
  have h₂ := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hp).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop
  unfold fractionalRate
  simpa only [Function.comp_def, add_div, Real.rpow_two, Real.rpow_zero,
    add_zero] using h₀.add h₂

theorem lowModes_rate {s q T : ℝ} (hqs : q ≤ s) (hq : q ≤ 1)
    (hL : 1 ≤ Real.log T) {a : Mode d → ℂ} (ha : Summable (sobolevDensity s a)) :
    energyNorm (lowModes T a) * criticalSignedRate T ≤
      Real.sqrt (∑' k, sobolevDensity s a k) * fractionalRate q T := by
  have hL0 : 0 < Real.log T := zero_lt_one.trans_le hL
  apply (mul_le_mul_of_nonneg_right (lowModes_energy hqs hq hL ha).2
    (show 0 ≤ criticalSignedRate T by unfold criticalSignedRate; positivity)).trans_eq
  unfold criticalSignedRate fractionalRate
  rw [show (6 / 5) * q - 1 = (1 / 5:ℝ) - (6 / 5)*(1 - q) by ring, Real.rpow_sub hL0, div_div_eq_mul_div]
  ring

private theorem summable_dominated {a b : Mode d → ℂ}
    (ha : Summable fun k => ‖a k‖) (h : ∀ k, ‖b k‖ ≤ ‖a k‖) :
    Summable fun k => ‖b k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h ha

theorem lowModes_le (T : ℝ) (a : Mode d → ℂ) (k : Mode d) :
    ‖lowModes T a k‖ ≤ ‖a k‖ := by unfold lowModes; split <;> simp

private theorem summable_product {T : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    {a : Mode d → ℂ} (ha : Summable fun k => ‖a k‖) :
    Summable fun k => a k * signedMode T (v k) := by
  apply (summable_signed_residual v a ha hT).of_norm_bounded
  intro k
  rw [norm_mul]

/-- Uniform in all real mode assignments, including assignments depending on T. -/
theorem eventually_lowModes_error {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ (v : Mode d → ℝ) (a : Mode d → ℂ),
    Summable (fun k => ‖a k‖ * (1 + ‖k‖)^q) →
    ‖signedError T v a - signedError T v (lowModes T a)‖ ≤
      C * fractionalRate q T * (∑' k, ‖a k‖ * (1 + ‖k‖)^q) := by
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  let c := 1 / (Real.pi * Real.exp 1)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨N+c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL v a ha
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := zero_lt_one.trans_le hL
  have hs : Summable fun k => ‖a k‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha
    intro k
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hq)
  have hl := summable_dominated hs (lowModes_le T a)
  rw [signedError_eq_tsum hT0 _ _ hs, signedError_eq_tsum hT0 _ _ hl,
    ← (summable_product hT0 v hs).tsum_sub (summable_product hT0 v hl)]
  apply tsum_of_norm_bounded (ha.hasSum.mul_left ((N+c) * fractionalRate q T))
  intro k
  have hrate : 0 ≤ fractionalRate q T := by unfold fractionalRate; positivity
  by_cases hk : 1 + ‖k‖ ≤ (Real.log T) ^ (6 / 5 : ℝ)
  · simp only [lowModes, if_pos hk, sub_self, norm_zero]
    positivity
  simp only [lowModes, if_neg hk, zero_mul, sub_zero, norm_mul]
  have hm := (norm_signedMode_le_raw T (v k)).trans
    (add_le_add (hcount T (v k) hT) (le_refl c))
  have hlarge : Real.log T ≤ fractionalRate q T * (1 + ‖k‖)^q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (le_of_not_ge hk) hq) hrate)
    unfold fractionalRate
    rw [← Real.rpow_mul hL0.le, Real.rpow_sub hL0, Real.rpow_one,
      div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_left hL0.le (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ ≤ ‖a k‖ * ((N+c)*Real.log T) := mul_le_mul_of_nonneg_left
      (hm.trans (by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hL)])) (norm_nonneg _)
    _ ≤ ‖a k‖ * ((N+c)*(fractionalRate q T * (1 + ‖k‖)^q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Quantitative signed FMZ below the critical index. The constants precede
the test and the height. Repetitions, composite bases, and ones are allowed. -/
theorem prime_fractional_estimate (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {s q : ℝ} (hq : 5 / 6 < q) (hq' : q ≤ 1) (hqs : q < s) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (sobolevDensity s a) →
      ‖signedError T (primeHom p) a‖ ≤
        (A * Real.sqrt (∑' k, sobolevDensity s a k) +
          B * (∑' k, ‖a k‖ * (1 + ‖k‖)^q)) * fractionalRate q T := by
  obtain ⟨A,hA,hhead⟩ := eventually_prime_critical_signed_rate p hp
  obtain ⟨B,hB,htail⟩ := eventually_lowModes_error (d:=d) (q:=q) (by linarith)
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hhead,htail,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hh ht hL a ha
  have hu := hh _ (lowModes_energy hqs.le hq' hL ha).1
  rw [mul_assoc] at hu
  have hl := hu.trans (mul_le_mul_of_nonneg_left (lowModes_rate hqs.le hq' hL ha) hA.le)
  have hr := ht (primeHom p) a (summable_sobolev_moment hqs ha)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hr hl).trans_eq (by ring))

/-- Convergence for every order strictly above d/2 + 5 / 6. -/
theorem prime_fractional_limit (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {s : ℝ} (hs : 5 / 6 < s) (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (primeHom p) ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (primeHom p k))) := by
  obtain ⟨q,hq,h⟩ := exists_between (lt_min hs (by norm_num : (5:ℝ)/6 < 1))
  obtain ⟨A,B,_,_,hb⟩ := prime_fractional_estimate p hp hq (lt_min_iff.mp h).2.le
    (lt_min_iff.mp h).1
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (hb.mono fun _ ht => ht a ha)
  simpa only [mul_zero] using (fractionalRate_zero hq).const_mul
    (A * Real.sqrt (∑' k, sobolevDensity s a k) + B * (∑' k, ‖a k‖ * (1 + ‖k‖)^q))

/-- A uniform estimate on the full Sobolev unit ball. Any saving exponent
strictly between zero and (6s-5)/5 is available when 5 / 6 < s ≤ 1. -/
theorem prime_fractional_unit_ball (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {s q : ℝ} (hq : 5 / 6 < q) (hq' : q ≤ 1) (hqs : q < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (sobolevDensity s a) → (∑' k, sobolevDensity s a k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ ≤ C * fractionalRate q T := by
  obtain ⟨A,B,hA,hB,h⟩ := prime_fractional_estimate p hp hq hq' hqs
  let g := fun k : Mode d => (1 + ‖k‖) ^ (2 * q - ((d : ℝ) + 2 * s))
  have hg : Summable g := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) (2 * q - ((d : ℝ) + 2 * s)) (by simp only [Fintype.card_fin]; linarith)
  have hp' : 0 ≤ ∑' k, g k := tsum_nonneg fun k => by unfold g; positivity
  refine ⟨A + B * (1 + ∑' k, g k), by positivity, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hL a ha hunit
  have hm := (summable_sobolev_moment hqs ha).tsum_le_tsum
    (fun k => sobolev_moment_bound s q a k) (ha.add hg)
  rw [ha.tsum_add hg] at hm
  have hu : Real.sqrt (∑' k, sobolevDensity s a k) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hunit
  apply (hT a ha).trans
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_of_le_one_right hA.le hu)
    (mul_le_mul_of_nonneg_left (hm.trans (add_le_add hunit le_rfl)) hB.le))
    (by unfold fractionalRate; positivity)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
