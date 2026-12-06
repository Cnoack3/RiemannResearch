/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPrimeCharacterObstruction
import RiemannResearch.Analysis.ActualZeroLoglogRate
import Mathlib.Data.Nat.Prime.Infinite

/-! # Growing distinct primes inside the unit band with divergent pointwise difference

For a fixed prime the true ordinate sum divided by height has a nonzero
Landau bias. The dyadic complex sum at that fixed physical frequency is at
most logarithmic. We choose a much larger second prime and use its square
as the height. This gives a growing pair with exponents 0 and 1/2 and a
strictly positive in-band frequency at every sample. The proof uses no
pair-correlation, critical-line or paper-estimate hypotheses.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open MontgomeryPrimeTrace PrimeCountingWindow ActualZeroOrdinate DyadicZeroWasserstein

/-- The dyadic raw ordinate amplitude at a fixed prime has the same bias per unit
height as the prefix. Its sign comes from the prime explicit formula. -/
theorem fixed_prime_contour_div {p : ℕ} (hp : p.Prime) :
    Tendsto (fun T : ℝ => contourAmplitude T (Real.log p) / (T : ℂ)) atTop
      (𝓝 (-(rationalLandauMain p 1 : ℂ))) := by
  have h : Tendsto (fun T : ℝ => ordinateSum T (Real.log p) / (T : ℂ)) atTop
      (𝓝 (-(rationalLandauMain p 1 : ℂ))) := by
    simpa [centeredRationalOrdinate, rationalFMZMain, hp.ne_one, hp.one_lt] using
      (tendsto_centeredRationalOrdinate_div (n := p) (m := 1) hp.one_le le_rfl)
  have h2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b / 2)] with T hT using (by linarith)
  have hh := ((h.comp h2).const_mul (2 : ℂ)).sub h
  have hval (z : ℂ) : 2 * z - z = z := by ring
  rw [hval] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
  change 2 * (ordinateSum (2 * T) (Real.log p) / ((2 * T : ℝ) : ℂ)) -
    ordinateSum T (Real.log p) / (T : ℂ) = _
  rw [contourAmplitude, ordinateAbelAmplitude_primePrefix (by linarith : 1 ≤ 2 * T),
    ordinateAbelAmplitude_primePrefix ht]
  have hn : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by linarith)
  push_cast
  field_simp [hn]
  <;> ring

/-- Every fixed prime eventually produces arbitrarily large raw minus complex power. -/
theorem fixed_prime_axis_difference_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (fun T : ℝ => (rawPower T (Real.log p / Real.log T) -
      complexPower T (Real.log p / Real.log T)).re) atTop atTop := by
  let v := Real.log p
  let r := rationalLandauMain p 1
  have hr : 0 < r := by
    have ht := prime_axis_main (p := p) (r := 1) hp (by decide)
    simp only [pow_one] at ht
    change 0 < rationalLandauMain p 1
    rw [ht]
    exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)))
  let k := r / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hkr : k < r := by dsimp [k]; linarith
  have hn : Tendsto (fun T : ℝ => ‖contourAmplitude T v / (T : ℂ)‖) atTop (𝓝 r) := by
    change Tendsto (fun T : ℝ => ‖contourAmplitude T (Real.log p) / (T : ℂ)‖) atTop (𝓝 (rationalLandauMain p 1))
    have hr0 : 0 < rationalLandauMain p 1 := hr
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using
      (fixed_prime_contour_div hp).norm
  obtain ⟨K, hK, hC⟩ := exists_complexPower_fixed_physical_bound v
  obtain ⟨d, D, hd, hD, hMass⟩ := dyadic_mass_bounds
  have holo : Tendsto (fun T : ℝ => (Real.log T)^2 / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  apply tendsto_atTop.2
  intro b
  let M := 2 * K + max b 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right b (0 : ℝ)]
  have hk2 : 0 < k^2 / (D * M) := by positivity
  filter_upwards [hn.eventually (Ici_mem_nhds hkr), hMass, holo.eventually_le_const hk2,
    eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ha hmass hg ht hl
  have ht0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := by linarith
  change k ≤ ‖contourAmplitude T v / (T : ℂ)‖ at ha
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, le_div_iff₀ ht0] at ha
  have hMg : 0 < mass T := (mul_pos (mul_pos hd ht0) hlog).trans_le hmass.1
  have hL : Real.log (2 * T + 3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by positivity) (by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ T + 1 by linarith)])
      _ = _ := by rw [Real.log_mul ht0.ne' ht0.ne']; ring
  have hc := (Complex.re_le_norm (complexPower T (v / Real.log T))).trans
    ((hC T (by linarith) _ (div_mul_cancel₀ _ hlog.ne')).trans
      (mul_le_mul_of_nonneg_left hL hK.le))
  have hg' : (Real.log T)^2 * (D * M) ≤ k^2 * T := by
    have hg0 := (div_le_div_iff₀ ht0 (mul_pos hD hM)).mp hg
    linarith only [hg0]
  have hb : M * Real.log T ≤ ‖contourAmplitude T v‖^2 / mass T := by
    apply (le_div_iff₀ hMg).mpr
    calc
      _ ≤ (M * Real.log T) * (D * T * Real.log T) :=
        mul_le_mul_of_nonneg_left hmass.2 (mul_pos hM hlog).le
      _ ≤ (k*T)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hg' ht0.le]
      _ ≤ _ := pow_le_pow_left₀ (mul_pos hk ht0).le ha 2
  have hg1 : max b 0 ≤ (M - 2*K) * Real.log T := by
    have hmb : max b 0 ≤ M - 2*K := by dsimp [M]; linarith
    exact hmb.trans (le_mul_of_one_le_right ((le_max_right b 0).trans hmb) hl)
  change b ≤ (rawPower T (v / Real.log T) - complexPower T (v / Real.log T)).re
  rw [Complex.sub_re, rawPower_eq_norm_sq, div_mul_cancel₀ _ hlog.ne']
  have hraw : ((((‖contourAmplitude T v‖ ^ 2 : ℝ) : ℂ) / (Ncount T (2 * T) : ℂ))).re =
      ‖contourAmplitude T v‖^2 / mass T := by
    change ((↑(‖contourAmplitude T v‖^2) / ↑(mass T)) : ℂ).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hraw]
  linarith only [le_max_left b 0, hg1, hb, hc]

@[simp] theorem characterFrequency_one_zero (T : ℝ) (p q : ℕ) :
    characterFrequency T p q 1 0 = Real.log p / Real.log T := by
  simp [characterFrequency, characterLog]

/-- The two growing primes are distinct, their frequency is positive and inside the band,
and the real part of the pointwise difference is at least the sample index. -/
def MovingAxisWitness (k p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ k + 2 ≤ p ∧ p < q ∧
  0 < characterFrequency ((q : ℝ)^2) p q 1 0 ∧
  characterFrequency ((q : ℝ)^2) p q 1 0 ≤ 1 / ((k : ℝ) + 2) ∧
  Real.log q / Real.log ((q : ℝ)^2) = 1 / 2 ∧
  (k : ℝ) ≤ (characterDifference ((q : ℝ)^2) p q 1 0).re

theorem exists_moving_axis_witness (k : ℕ) : ∃ p q : ℕ, MovingAxisWitness k p q := by
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 2)
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hsmall : Tendsto (fun T : ℝ => Real.log p / Real.log T) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  have hboth := ((fixed_prime_axis_difference_atTop hp).eventually_ge_atTop (k : ℝ)).and
    (hsmall.eventually_le_const (by positivity : 0 < 1 / ((k : ℝ) + 2)))
  obtain ⟨H, hH⟩ := eventually_atTop.1 hboth
  obtain ⟨j, hj⟩ := exists_nat_gt (max H (p : ℝ))
  obtain ⟨q, hjq, hq⟩ := Nat.exists_infinite_primes j
  have hqr : (j : ℝ) ≤ q := by exact_mod_cast hjq
  have hpq : p < q := by exact_mod_cast (lt_of_le_of_lt (le_max_right H (p : ℝ)) (hj.trans_le hqr))
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq': 0 < Real.log q := Real.log_pos hq1
  have hTH : H ≤ (q : ℝ)^2 := ((le_max_left H (p : ℝ)).trans (hj.le.trans hqr)).trans (by nlinarith)
  have ht := hH _ hTH
  have hT : 0 < Real.log ((q : ℝ)^2) := Real.log_pos (by nlinarith)
  refine ⟨p, q, hp, hq, hkp, hpq, ?_, ?_, ?_, ?_⟩
  · simpa only [characterFrequency_one_zero] using div_pos hlog hT
  · simpa only [characterFrequency_one_zero] using ht.2
  · rw [Real.log_pow]
    push_cast
    field_simp [hq'.ne']
    <;> ring
  · simpa only [characterDifference, characterFrequency_one_zero] using ht.1

/-- There are growing primes with exponents 0 and 1/2 whose strictly positive in-band
axis mode has an unbounded raw minus complex reading along heights equal to q squared. -/
theorem moving_prime_axis_counterexample :
    ∃ p q : ℕ → ℕ, (∀ k, MovingAxisWitness k (p k) (q k)) ∧
      Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun k => (q k : ℝ)^2) atTop atTop ∧
      Tendsto (fun k => Real.log (p k) / Real.log ((q k : ℝ)^2)) atTop (𝓝 0) ∧
      Tendsto (fun k => Real.log (q k) / Real.log ((q k : ℝ)^2)) atTop (𝓝 (1/2)) ∧
      Tendsto (fun k => (characterDifference ((q k : ℝ)^2) (p k) (q k) 1 0).re) atTop atTop := by
  choose p q hw using exists_moving_axis_witness
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono (fun k => by
    have h := (hw k).2.2.1
    exact (Nat.le_add_right k 2).trans h) tendsto_id
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono (fun k => (hw k).2.2.2.1.le) hp
  have hqr : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hT : Tendsto (fun k => (q k : ℝ)^2) atTop atTop := tendsto_atTop_mono (fun k => by
    have ht : 1 ≤ (q k : ℝ) := by exact_mod_cast (hw k).2.1.one_le
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (q k) : (0:ℝ) ≤ q k)]) hqr
  have hL : Tendsto (fun k : ℕ => 1 / ((k : ℝ)+2)) atTop (𝓝 0) := by
    apply Tendsto.const_div_atTop
    apply tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ (k : ℝ)+2 by linarith)
    exact tendsto_natCast_atTop_atTop
  refine ⟨p, q, hw, hp, hq, hT, ?_, ?_, ?_⟩
  · apply squeeze_zero' _ _ hL
    · exact Eventually.of_forall fun k => by simpa only [characterFrequency_one_zero] using
          (hw k).2.2.2.2.1.le
    · exact Eventually.of_forall fun k => by simpa only [characterFrequency_one_zero] using
          (hw k).2.2.2.2.2.1
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hw k).2.2.2.2.2.2.1.symm)
  · exact tendsto_atTop_mono (fun k => (hw k).2.2.2.2.2.2.2) tendsto_natCast_atTop_atTop

#print axioms fixed_prime_contour_div
#print axioms fixed_prime_axis_difference_atTop
#print axioms moving_prime_axis_counterexample
end RiemannResearch.Analysis.DyadicSignedPairRemainder
