/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MovingPrimePowerParseval
import RiemannResearch.Analysis.ActualRationalFMZRate
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualUniformRationalLandau
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # The signed FMZ correction to moving prime-power Parseval

Ford, Meng and Zaharescu, arXiv:1511.06814, Lemmas 1–2, give the classical
resonance and a direct band for projected ordinates. The estimates below
specialize the project's uniform rational theorems. The log-log rate has
an unconditional formal provider. The one-log rate exposes its Selberg input.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators ComplexConjugate Topology
namespace RiemannResearch.Analysis.ConsecutivePrimePowerParseval
open ActualZeroOrdinate RiemannResearch.Fourier

/-- Magnitude of the height-normalized prime-power Landau main term for a nonzero mode. -/
def primeBias (p : Nat.Primes) (k : ℤ) : ℝ :=
  Real.log (p : ℕ) / (2 * Real.pi * Real.sqrt (((p : ℕ) ^ k.natAbs : ℕ) : ℝ))

private theorem primeCharacterMean_neg (T : ℝ) (p : Nat.Primes) (k : ℤ) :
    primeCharacterMean p T (-k) = conj (primeCharacterMean p T k) := by
  simp [primeCharacterMean, neg_mul, ordinateSum_neg, map_div₀]

private theorem specialize_prime_rate {T R : ℝ} (hT : 0 < T)
    (hr : ∀ n m : ℕ, 1 ≤ m → m < n →
      ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ) +
        (rationalLandauMain n m : ℂ)‖ ≤ R * (1 + Real.log (n : ℝ)) ^ 2)
    (p : Nat.Primes) {k : ℤ} (hk : k ≠ 0) :
    ‖primeCharacterMean p T k + ((T / (Ncount 0 T : ℝ) * primeBias p k : ℝ) : ℂ)‖ ≤
      T / (Ncount 0 T : ℝ) * R * (1 + (k.natAbs : ℝ) * Real.log (p : ℕ)) ^ 2 := by
  have hpos (b : ℕ) (hb : b ≠ 0) :
      ‖primeCharacterMean p T (b : ℤ) + ((T / (Ncount 0 T : ℝ) * primeBias p (b : ℤ) : ℝ) : ℂ)‖ ≤
        T / (Ncount 0 T : ℝ) * R * (1 + (b : ℝ) * Real.log (p : ℕ)) ^ 2 := by
    have hn := Nat.one_lt_pow hb p.property.one_lt
    have ha := rationalLandauMain_eq_vonMangoldt_div_sqrt (m := 1) (by decide) hn
    simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one,
      ArithmeticFunction.vonMangoldt_apply_pow hb,
      ArithmeticFunction.vonMangoldt_apply_prime p.property] at ha
    have h := hr ((p : ℕ)^b) 1 (by decide) hn
    simp only [ha, Nat.cast_one, div_one, Nat.cast_pow, Real.log_pow] at h
    let a := T / (Ncount 0 T : ℝ)
    have ha0 : 0 ≤ a := div_nonneg hT.le (Nat.cast_nonneg _)
    have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have he : primeCharacterMean p T (b : ℤ) + ((a * primeBias p (b : ℤ) : ℝ) : ℂ) =
        (a : ℂ) * (ordinateSum T ((b : ℝ) * Real.log (p : ℕ)) / (T : ℂ) +
          (primeBias p (b : ℤ) : ℂ)) := by
      simp only [primeCharacterMean, Int.cast_natCast, a, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [mul_add]
      congr 1
      simp only [div_eq_mul_inv]
      symm
      calc
        _ = (ordinateSum T ((b : ℝ)*Real.log (p : ℕ)) * (Ncount 0 T : ℂ)⁻¹) *
            ((T : ℂ) * (T : ℂ)⁻¹) := by ring
        _ = _ := by simp [ht]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
    calc
      _ ≤ a * (R * (1 + (b : ℝ) * Real.log (p : ℕ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ ha0
        simpa only [primeBias, Int.natAbs_natCast, Nat.cast_pow] using h
      _ = _ := by dsimp [a]; ring
  cases k with
  | ofNat b =>
    exact hpos b (by intro e; subst b; exact hk rfl)
  | negSucc b =>
    change ‖primeCharacterMean p T (-((b+1 : ℕ) : ℤ)) + _‖ ≤ _
    rw [primeCharacterMean_neg]
    let v := T / (Ncount 0 T : ℝ) * primeBias p ((b+1 : ℕ) : ℤ)
    change ‖conj (primeCharacterMean p T ((b+1 : ℕ) : ℤ)) + (v : ℂ)‖ ≤ _
    rw [← Complex.conj_ofReal v, ← map_add, Complex.norm_conj]
    exact hpos (b+1) (Nat.succ_ne_zero b)

variable (p : Nat.Primes) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)

/-- Signed coefficient contraction with the positive magnitude of each resonance.
The contribution to the actual energy has a minus sign. -/
def groupedBias : ℂ :=
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  ∑ d ∈ D, ∑ e ∈ D.erase d, (A d * conj (A e)) * (primeBias p (d - e) : ℂ)

/-- Absolute second logarithmic moment of the grouped off-diagonal coefficients. -/
def groupedWeight : ℝ :=
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  ∑ d ∈ D, ∑ e ∈ D.erase d, ‖A d‖ * ‖A e‖ *
    (1 + ((d - e).natAbs : ℝ) * Real.log (p : ℕ)) ^ 2

private theorem grouped_rate {T R : ℝ} (hT : 0 < T)
    (hr : ∀ n m : ℕ, 1 ≤ m → m < n →
      ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ) +
        (rationalLandauMain n m : ℂ)‖ ≤ R * (1 + Real.log (n : ℝ)) ^ 2) :
    ‖groupedOffDiagonal p S c T + ((T / (Ncount 0 T : ℝ) : ℝ) : ℂ) * groupedBias p S c‖ ≤
      T / (Ncount 0 T : ℝ) * R * groupedWeight p S c := by
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  let a := T / (Ncount 0 T : ℝ)
  have he : groupedOffDiagonal p S c T + (a : ℂ) * groupedBias p S c =
      ∑ d ∈ D, ∑ e ∈ D.erase d, (A d * conj (A e)) *
        (primeCharacterMean p T (d - e) + ((a * primeBias p (d - e) : ℝ) : ℂ)) := by
    simp only [groupedOffDiagonal, groupedBias, D, A, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib,
      Complex.ofReal_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [he]
  unfold groupedWeight
  simp only [Finset.mul_sum]
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hne : d - e ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase he).symm
  exact (mul_le_mul_of_nonneg_left (specialize_prime_rate hT hr p hne)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- Uniform in the prime and every coefficient array, without a density hypothesis. -/
theorem eventually_grouped_fmz_loglog :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p S c,
      ‖groupedOffDiagonal p S c T + ((T / (Ncount 0 T : ℝ) : ℝ) : ℂ) * groupedBias p S c‖ ≤
        T / (Ncount 0 T : ℝ) * (K * horizontalLogRate T) * groupedWeight p S c := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with T hr hT
  intro p S c
  exact grouped_rate p S c hT hr

/-- Classical one-log Selberg input gives the larger subcritical band. -/
theorem eventually_grouped_fmz_of_selberg {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p S c,
      ‖groupedOffDiagonal p S c T + ((T / (Ncount 0 T : ℝ) : ℝ) : ℂ) * groupedBias p S c‖ ≤
        T / (Ncount 0 T : ℝ) * (K / Real.log T) * groupedWeight p S c := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_rate hslope hD
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with T hr hT
  intro p S c
  apply grouped_rate p S c hT
  intro n m hm hmn
  exact (hr n m hm hmn).trans_eq (by ring)

private theorem grouped_coefficients_le :
    (∑ d ∈ S.image exponentDifference, ‖finiteFiberCoefficient S exponentDifference c d‖) ≤
      coefficientMass S c :=
  (Finset.sum_le_sum fun d _ => finiteFiberCoefficient_norm_le S exponentDifference c
    (fun ab => ‖c ab‖) (fun _ _ => le_rfl) d).trans_eq
      (finiteFiberWeight_mass S (S.image exponentDifference) exponentDifference _
        (fun _ hab => Finset.mem_image_of_mem _ hab))

private theorem grouped_majorant (D : Finset ℤ) (A : ℤ → ℂ) (w : ℤ → ℤ → ℝ)
    {U : ℝ} (hU : 0 ≤ U) (hb : ∀ d ∈ D, ∀ e ∈ D.erase d, w d e ≤ U) :
    (∑ d ∈ D, ∑ e ∈ D.erase d, ‖A d‖ * ‖A e‖ * w d e) ≤ (∑ d ∈ D, ‖A d‖) ^ 2 * U := by
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D.erase d, ‖A d‖ * ‖A e‖ * U := by
      exact Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_left (hb d hd e he) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ‖A d‖ * ‖A e‖ * U := Finset.sum_le_sum fun d _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun _ _ _ =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hU)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]

theorem groupedWeight_le_band {H : ℝ}
    (hband : ∀ d ∈ S.image exponentDifference, ∀ e ∈ S.image exponentDifference,
      ((d - e).natAbs : ℝ) * Real.log (p : ℕ) ≤ H) :
    groupedWeight p S c ≤ coefficientMass S c ^ 2 * (1 + H) ^ 2 := by
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  have hp : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have hw (d e : ℤ) : 0 ≤ 1 + ((d - e).natAbs : ℝ) * Real.log (p : ℕ) := by positivity
  exact (grouped_majorant D A _ (sq_nonneg (1 + H)) (fun d hd e he =>
    pow_le_pow_left₀ (hw d e)
      (by linarith only [hband d hd e (Finset.mem_of_mem_erase he)]) 2)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (grouped_coefficients_le S c) 2) (sq_nonneg _))

theorem groupedBias_norm_le : ‖groupedBias p S c‖ ≤ coefficientMass S c ^ 2 * Real.log (p : ℕ) := by
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  have hp : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have hb (k : ℤ) : ‖(primeBias p k : ℂ)‖ ≤ Real.log (p : ℕ) := by
    have hn : 1 ≤ (p : ℕ)^k.natAbs := pow_pos p.property.pos _
    have hs : 1 ≤ Real.sqrt (((p : ℕ)^k.natAbs : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold primeBias; positivity)]
    exact div_le_self hp (by nlinarith [Real.pi_gt_three])
  have hn : ‖groupedBias p S c‖ ≤
      ∑ d ∈ D, ∑ e ∈ D.erase d, ‖A d‖ * ‖A e‖ * ‖(primeBias p (d - e) : ℂ)‖ := by
    apply (_root_.norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    simpa only [norm_mul, Complex.norm_conj] using
      _root_.norm_sum_le (D.erase d) (fun e => (A d * conj (A e)) * (primeBias p (d - e) : ℂ))
  exact hn.trans ((grouped_majorant D A _ hp (fun d _ e _ => hb (d - e))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (grouped_coefficients_le S c) 2) hp))

/-- Count-normalized sufficient conditions for moving arrays. The signed
prime bias tends to zero for bounded coefficient mass. -/
theorem tendsto_moving_primePower_parseval_of_rate
    (rate : ℝ → ℝ)
    (hrate : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p₀ S₀ c₀,
      ‖groupedOffDiagonal p₀ S₀ c₀ T + ((T / (Ncount 0 T : ℝ) : ℝ) : ℂ) * groupedBias p₀ S₀ c₀‖ ≤
        T / (Ncount 0 T : ℝ) * (K * rate T) * groupedWeight p₀ S₀ c₀)
    (s : ℝ → Finset (ℕ × ℕ)) (a : ℝ → ℕ × ℕ → ℂ) (ell : ℝ → ℕ) (H : ℝ → ℝ)
    {U : ℝ} (hm : ∀ᶠ T : ℝ in atTop, coefficientMass (s T) (a T) ≤ U)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ d ∈ (s T).image exponentDifference,
      ∀ e ∈ (s T).image exponentDifference, ((d - e).natAbs : ℝ) * Real.log (p : ℕ) ≤ H T)
    (hr0 : ∀ᶠ T : ℝ in atTop, 0 ≤ rate T)
    (hspan : Tendsto (fun T => secondSlotMoment (s T) (a T) *
      ((ell T : ℝ) * T) / ((Ncount 0 T - ell T : ℕ) : ℝ)) atTop (𝓝 0))
    (hend : Tendsto (fun T => (ell T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (hwidth : Tendsto (fun T => T / (Ncount 0 T : ℝ) * rate T * (1 + H T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => lagEnergy p (s T) (a T) T (ell T) - groupedHaarEnergy (s T) (a T))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hfmz⟩ := hrate
  let h := Real.log (p : ℕ)
  have hp : 0 ≤ h := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have htop := (((hspan.const_mul (2*U*h)).add (hend.const_mul (U^2))).add
    (tendsto_height_div_count.const_mul (U^2*h))).add (hwidth.const_mul (K*U^2))
  simp only [mul_zero, add_zero] at htop
  apply squeeze_zero_norm' _ htop
  filter_upwards [hm, hb, hr0, hfmz, eventually_count_pos, eventually_gt_atTop (0 : ℝ),
    hend.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with T hm hb hr hf hN hT hfraction
  let N := Ncount 0 T
  let B := secondSlotMoment (s T) (a T)
  let M := coefficientMass (s T) (a T)
  let J := N-ell T
  let E := lagEnergy p (s T) (a T) T (ell T) - groupedHaarEnergy (s T) (a T)
  let Q := groupedOffDiagonal p (s T) (a T) T
  let F := groupedBias p (s T) (a T)
  let v := T / (N : ℝ)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : ell T < N := by
    have : (ell T : ℝ) < (N : ℝ) := by simpa only [one_mul] using (div_lt_iff₀ hn).mp hfraction
    exact_mod_cast this
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hv : 0 ≤ v := div_nonneg hT.le hn.le
  have hM2 : M^2 ≤ U^2 := pow_le_pow_left₀ hM hm 2
  have hF : ‖F‖ ≤ U^2*h := (groupedBias_norm_le p _ _).trans (mul_le_mul_of_nonneg_right hM2 hp)
  have hQ : ‖Q + (v : ℂ) * F‖ ≤ v*(K*rate T) * (U^2*(1 + H T) ^ 2) :=
    (hf p (s T) (a T)).trans (mul_le_mul_of_nonneg_left
      ((groupedWeight_le_band p (s T) (a T) hb).trans
        (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)))
      (mul_nonneg hv (mul_nonneg hK.le hr)))
  have hQa : |Q.re| ≤ v*(K*rate T)*(U^2*(1 + H T) ^ 2) + v*(U^2*h) := by
    apply (Complex.abs_re_le_norm Q).trans
    have hh := norm_sub_le (Q+(v:ℂ)*F) ((v:ℂ)*F)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv] at hh
    exact hh.trans (add_le_add hQ (mul_le_mul_of_nonneg_left hF hv))
  have hC : |E-Q.re| ≤ 2*M*B*h*((ell T : ℝ)*T)/(J:ℝ) + M^2*(ell T : ℝ)/(N:ℝ) :=
    moving_primePower_parseval_error p (s T) (a T) he
  have hC' : |E-Q.re| ≤ 2*U*B*h*((ell T : ℝ)*T)/(J:ℝ) + U^2*(ell T : ℝ)/(N:ℝ) := by
    apply hC.trans
    gcongr
  have hE := (abs_sub_le E Q.re 0).trans (add_le_add hC' (by simpa using hQa))
  rw [sub_zero] at hE
  change ‖E‖ ≤ 2*U*h*(B*((ell T : ℝ)*T)/(J:ℝ)) + U^2*((ell T : ℝ)/(N:ℝ)) +
    U^2*h*v + K*U^2*(v*rate T*(1 + H T) ^ 2)
  rw [Real.norm_eq_abs]
  exact hE.trans_eq (by ring)

/-- Riemann–von Mangoldt converts logarithmic bandwidth into the
count-normalized quadratic FMZ budget. Take b=log log T or b=1. -/
theorem subcritical_grouped_width (H b : ℝ → ℝ)
    (h : Tendsto (fun T => b T * (1 + H T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => T / (Ncount 0 T : ℝ) * ((b T) ^ 2 / Real.log T) * (1 + H T) ^ 2)
      atTop (𝓝 0) := by
  have hh := (h.pow 2).const_mul (16 * Real.pi)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hT := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    positivity
  · filter_upwards [eventually_count_ge_log, eventually_gt_atTop (1 : ℝ)] with T hN ht
    have hT := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    have hc : 0 < 1/(16*Real.pi)*T*Real.log T := by positivity
    have hv : T / (Ncount 0 T : ℝ) ≤ 16*Real.pi / Real.log T :=
      (div_le_div_of_nonneg_left hT.le hc hN).trans_eq (by field_simp)
    change _ ≤ 16*Real.pi*(b T*(1 + H T)/Real.log T) ^ 2
    calc
      _ ≤ (16*Real.pi / Real.log T) * ((b T) ^ 2 / Real.log T) * (1 + H T) ^ 2 := by gcongr
      _ = _ := by ring

private theorem subcritical_lag_budget (B : ℝ → ℝ) (ell : ℝ → ℕ)
    (hB : ∀ T, 0 ≤ B T)
    (he : Tendsto (fun T => (ell T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun T => (ell T : ℝ) * B T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => B T * ((ell T : ℝ)*T) / ((Ncount 0 T - ell T : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hh := hb.const_mul (32*Real.pi)
  simp only [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (hB T) (mul_nonneg (Nat.cast_nonneg _) hT.le)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_count_ge_log, eventually_count_pos, eventually_gt_atTop (1 : ℝ),
      he.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with T hN hNp ht hfrac
    have hT := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hNp
    have half := (div_lt_iff₀ hn).1 hfrac
    have hle : ell T ≤ Ncount 0 T := by exact_mod_cast (show (ell T : ℝ) ≤ Ncount 0 T by linarith)
    have hj : 0 < (Ncount 0 T : ℝ) - ell T := by linarith
    have hc : 0 < 16*Real.pi := by positivity
    have hcount := (div_le_iff₀ hc).1 (show T*Real.log T/(16*Real.pi) ≤ (Ncount 0 T : ℝ) by
      convert hN using 1
      ring)
    have hv : T / ((Ncount 0 T : ℝ) - ell T) ≤ 32*Real.pi / Real.log T := by
      apply (div_le_div_iff₀ hj hL).2
      nlinarith only [hcount, mul_le_mul_of_nonneg_right half.le hc.le]
    rw [Nat.cast_sub hle]
    change _ ≤ 32*Real.pi*((ell T : ℝ)*B T/Real.log T)
    calc
      _ = B T * (ell T : ℝ) * (T / ((Ncount 0 T : ℝ) - ell T)) := by ring
      _ ≤ B T * (ell T : ℝ) * (32*Real.pi / Real.log T) :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg (hB T) (Nat.cast_nonneg _))
      _ = _ := by ring

/-- Unconditional moving-support limit when H log log T = o(log T),
the second-slot lag moment is o(log T), and the discarded fraction vanishes. -/
theorem tendsto_moving_primePower_parseval_loglog
    (s : ℝ → Finset (ℕ × ℕ)) (a : ℝ → ℕ × ℕ → ℂ) (ell : ℝ → ℕ) (H : ℝ → ℝ)
    {U : ℝ} (hm : ∀ᶠ T : ℝ in atTop, coefficientMass (s T) (a T) ≤ U)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ d ∈ (s T).image exponentDifference,
      ∀ e ∈ (s T).image exponentDifference, ((d - e).natAbs : ℝ) * Real.log (p : ℕ) ≤ H T)
    (he : Tendsto (fun T => (ell T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (hB : Tendsto (fun T => (ell T : ℝ) * secondSlotMoment (s T) (a T) / Real.log T) atTop (𝓝 0))
    (hH : Tendsto (fun T => Real.log (Real.log T) * (1 + H T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => lagEnergy p (s T) (a T) T (ell T) - groupedHaarEnergy (s T) (a T))
      atTop (𝓝 0) := by
  refine tendsto_moving_primePower_parseval_of_rate p horizontalLogRate
    eventually_grouped_fmz_loglog s a ell H hm hb ?_ ?_ he ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_nonneg (sq_nonneg _) (Real.log_pos ht).le
  · exact subcritical_lag_budget _ ell (fun T => Finset.sum_nonneg fun ab _ =>
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) he hB
  · exact subcritical_grouped_width H (fun T => Real.log (Real.log T)) hH

/-- The classical one-log Selberg input gives the same limit throughout H=o(log T). -/
theorem tendsto_moving_primePower_parseval_of_selberg {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope)
    (s : ℝ → Finset (ℕ × ℕ)) (a : ℝ → ℕ × ℕ → ℂ) (ell : ℝ → ℕ) (H : ℝ → ℝ)
    {U : ℝ} (hm : ∀ᶠ T : ℝ in atTop, coefficientMass (s T) (a T) ≤ U)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ d ∈ (s T).image exponentDifference,
      ∀ e ∈ (s T).image exponentDifference, ((d - e).natAbs : ℝ) * Real.log (p : ℕ) ≤ H T)
    (he : Tendsto (fun T => (ell T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (hB : Tendsto (fun T => (ell T : ℝ) * secondSlotMoment (s T) (a T) / Real.log T) atTop (𝓝 0))
    (hH : Tendsto (fun T => (1 + H T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => lagEnergy p (s T) (a T) T (ell T) - groupedHaarEnergy (s T) (a T))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hr⟩ := eventually_grouped_fmz_of_selberg hslope hD
  refine tendsto_moving_primePower_parseval_of_rate p (fun T => 1/Real.log T) ⟨K,hK,?_⟩
    s a ell H hm hb ?_ ?_ he ?_
  · filter_upwards [hr] with T ht
    intro p₀ S₀ c₀
    exact (ht p₀ S₀ c₀).trans_eq (by ring)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_nonneg zero_le_one (Real.log_pos ht).le
  · exact subcritical_lag_budget _ ell (fun T => Finset.sum_nonneg fun ab _ =>
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) he hB
  · simpa only [one_pow, one_mul] using subcritical_grouped_width H (fun _ => 1) (by simpa using hH)

/--
info: 'RiemannResearch.Analysis.ConsecutivePrimePowerParseval.tendsto_moving_primePower_parseval_loglog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_moving_primePower_parseval_loglog

/--
info: 'RiemannResearch.Analysis.ConsecutivePrimePowerParseval.tendsto_moving_primePower_parseval_of_selberg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_moving_primePower_parseval_of_selberg

end RiemannResearch.Analysis.ConsecutivePrimePowerParseval
