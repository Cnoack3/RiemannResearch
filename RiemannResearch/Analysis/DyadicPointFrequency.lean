/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPairUnitBand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Point frequencies of the raw and complex dyadic pair sums

The paper input for the positive frequency limit is the unconditional dyadic
complex-zero estimate of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh,
https://arxiv.org/html/2501.14545v3#S3, (3.1)--(3.2).
At the zero frequency the two observables diverge apart. That conclusion is
proved directly from the actual zero count and Cauchy row bound without the
paper estimate. These are pointwise readings of the sharp dyadic block.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open ActualZeroOrdinate DyadicZeroWasserstein MontgomeryLocalMass MontgomeryPoisson
  MontgomeryHorizontalTransfer MontgomeryFormFactor

/-- Physical logarithmic frequency of an arbitrary joint character. -/
def characterLog (p q : ℕ) (m n : ℤ) : ℝ :=
  (m : ℝ) * Real.log p + (n : ℝ) * Real.log q

def characterFrequency (T : ℝ) (p q : ℕ) (m n : ℤ) : ℝ :=
  characterLog p q m n / Real.log T

/-- The two endpoint inequalities also cover negative characters and equality at the boundary. -/
theorem character_mem_band_iff {T : ℝ} (hT : 1 < T) (p q : ℕ) (m n : ℤ) :
    characterFrequency T p q m n ∈ Icc (-1 : ℝ) 1 ↔
      T⁻¹ ≤ Real.exp (characterLog p q m n) ∧ Real.exp (characterLog p q m n) ≤ T := by
  have hL := Real.log_pos hT
  have h0 := zero_lt_one.trans hT
  rw [characterFrequency, mem_Icc, le_div_iff₀ hL, div_le_iff₀ hL]
  rw [← Real.exp_log h0, ← Real.exp_neg]
  simp only [Real.log_exp, Real.exp_le_exp, neg_one_mul, one_mul]

theorem character_eventually_mem_band {p q : ℝ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ)
    (hin : |(m : ℝ) * a + (n : ℝ) * b| < 1) :
    ∀ᶠ T : ℝ in atTop, characterFrequency T (p T) (q T) m n ∈ Icc (-1 : ℝ) 1 :=
  (joint_ratio_frequency_tendsto hp hq m n).eventually
    (Icc_mem_nhds (abs_lt.mp hin).1 (abs_lt.mp hin).2)

theorem character_eventually_outside_band {p q : ℝ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ)
    (hout : 1 < |(m : ℝ) * a + (n : ℝ) * b|) :
    ∀ᶠ T : ℝ in atTop, characterFrequency T (p T) (q T) m n ∉ Icc (-1 : ℝ) 1 := by
  filter_upwards [(joint_ratio_frequency_tendsto hp hq m n).abs.eventually (Ioi_mem_nhds hout)]
    with T hT
  exact fun h => (not_le_of_gt hT) (abs_le.mpr h)

/-- At a positive limiting frequency the exponential spike is negligible. -/
theorem centralSpike_tendsto_at_positive {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 c)) : Tendsto (fun T => centralSpike T (u T)) atTop (𝓝 0) := by
  have hf : Tendsto (fun T : ℝ => Real.log T / T ^ c) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop 1 hc).tendsto_div_nhds_zero
  apply squeeze_zero' _ _ hf
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    change 0 ≤ Real.log T * Real.exp _
    exact mul_nonneg (Real.log_pos ht).le (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      hu.eventually (Ici_mem_nhds (show c / 2 < c by linarith))] with T ht huc
    change c / 2 ≤ u T at huc
    have hL := Real.log_pos ht
    have ht0 := zero_lt_one.trans ht
    change Real.log T * Real.exp (-2 * |Real.log T * u T|) ≤ Real.log T / T ^ c
    rw [abs_of_nonneg (mul_nonneg hL.le (by linarith)), Real.rpow_def_of_pos ht0,
      div_eq_mul_inv, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL.le
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr huc)]

/-- The endpoints are allowed when the actual sample stays inside the closed band.
At limiting frequency zero this also records any finite limiting spike. -/
theorem complexPower_on_band_of_spike (h : DyadicComplexUnitEstimate)
    {u : ℝ → ℝ} {c l : ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hb : ∀ᶠ T : ℝ in atTop, u T ∈ Icc (-1 : ℝ) 1)
    (hs : Tendsto (fun T => centralSpike T (u T)) atTop (𝓝 l)) :
    Tendsto (fun T => complexPower T (u T)) atTop (𝓝 ((l + |c| : ℝ) : ℂ)) := by
  have he : Tendsto (fun T => complexPower T (u T) -
      ((centralSpike T (u T) + |u T| : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hden : 0 < |l| + 3 := by positivity
    have hδ := div_pos hε hden
    filter_upwards [h (ε / (|l| + 3)) hδ, hb,
      hs.eventually_le_const (show l < l + 1 by linarith)] with T hT hm hS
    rw [dist_zero_right]
    calc
      _ ≤ (ε / (|l| + 3)) * (centralSpike T (u T) + 1) := hT _ hm
      _ < (ε / (|l| + 3)) * (|l| + 3) :=
        mul_lt_mul_of_pos_left (by linarith [le_abs_self l]) hδ
      _ = ε := div_mul_cancel₀ _ hden.ne'
  have hm := (Complex.continuous_ofReal.tendsto (l + |c|)).comp (hs.add hu.abs)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using he.add hm


/-- Pointwise limit of the actual complex-pair statistic from the published unit-band estimate. -/
theorem complexPower_tendsto_at_positive (h : DyadicComplexUnitEstimate)
    {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun T => complexPower T (u T)) atTop (𝓝 (c : ℂ)) := by
  have hb := hu.eventually (Icc_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)
  simpa only [zero_add, abs_of_pos hc] using complexPower_on_band_of_spike h hu hb
    (centralSpike_tendsto_at_positive hc hu)

/-- Changing both character signs does not change either power. -/
theorem rawPower_even {T : ℝ} (hT : 1 ≤ T) (u : ℝ) : rawPower T (-u) = rawPower T u := by
  classical
  rw [rawPower_eq_pair_sum hT, rawPower_eq_pair_sum hT]
  have he (i j : Occ T) :
      ZeroOrdinate.phase (-u * Real.log T) (i.1.val.im - j.1.val.im) =
      ZeroOrdinate.phase (u * Real.log T) (j.1.val.im - i.1.val.im) := by
    unfold ZeroOrdinate.phase
    rw [show -u * Real.log T * (i.1.val.im - j.1.val.im) =
      u * Real.log T * (j.1.val.im - i.1.val.im) by ring]
  simp_rw [he]
  rw [Finset.sum_comm]

theorem complexPower_even (T u : ℝ) : complexPower T (-u) = complexPower T u := by
  classical
  have he (ρ σ : ℂ) : complexPairTerm (-u * Real.log T) ρ σ =
      complexPairTerm (u * Real.log T) σ ρ := by
    simp only [complexPairTerm, neg_mul, Complex.ofReal_neg, show ρ - σ = -(σ - ρ) by ring,
      mul_neg, neg_neg, neg_sq]
  unfold complexPower
  simp_rw [he]
  rw [Finset.sum_comm]

/-- All fixed signed Fourier characters with nonzero limiting frequency in the open unit band. -/
theorem complexPower_tendsto_character (h : DyadicComplexUnitEstimate)
    {p q : ℝ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ)
    (h0 : 0 < |(m : ℝ) * a + (n : ℝ) * b|) (h1 : |(m : ℝ) * a + (n : ℝ) * b| < 1) :
    Tendsto (fun T => complexPower T (((m : ℝ) * Real.log (p T) +
      (n : ℝ) * Real.log (q T)) / Real.log T)) atTop
        (𝓝 ((|(m : ℝ) * a + (n : ℝ) * b| : ℝ) : ℂ)) := by
  have hv := (joint_ratio_frequency_tendsto hp hq m n).abs
  apply (complexPower_tendsto_at_positive h h0 h1 hv).congr'
  refine Eventually.of_forall fun T => ?_
  let u := ((m : ℝ) * Real.log (p T) + (n : ℝ) * Real.log (q T)) / Real.log T
  change complexPower T |u| = complexPower T u
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, complexPower_even]

/-- With a prescribed closed band no global restriction on the two prime exponents is needed. -/
theorem complexPower_character_on_closed_band (h : DyadicComplexUnitEstimate)
    {p q : ℝ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ)
    (h0 : 0 < |(m : ℝ) * a + (n : ℝ) * b|)
    (hb : ∀ᶠ T : ℝ in atTop, characterFrequency T (p T) (q T) m n ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun T => complexPower T (characterFrequency T (p T) (q T) m n)) atTop
      (𝓝 ((|(m : ℝ) * a + (n : ℝ) * b| : ℝ) : ℂ)) := by
  let u := fun T => characterFrequency T (p T) (q T) m n
  have hu : Tendsto u atTop (𝓝 ((m : ℝ) * a + (n : ℝ) * b)) :=
    joint_ratio_frequency_tendsto hp hq m n
  have hs := centralSpike_tendsto_at_positive h0 hu.abs
  have hs' : Tendsto (fun T => centralSpike T (u T)) atTop (𝓝 0) := by
    apply hs.congr'
    refine Eventually.of_forall fun T => ?_
    change Real.log T * Real.exp (-2 * abs (Real.log T * abs (u T))) =
      Real.log T * Real.exp (-2 * |Real.log T * u T|)
    simp only [abs_mul, abs_abs]
  simpa only [zero_add] using complexPower_on_band_of_spike h hu hb hs'

/-- All orders are available for testing. At a fixed height some orders always lie outside. -/
theorem exists_positive_order_outside {T : ℝ} (ht : 1 < T) {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ∃ k : ℕ, characterFrequency T p q k 0 ∉ Icc (-1 : ℝ) 1 := by
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log T / Real.log p)
  refine ⟨k, ?_⟩
  intro hb
  have h1 := hb.2
  change ((↑(k : ℤ) : ℝ) * Real.log p + (↑(0 : ℤ) : ℝ) * Real.log q) / Real.log T ≤ 1 at h1
  push_cast at h1
  simp only [zero_mul, add_zero, div_le_iff₀ (Real.log_pos ht), one_mul] at h1
  linarith [(div_lt_iff₀ hP).mp hk]

private theorem sum_copies (s : Finset ℂ) (g : ℂ → ℝ) :
    (∑ i : (z : {z // z ∈ s}) × Fin (zeroMult z.val), g i.1.val) =
      ∑ z ∈ s, (zeroMult z : ℝ) * g z := by
  classical
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact Finset.sum_attach s (fun z => (zeroMult z : ℝ) * g z)

private theorem dyadic_row_le_full {T : ℝ} (hT : 0 ≤ T) (y : ℝ) :
    (∑ j : Occ T, cauchyWeight (y - j.1.val.im)) ≤
      ∑ j : Copies (2 * T), cauchyWeight (y - copyOrdinate (2 * T) j) := by
  classical
  let g := fun z : ℂ => cauchyWeight (y - z.im)
  change (∑ j : Occ T, g j.1.val) ≤ ∑ j : Copies (2 * T), g j.1.val
  rw [sum_copies (zerosIn_finite T (2 * T)).toFinset g, sum_copies (cutoff (2 * T)) g]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    have hh := (zerosIn_finite T (2 * T)).mem_toFinset.mp hz
    exact mem_cutoff.mpr ⟨hh.1, lt_of_le_of_lt hT hh.2.1, hh.2.2⟩
  · intro z _ _
    exact mul_nonneg (Nat.cast_nonneg _) (cauchyWeight_nonneg _)

private theorem zero_complex_kernel_le {ρ σ : ℂ} (hρ : IsNontrivialZero ρ)
    (hσ : IsNontrivialZero σ) :
    ‖complexPairTerm 0 ρ σ‖ ≤ 2 * cauchyWeight (ρ.im - σ.im) := by
  let z : ℂ := 4 - (ρ - σ) ^ 2
  have hr : z.re = 4 - (ρ.re - σ.re) ^ 2 + (ρ.im - σ.im) ^ 2 := by
    simp [z, pow_two, Complex.mul_re]
    ring
  have ha : |ρ.re - σ.re| ≤ 1 := abs_le.mpr
    ⟨by linarith [hρ.2.1, hσ.2.2], by linarith [hρ.2.2, hσ.2.1]⟩
  have ha2 : (ρ.re - σ.re) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hzn := Complex.re_le_norm z
  rw [hr] at hzn
  have hzp : 0 < ‖z‖ := by nlinarith [sq_nonneg (ρ.im - σ.im)]
  have hcomp : 4 + (ρ.im - σ.im) ^ 2 ≤ 2 * ‖z‖ := by nlinarith [sq_nonneg (ρ.im - σ.im)]
  have he : ‖complexPairTerm 0 ρ σ‖ = 4 / ‖z‖ := by simp [complexPairTerm, z]
  rw [he, cauchyWeight, ← mul_div_assoc, div_le_div_iff₀ hzp (by positivity)]
  nlinarith only [hcomp]

private theorem physical_complex_kernel_le {ρ σ : ℂ} (hρ : IsNontrivialZero ρ)
    (hσ : IsNontrivialZero σ) (v : ℝ) :
    ‖complexPairTerm v ρ σ‖ ≤ (2 * Real.exp |v|) * cauchyWeight (ρ.im - σ.im) := by
  have ha : |ρ.re - σ.re| ≤ 1 := abs_le.mpr
    ⟨by linarith [hρ.2.1, hσ.2.2], by linarith [hρ.2.2, hσ.2.1]⟩
  have hv : v * (ρ.re - σ.re) ≤ |v| := by
    calc
      _ ≤ |v * (ρ.re - σ.re)| := le_abs_self _
      _ ≤ |v| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg v)
  have he : ‖Complex.exp ((v : ℂ) * (ρ - σ))‖ ≤ Real.exp |v| := by
    rw [Complex.norm_exp]
    simpa [Complex.mul_re] using Real.exp_le_exp.mpr hv
  have eqv : complexPairTerm v ρ σ =
      Complex.exp ((v : ℂ) * (ρ - σ)) * complexPairTerm 0 ρ σ := by simp [complexPairTerm]
  rw [eqv, norm_mul]
  calc
    _ ≤ Real.exp |v| * (2 * cauchyWeight (ρ.im - σ.im)) :=
      mul_le_mul he (zero_complex_kernel_le hρ hσ) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- One Cauchy-row constant bounds all physical frequencies and all sharp dyadic blocks. -/
theorem exists_complexPower_physical_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ v T : ℝ, 1 ≤ T → ∀ u : ℝ, u * Real.log T = v →
      ‖complexPower T u‖ ≤ (2 * Real.exp |v|) * C * Real.log (2 * T + 3) := by
  classical
  obtain ⟨C, hC, hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨C,hC,?_⟩
  intro v
  let P := 2 * Real.exp |v|
  have hP : 0 < P := by dsimp [P]; positivity
  intro T hT u huv
  have hz (i : Occ T) : IsNontrivialZero i.1.val :=
    ((zerosIn_finite T (2 * T)).mem_toFinset.mp i.1.property).1
  have hr (i : Occ T) : ‖∑ j : Occ T, complexPairTerm v i.1.val j.1.val‖ ≤
      P * C * Real.log (2 * T + 3) := by
    calc
      _ ≤ ∑ j : Occ T, ‖complexPairTerm v i.1.val j.1.val‖ := _root_.norm_sum_le _ _
      _ ≤ ∑ j : Occ T, P * cauchyWeight (i.1.val.im - j.1.val.im) :=
        Finset.sum_le_sum fun j _ => physical_complex_kernel_le (hz i) (hz j) v
      _ = P * (∑ j : Occ T, cauchyWeight (i.1.val.im - j.1.val.im)) :=
        (Finset.mul_sum ..).symm
      _ ≤ P * (C * Real.log (2 * T + 3)) :=
        mul_le_mul_of_nonneg_left ((dyadic_row_le_full (by linarith) _).trans
          (hrow (2 * T) (by linarith) _)) hP.le
      _ = _ := by ring
  have hlog : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  unfold complexPower
  simp only [huv, norm_div]
  have hn : ‖(Ncount T (2 * T) : ℂ)‖ = (Ncount T (2 * T) : ℝ) := by simp
  rw [hn]
  by_cases hD : Ncount T (2 * T) = 0
  · simp only [hD, Nat.cast_zero, div_zero]
    positivity
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))).2
    calc
      _ ≤ ∑ i : Occ T, ‖∑ j : Occ T, complexPairTerm v i.1.val j.1.val‖ :=
        _root_.norm_sum_le _ _
      _ ≤ ∑ _i : Occ T, P * C * Real.log (2 * T + 3) := Finset.sum_le_sum fun i _ => hr i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, card_windowCopies, nsmul_eq_mul]
        ring

/-- The fixed physical-frequency estimate follows from the uniform envelope. -/
theorem exists_complexPower_fixed_physical_bound (v : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ u : ℝ, u * Real.log T = v →
      ‖complexPower T u‖ ≤ K * Real.log (2 * T + 3) := by
  obtain ⟨C,hC,h⟩ := exists_complexPower_physical_envelope
  exact ⟨2 * Real.exp |v| * C, by positivity, h v⟩

theorem exists_complexPower_zero_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ‖complexPower T 0‖ ≤ K * Real.log (2 * T + 3) := by
  obtain ⟨K, hK, h⟩ := exists_complexPower_fixed_physical_bound 0
  exact ⟨K, hK, fun T ht => h T ht 0 (zero_mul _)⟩

theorem rawPower_zero {T : ℝ} (hT : 1 ≤ T) : rawPower T 0 = (Ncount T (2 * T) : ℂ) := by
  rw [rawPower_eq_pair_sum hT]
  simp only [ZeroOrdinate.phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    Finset.sum_const, Finset.card_univ, card_windowCopies, nsmul_eq_mul, mul_one]
  by_cases h : (Ncount T (2 * T) : ℂ) = 0
  · simp [h]
  · field_simp

/-- The literal (0,0) mode is a counterexample, independent of any hypothesis on zeros. -/
theorem zero_mode_difference_tendsto_atTop :
    Tendsto (fun T : ℝ => (rawPower T 0 - complexPower T 0).re) atTop atTop := by
  obtain ⟨K, hK, hB⟩ := exists_complexPower_zero_bound
  obtain ⟨d, D, hd, _, hm⟩ := dyadic_mass_bounds
  apply tendsto_atTop.2
  intro b
  filter_upwards [hm, eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop ((max b 0 + 2 * K) / d)] with T hM ht hl hb
  have ht0 : 0 < T := by linarith
  have hL : Real.log (2 * T + 3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by positivity) (by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ T + 1 by linarith)])
      _ = _ := by rw [Real.log_mul ht0.ne' ht0.ne']; ring
  have hu := (Complex.re_le_norm (complexPower T 0)).trans
    ((hB T (by linarith)).trans (mul_le_mul_of_nonneg_left hL hK.le))
  have hdT := (div_le_iff₀ hd).mp hb
  have hcoeff : max b 0 ≤ d * T - 2 * K := by linarith
  have hpos := le_max_right b (0 : ℝ)
  have hg : max b 0 ≤ (d * T - 2 * K) * Real.log T :=
    hcoeff.trans (le_mul_of_one_le_right (by linarith) hl)
  rw [Complex.sub_re, rawPower_zero (by linarith), Complex.natCast_re]
  have hdM : d * T * Real.log T ≤ (Ncount T (2 * T) : ℝ) := hM.1
  linarith only [le_max_left b 0, hg, hu, hdM]

#print axioms zero_mode_difference_tendsto_atTop
#print axioms complexPower_tendsto_character
end RiemannResearch.Analysis.DyadicSignedPairRemainder
