/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContourSplit
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.MontgomeryHorizontalTransfer
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The signed dyadic remainder for pair correlation

For the actual zero occurrences in (T,2T], pair the signed prime count with
the same physical phase at both endpoints. Fourier inversion retains every
distinct-label tie. The sum of the inner and outer frequency integrals is
identified before any estimate. The unconditional explicit-formula comparison
of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, arXiv:2501.14545v3,
Section 3 (3.1)--(3.2), concerns the complex zero differences on the unit
band. Its limiting statement and the physical sine pair limit are distinguished
below. The all-test cancellation for actual ordinates remains open.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators ComplexConjugate Topology FourierTransform SchwartzMap ContDiff
open scoped RealInnerProductSpace
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open MontgomeryPrimeTrace PrimeCountingWindow ActualZeroOrdinate MontgomeryLocalMass
  MontgomeryHorizontalTransfer DyadicZeroWasserstein

/-- The signed inclusive count is paired with the same physical frequency at both ends. -/
def contourAmplitude (T v : ℝ) : ℂ :=
  ordinateAbelAmplitude (primePrefix 1) (2 * T) v - ordinateAbelAmplitude (primePrefix 1) T v

theorem contourAmplitude_eq_ordinate_sum {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    contourAmplitude T v = ∑ i : Occ T, ZeroOrdinate.phase v i.1.val.im := by
  classical
  rw [contourAmplitude, ordinateAbelAmplitude_primePrefix (show 1 ≤ 2 * T by linarith),
    ordinateAbelAmplitude_primePrefix hT, ordinateSum, ordinateSum,
    sum_sub_eq_window_sum _ _ (by linarith : 0 ≤ T) (by linarith : T ≤ 2 * T)]
  simp only [Occ, WindowCopies, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact (Finset.sum_attach _ (fun z : ℂ => (zeroMult z : ℂ) * ZeroOrdinate.phase v z.im)).symm

/-- Unfolded difference of two occurrence labels in the same dyadic block. -/
def gap (T : ℝ) (i j : Occ T) : ℝ :=
  (Real.log T / (2 * Real.pi)) * (i.1.val.im - j.1.val.im)

/-- The ordered factorial statistic divides by the number of actual anchors. -/
def pairTest (T : ℝ) (f : ℝ → ℂ) : ℂ := by
  classical
  exact (∑ i : Occ T, ∑ j ∈ Finset.univ.erase i, f (gap T i j)) / (Ncount T (2 * T) : ℂ)

/-- The squared modulus of the dyadic amplitude, normalized by the actual count. -/
def rawPower (T u : ℝ) : ℂ :=
  let z := contourAmplitude T (u * Real.log T)
  z * conj z / (Ncount T (2 * T) : ℂ)

theorem rawPower_eq_norm_sq (T u : ℝ) : rawPower T u =
    ((‖contourAmplitude T (u * Real.log T)‖ ^ 2 : ℝ) : ℂ) / (Ncount T (2 * T) : ℂ) := by
  simp [rawPower, Complex.mul_conj, Complex.sq_norm]

theorem rawPower_eq_pair_sum {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    rawPower T u = (∑ i : Occ T, ∑ j : Occ T,
      ZeroOrdinate.phase (u * Real.log T) (i.1.val.im - j.1.val.im)) / (Ncount T (2 * T) : ℂ) := by
  classical
  dsimp only [rawPower]
  rw [contourAmplitude_eq_ordinate_sum hT, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MontgomeryPoisson.phase_mul_conj]

private theorem phase_linear_combination (a b d : ℝ) (m n : ℤ) :
    ZeroOrdinate.phase ((m : ℝ) * a + (n : ℝ) * b) d =
      ZeroOrdinate.phase a d ^ m * ZeroOrdinate.phase b d ^ n := by
  unfold ZeroOrdinate.phase
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The (m,n) character of the two prime phase ratios reads a single unfolded frequency.
The identity also holds for arbitrary positive integer bases. -/
theorem rawPower_joint_ratio_mode {T : ℝ} (hT : 1 < T) (p q : ℕ) (m n : ℤ) :
    rawPower T (((m : ℝ) * Real.log p + (n : ℝ) * Real.log q) / Real.log T) =
    (∑ i : Occ T, ∑ j : Occ T,
      ZeroOrdinate.phase (Real.log p) (i.1.val.im - j.1.val.im) ^ m *
      ZeroOrdinate.phase (Real.log q) (i.1.val.im - j.1.val.im) ^ n) /
        (Ncount T (2 * T) : ℂ) := by
  rw [rawPower_eq_pair_sum hT.le, div_mul_cancel₀ _ (Real.log_pos hT).ne']
  simp_rw [phase_linear_combination]

theorem joint_ratio_frequency_tendsto {p q : ℝ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun T => Real.log (p T) / Real.log T) atTop (𝓝 a))
    (hq : Tendsto (fun T => Real.log (q T) / Real.log T) atTop (𝓝 b)) (m n : ℤ) :
    Tendsto (fun T => ((m : ℝ) * Real.log (p T) + (n : ℝ) * Real.log (q T)) / Real.log T)
      atTop (𝓝 ((m : ℝ) * a + (n : ℝ) * b)) := by
  simpa only [add_div, mul_div_assoc] using (hp.const_mul (m : ℝ)).add (hq.const_mul (n : ℝ))

/-- The comparison retains the complete complex zero difference on both indices. -/
def complexPower (T u : ℝ) : ℂ :=
  (∑ i : Occ T, ∑ j : Occ T,
    complexPairTerm (u * Real.log T) i.1.val j.1.val) / (Ncount T (2 * T) : ℂ)

theorem continuous_complexPower (T : ℝ) : Continuous (complexPower T) := by
  unfold complexPower complexPairTerm
  fun_prop

private theorem phase_char (T d u : ℝ) : ZeroOrdinate.phase (u * Real.log T) d =
    (Real.fourierChar (Real.log T / (2 * Real.pi) * d * u) : ℂ) := by
  have he : u * Real.log T * d = 2 * Real.pi * (Real.log T / (2 * Real.pi) * d * u) := by
    field_simp [Real.pi_ne_zero]
  simp only [ZeroOrdinate.phase, Real.fourierChar_apply]
  rw [he]

private theorem phase_pairing (f : 𝓢(ℝ, ℂ)) (T d : ℝ) :
    let k := fun u : ℝ => (𝓕 f) u * ZeroOrdinate.phase (u * Real.log T) d
    Integrable k ∧ (∫ u, k u) = f (Real.log T / (2 * Real.pi) * d) := by
  let y := Real.log T / (2 * Real.pi) * d
  let g : ℝ → ℂ := ⇑(𝓕 f : 𝓢(ℝ, ℂ))
  let P := fun u : ℝ => Real.fourierChar (y * u) • g u
  have hi : Integrable P := by
    simpa [P, Real.inner_apply] using
      (Real.fourierIntegral_convergent_iff (-y)).mpr (𝓕 f).integrable
  have hv : (∫ u, P u) = f y := by
    have he : f y = (𝓕⁻ g : ℝ → ℂ) y :=
      (congrArg (fun h : 𝓢(ℝ, ℂ) => h y) (FourierTransform.fourierInv_fourier_eq f)).symm.trans
        (congrFun (SchwartzMap.fourierInv_coe (𝓕 f)) y)
    rw [he, Real.fourierInv_eq]
    rfl
  have eqf : (fun u : ℝ => (𝓕 f) u * ZeroOrdinate.phase (u * Real.log T) d) = P := by
    funext u
    simp [P, y, g, phase_char, Circle.smul_def, smul_eq_mul, mul_comm]
  dsimp only
  rw [eqf]
  exact ⟨hi, hv⟩

private theorem complete_pairing {T : ℝ} (hT : 1 ≤ T) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun u => (𝓕 f) u * rawPower T u) ∧
    (∫ u, (𝓕 f) u * rawPower T u) =
      (∑ i : Occ T, ∑ j : Occ T, f (gap T i j)) / (Ncount T (2 * T) : ℂ) := by
  classical
  let K := fun (i j : Occ T) (u : ℝ) =>
    (𝓕 f) u * ZeroOrdinate.phase (u * Real.log T) (i.1.val.im - j.1.val.im)
  have hK (i j : Occ T) : Integrable (K i j) := (phase_pairing f T _).1
  have hr (i : Occ T) : Integrable (fun u => ∑ j : Occ T, K i j u) :=
    integrable_finsetSum _ (fun j _ => hK i j)
  have he (u : ℝ) : (𝓕 f) u * rawPower T u =
      (∑ i : Occ T, ∑ j : Occ T, K i j u) / (Ncount T (2 * T) : ℂ) := by
    rw [rawPower_eq_pair_sum hT]
    simp only [← mul_div_assoc, Finset.mul_sum, K]
  simp_rw [he]
  constructor
  · exact (integrable_finsetSum _ (fun i _ => hr i)).div_const _
  · rw [integral_div, integral_finsetSum _ (fun i _ => hr i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hK i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (phase_pairing f T _).2

private theorem pairTest_eq_complete_sub {T : ℝ} (hN : 0 < Ncount T (2 * T)) (f : ℝ → ℂ) :
    pairTest T f = (∑ i : Occ T, ∑ j : Occ T, f (gap T i j)) / (Ncount T (2 * T) : ℂ) -
      f 0 := by
  classical
  have hr (i : Occ T) :
      (∑ j ∈ Finset.univ.erase i, f (gap T i j)) + f 0 = ∑ j : Occ T, f (gap T i j) := by
    simpa only [gap, sub_self, mul_zero] using
      Finset.sum_erase_add (s := Finset.univ) (fun j : Occ T => f (gap T i j)) (Finset.mem_univ i)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Occ T))) rfl (fun i _ => hr i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_windowCopies,
    nsmul_eq_mul] at h
  have hn : (Ncount T (2 * T) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold pairTest
  rw [← h, add_div]
  field_simp [hn]
  ring

/-- Exact Fourier reversal of the signed dyadic amplitude. Only equal labels are removed. -/
theorem fourier_reversal {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T)) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun u => (𝓕 f) u * (rawPower T u - 1)) ∧
      (∫ u, (𝓕 f) u * (rawPower T u - 1)) = pairTest T f := by
  obtain ⟨hi, hv⟩ := complete_pairing hT f
  have hz := (phase_pairing f T 0).2
  simp only [ZeroOrdinate.phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one] at hz
  simp only [mul_sub, mul_one]
  refine ⟨hi.sub (𝓕 f).integrable, ?_⟩
  rw [integral_sub hi (𝓕 f).integrable, hv, hz, pairTest_eq_complete_sub hN]

/-- Contribution of the published complex-zero comparison on the closed unit band. -/
def unitBandReading (T : ℝ) (f : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ u in Icc (-1 : ℝ) 1, (𝓕 f) u * (complexPower T u - 1)

/-- The two signed integrals defining the remainder in the question. -/
def remainder (T : ℝ) (f : 𝓢(ℝ, ℂ)) : ℂ :=
  (∫ u in Icc (-1 : ℝ) 1, (𝓕 f) u * (rawPower T u - complexPower T u)) +
  ∫ u in (Icc (-1 : ℝ) 1)ᶜ, (𝓕 f) u * (rawPower T u - 1)

/-- The unit band and its complement are combined with their signs before comparison. -/
theorem signed_remainder_eq {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T)) (f : 𝓢(ℝ, ℂ)) :
    remainder T f = pairTest T f - unitBandReading T f := by
  let A := fun u : ℝ => (𝓕 f) u * (rawPower T u - 1)
  let G := fun u : ℝ => (𝓕 f) u * (complexPower T u - 1)
  obtain ⟨hA, hpair⟩ := fourier_reversal hT hN f
  have hG : IntegrableOn G (Icc (-1 : ℝ) 1) :=
    ((𝓕 f).continuous.mul ((continuous_complexPower T).sub continuous_const)).integrableOn_Icc
  have e : (fun u : ℝ => (𝓕 f) u * (rawPower T u - complexPower T u)) = fun u => A u - G u := by
    funext u
    dsimp [A, G]
    ring
  rw [remainder, e, integral_sub hA.integrableOn hG, ← hpair, unitBandReading]
  change (∫ u in Icc (-1 : ℝ) 1, A u) - (∫ u in Icc (-1 : ℝ) 1, G u) +
    (∫ u in (Icc (-1 : ℝ) 1)ᶜ, A u) = (∫ u, A u) - ∫ u in Icc (-1 : ℝ) 1, G u
  rw [← integral_add_compl (s := Icc (-1 : ℝ) 1) measurableSet_Icc hA]
  abel

private theorem eventually_valid : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ 0 < Ncount T (2 * T) := by
  obtain ⟨c, C, hc, _, hb⟩ := dyadic_mass_bounds
  filter_upwards [eventually_ge_atTop (2 : ℝ), hb] with T hT hm
  refine ⟨by linarith, ?_⟩
  have hp : 0 < c * T * Real.log T :=
    mul_pos (mul_pos hc (by linarith)) (Real.log_pos (by linarith))
  have hn : (0 : ℝ) < (Ncount T (2 * T) : ℝ) := hp.trans_le hm.1
  exact_mod_cast hn

/-- No separate convergence of the two terms of the remainder is required. -/
theorem remainder_tendsto_iff {f : 𝓢(ℝ, ℂ)} {v : ℂ}
    (hband : Tendsto (fun T => unitBandReading T f) atTop (𝓝 v)) :
    Tendsto (fun T => remainder T f) atTop (𝓝 0) ↔
      Tendsto (fun T => pairTest T f) atTop (𝓝 v) := by
  have he : (fun T => remainder T f) =ᶠ[atTop] (fun T => pairTest T f - unitBandReading T f) := by
    filter_upwards [eventually_valid] with T h using signed_remainder_eq h.1 h.2 f
  constructor
  · intro h
    have ha := (h.congr' he).add hband
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using ha
  · intro h
    exact ((by simpa only [sub_self] using h.sub hband :
      Tendsto (fun T => pairTest T f - unitBandReading T f) atTop (𝓝 0))).congr' he.symm

private theorem complexPower_neg (T u : ℝ) : complexPower T (-u) = complexPower T u := by
  classical
  have he (ρ σ : ℂ) : complexPairTerm (-u * Real.log T) ρ σ =
      complexPairTerm (u * Real.log T) σ ρ := by
    simp only [complexPairTerm, neg_mul, Complex.ofReal_neg, show ρ - σ = -(σ - ρ) by ring,
      mul_neg, neg_neg, neg_sq]
  unfold complexPower
  simp_rw [he]
  rw [Finset.sum_comm]

private theorem fourier_odd (f : 𝓢(ℝ, ℂ)) (hf : ∀ x, f (-x) = -f x) (u : ℝ) :
    (𝓕 f) (-u) = -(𝓕 f) u := by
  change (𝓕 (fun x : ℝ => f x)) (-u) = -(𝓕 (fun x : ℝ => f x)) u
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg,
    Real.fourier_eq, Real.fourier_eq]
  simp only [hf, smul_neg, integral_neg]

private theorem unitBandReading_eq_zero_of_odd (T : ℝ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ x, f (-x) = -f x) : unitBandReading T f = 0 := by
  let g := fun u : ℝ => (𝓕 f) u * (complexPower T u - 1)
  have hg (u : ℝ) : g (-u) = -g u := by simp [g, fourier_odd f hf, complexPower_neg]
  have he := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ)) (f := g)
  simp only [hg, intervalIntegral.integral_neg, neg_neg] at he
  change (∫ u in Icc (-1 : ℝ) 1, g u) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  linear_combination (-1 / 2 : ℂ) * he

private theorem pairTest_eq_zero_of_odd {T : ℝ} (hN : 0 < Ncount T (2 * T))
    (f : ℝ → ℂ) (hf : ∀ x, f (-x) = -f x) : pairTest T f = 0 := by
  classical
  have h0 := hf 0
  simp only [neg_zero] at h0
  have hf0 : f 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0
  have hg (i j : Occ T) : gap T j i = -gap T i j := by unfold gap; ring
  have he : (∑ i : Occ T, ∑ j : Occ T, f (gap T i j)) =
      -(∑ i : Occ T, ∑ j : Occ T, f (gap T i j)) := by
    calc
      _ = ∑ i : Occ T, ∑ j : Occ T, f (gap T j i) := Finset.sum_comm
      _ = ∑ i : Occ T, ∑ j : Occ T, -f (gap T i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hg i j, hf]
      _ = _ := by simp
  have hv : (∑ i : Occ T, ∑ j : Occ T, f (gap T i j)) = 0 := by
    linear_combination (1 / 2 : ℂ) * he
  simp [pairTest_eq_complete_sub hN, hv, hf0]

/-- Odd tests cancel at finite height, including zero gaps of different labels. -/
theorem remainder_eq_zero_of_odd {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T))
    (f : 𝓢(ℝ, ℂ)) (hf : ∀ x, f (-x) = -f x) : remainder T f = 0 := by
  rw [signed_remainder_eq hT hN, pairTest_eq_zero_of_odd hN f hf,
    unitBandReading_eq_zero_of_odd T f hf, sub_self]

/-- Unconditional specialization to actual smooth compactly supported odd tests. -/
theorem compact_odd_remainder_tendsto (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (hf : ∀ x, f (-x) = -f x) :
    Tendsto (fun T => remainder T (hc.toSchwartzMap hs)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_valid] with T h
  exact (remainder_eq_zero_of_odd h.1 h.2 (hc.toSchwartzMap hs) hf).symm

/-- Subtraction is performed after both frequency ranges have been combined. -/
theorem remainder_sub {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T))
    (f g : 𝓢(ℝ, ℂ)) : remainder T (f - g) = remainder T f - remainder T g := by
  classical
  have hp : pairTest T (f - g : 𝓢(ℝ, ℂ)) = pairTest T f - pairTest T g := by
    unfold pairTest
    simp only [sub_apply, Finset.sum_sub_distrib, sub_div]
  have hi (k : 𝓢(ℝ, ℂ)) :
      IntegrableOn (fun u => (𝓕 k) u * (complexPower T u - 1)) (Icc (-1 : ℝ) 1) :=
    ((𝓕 k).continuous.mul ((continuous_complexPower T).sub continuous_const)).integrableOn_Icc
  have hs (u : ℝ) : (𝓕 (f - g)) u = (𝓕 f) u - (𝓕 g) u := by
    change (𝓕 (fun x : ℝ => f x - g x)) u =
      (𝓕 (fun x : ℝ => f x)) u - (𝓕 (fun x : ℝ => g x)) u
    simp only [Real.fourier_eq, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff u).mpr f.integrable)
      ((Real.fourierIntegral_convergent_iff u).mpr g.integrable)
  have hb : unitBandReading T (f - g) = unitBandReading T f - unitBandReading T g := by
    unfold unitBandReading
    simp only [hs, sub_mul]
    exact integral_sub (hi f) (hi g)
  rw [signed_remainder_eq hT hN, signed_remainder_eq hT hN f,
    signed_remainder_eq hT hN g, hp, hb]
  abel

/-- Two tests with the same even part have exactly the same signed remainder. -/
theorem remainder_eq_of_same_even_part {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T))
    (f g : 𝓢(ℝ, ℂ)) (he : ∀ x, f x + f (-x) = g x + g (-x)) :
    remainder T f = remainder T g := by
  have ho (x : ℝ) : (f - g) (-x) = -(f - g) x := by
    simp only [sub_apply]
    linear_combination he x
  have h := remainder_eq_zero_of_odd hT hN (f - g) ho
  rwa [remainder_sub hT hN, sub_eq_zero] at h

/-- It is necessary and sufficient to establish the signed limit on even compact smooth tests. -/
theorem compact_all_iff_even :
    (∀ (f : ℝ → ℂ) (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f),
      Tendsto (fun T => remainder T (hc.toSchwartzMap hs)) atTop (𝓝 0)) ↔
    (∀ (f : ℝ → ℂ) (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f),
      (∀ x, f (-x) = f x) →
      Tendsto (fun T => remainder T (hc.toSchwartzMap hs)) atTop (𝓝 0)) := by
  refine ⟨fun h f hc hs _ => h f hc hs, ?_⟩
  intro h f hc hs
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x => -x, invFun := fun x => -x, left_inv := neg_neg, right_inv := neg_neg,
      continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }
  let g : ℝ → ℂ := fun x => (1 / 2 : ℂ) * (f x + f (-x))
  have hc' : HasCompactSupport g := by
    change HasCompactSupport ((fun _ : ℝ => (1 / 2 : ℂ)) * (f + f ∘ e))
    exact (hc.add (hc.comp_homeomorph e)).mul_left
  have hs' : ContDiff ℝ ∞ g := contDiff_const.mul (hs.add (hs.comp contDiff_id.neg))
  have he (x : ℝ) : g (-x) = g x := by simp only [g, neg_neg]; ring
  apply (h g hc' hs' he).congr'
  filter_upwards [eventually_valid] with T hT
  apply remainder_eq_of_same_even_part hT.1 hT.2
  intro x
  change g x + g (-x) = f x + f (-x)
  rw [he]
  dsimp only [g]
  ring

/-- Dyadic differences of the inclusive horizontal argument and the smooth contour density. -/
def horizontalAmplitude (T v : ℝ) : ℂ :=
  ordinateAbelAmplitude inclusiveHorizontalArgument (2 * T) v -
    ordinateAbelAmplitude inclusiveHorizontalArgument T v

def bulkAmplitude (T v : ℝ) : ℂ :=
  ∫ t in T..2 * T, ZeroOrdinate.phase v t * (bandBulkDensity t : ℂ)

theorem contourAmplitude_eq_horizontal_add_bulk {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    contourAmplitude T v = horizontalAmplitude T v + bulkAmplitude T v := by
  let g := fun t => ZeroOrdinate.phase v t * (bandBulkDensity t : ℂ)
  have hg : Continuous g := by
    have hp : Continuous (ZeroOrdinate.phase v) := by unfold ZeroOrdinate.phase; fun_prop
    exact hp.mul (Complex.continuous_ofReal.comp continuous_bandBulkDensity)
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 1 T) (hg.intervalIntegrable T (2 * T))
  rw [contourAmplitude, ordinateAbelAmplitude_primePrefix (show 1 ≤ 2 * T by linarith),
    ordinateAbelAmplitude_primePrefix hT,
    ordinateSum_eq_horizontal_add_bulk (by linarith : 1 ≤ 2 * T),
    ordinateSum_eq_horizontal_add_bulk hT]
  change _ + (∫ t in (1 : ℝ)..2 * T, g t) - (_ + ∫ t in (1 : ℝ)..T, g t) =
    _ - _ + ∫ t in T..2 * T, g t
  rw [← he]
  abel

/-- Both mixed products retain their signs at every frequency, including beyond one. -/
theorem rawPower_contour_expansion {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    let H := horizontalAmplitude T (u * Real.log T)
    let V := bulkAmplitude T (u * Real.log T)
    rawPower T u = (H * conj H + H * conj V + V * conj H + V * conj V) /
      (Ncount T (2 * T) : ℂ) := by
  simp only [rawPower, contourAmplitude_eq_horizontal_add_bulk hT, map_add]
  ring

/-- One signed identity contains the two mixed contour products and the full frequency tail. -/
theorem signed_remainder_contour {T : ℝ} (hT : 1 ≤ T) (hN : 0 < Ncount T (2 * T))
    (f : 𝓢(ℝ, ℂ)) :
    let H := fun u => horizontalAmplitude T (u * Real.log T)
    let V := fun u => bulkAmplitude T (u * Real.log T)
    let D : ℂ := Ncount T (2 * T)
    remainder T f = (∫ u : ℝ, (𝓕 f) u *
      ((H u * conj (H u) + H u * conj (V u) + V u * conj (H u) + V u * conj (V u)) / D - 1)) -
      unitBandReading T f := by
  dsimp only
  rw [signed_remainder_eq hT hN, ← (fourier_reversal hT hN f).2]
  simp_rw [rawPower_contour_expansion hT]

/-- The sine second factorial density integrated against the original height test. -/
def sinePairing (f : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, f x * ((1 - Real.sinc (Real.pi * x)^2 : ℝ) : ℂ)

private theorem transformed_unit_tent (s : ℝ) :
    𝓕 (fun u : ℝ => (TentFourierIntegral.tent 1 u : ℂ)) s =
      ((Real.sinc (Real.pi * s)^2 : ℝ) : ℂ) := by
  rw [TentFourierIntegral.fourier_tent_eq_tentTransform 1 (by norm_num)]
  congr 1
  by_cases hs : s = 0
  · simp [MarkedFourierTail.tentTransform, hs]
  · rw [MarkedFourierTail.tentTransform, if_neg hs,
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hs)]
    simp

/-- The full constant term and the triangular Fourier correction, for arbitrary complex tests. -/
theorem sinePairing_eq_fourier_triangle (f : 𝓢(ℝ, ℂ)) :
    sinePairing f = (𝓕 f) 0 -
      ∫ u in Icc (-1 : ℝ) 1, (𝓕 f) u * ((1 - |u| : ℝ) : ℂ) := by
  let k := fun u : ℝ => (TentFourierIntegral.tent 1 u : ℂ)
  have hk : Integrable k := (TentFourierIntegral.tent_integrable 1).ofReal
  have hflip : (∫ u : ℝ, (𝓕 f) u * k u) = ∫ s : ℝ, f s * (𝓕 k) s := by
    exact integral_fourier_mul_eq_of_integrable f.integrable hk
  have hkernel (s : ℝ) : (𝓕 k) s = ((Real.sinc (Real.pi * s)^2 : ℝ) : ℂ) :=
    transformed_unit_tent s
  have hz : (𝓕 f) 0 = ∫ s : ℝ, f s := by
    change 𝓕 (fun x : ℝ => f x) 0 = _
    simp [Real.fourier_eq]
  have hi : Integrable (fun s : ℝ => f s * ((Real.sinc (Real.pi * s)^2 : ℝ) : ℂ)) := by
    apply f.integrable.mul_bdd (c := 1)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id) |>.pow 2)).aestronglyMeasurable
    · filter_upwards with s
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi * s)) 2
  have hcut : (∫ u : ℝ, (𝓕 f) u * k u) =
      ∫ u in Icc (-1 : ℝ) 1, (𝓕 f) u * ((1 - |u| : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · have hu' : |u| ≤ 1 := abs_le.mpr hu
      simp [Set.indicator_of_mem hu, k, TentFourierIntegral.tent, max_eq_left (sub_nonneg.mpr hu')]
    · have hu' : 1 ≤ |u| := le_of_lt (lt_of_not_ge (fun h => hu (abs_le.mp h)))
      simp [Set.indicator_of_notMem hu, k, TentFourierIntegral.tent,
        max_eq_right (sub_nonpos.mpr hu')]
  rw [← hcut, hflip]
  simp_rw [hkernel]
  unfold sinePairing
  simp only [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
  rw [integral_sub f.integrable hi, hz]

/-- The weak complex-zero unit-band comparison from BGSTB is an explicit
external input here. Vanishing of the raw signed remainder for all tests is
then equivalent to the actual dyadic second factorial sine limit. -/
theorem compact_remainder_iff_sine (f : ℝ → ℂ) (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    (hband : Tendsto (fun T => unitBandReading T (hc.toSchwartzMap hs)) atTop
      (𝓝 ((𝓕 (hc.toSchwartzMap hs)) 0 -
        ∫ u in Icc (-1 : ℝ) 1, (𝓕 (hc.toSchwartzMap hs)) u * ((1 - |u| : ℝ) : ℂ)))) :
    Tendsto (fun T => remainder T (hc.toSchwartzMap hs)) atTop (𝓝 0) ↔
      Tendsto (fun T => pairTest T f) atTop (𝓝 (sinePairing f)) := by
  have hb := hband
  rw [← sinePairing_eq_fourier_triangle] at hb
  exact remainder_tendsto_iff hb

#print axioms contourAmplitude_eq_ordinate_sum
#print axioms rawPower_joint_ratio_mode
#print axioms rawPower_contour_expansion
#print axioms signed_remainder_eq
#print axioms signed_remainder_contour
#print axioms compact_odd_remainder_tendsto
#print axioms compact_all_iff_even
#print axioms compact_remainder_iff_sine

end RiemannResearch.Analysis.DyadicSignedPairRemainder
