import RiemannResearch.Analysis.SinePalmTripleRepulsion
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Two-sided sine-Palm gap probabilities and joint repulsion

The mixed CDF is the inclusion-exclusion difference of four Fredholm void
probabilities. The zero- and one-point terms cancel. The two-point term
integrates the squared Vandermonde and the factorial orders from three on
have total size O((a+b)^9). The Palm factorial-moment interpretation is
the one used in SignedPrimeTwoGapPalm, following Shirai and Takahashi.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SinePalmJointGap
open PrimeCountingWindow SinePalmRankTail SinePalmGapBlockSieve MontgomeryPositiveGap
open RiemannResearch.RH.Pareto.ResidueMellin

/-- Both adjacent gaps are at most their respective thresholds. -/
def jointGapCDF (a b : ℝ) : ℝ :=
  1 - palmTwoGapVoid a 0 - palmTwoGapVoid 0 b + palmTwoGapVoid a b

/-- The integrated three-point repulsion coefficient for left/right aspect ratios a,b. -/
def jointRepulsionCoefficient (a b : ℝ) : ℝ :=
  (Real.pi ^ 6 / 135) * (a ^ 5 * b ^ 3 / 15 + a ^ 4 * b ^ 4 / 8 + a ^ 3 * b ^ 5 / 15)

private def box (a b : ℝ) (k : ℕ) := Set.univ.pi (fun _ : Fin k => Ioc (-a) b)

private theorem box_measurable (a b : ℝ) (k : ℕ) : MeasurableSet (box a b k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem box_volume {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    volume.real (box a b k) = (a + b) ^ k := by
  simpa [Measure.real, box, sub_neg_eq_add, add_comm b a] using
    Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => -a) (b := fun _ => b) (fun _ => by linarith)

private theorem abs_le_width {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ Ioc (-a) b) :
    |x| ≤ a + b := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem moment_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    palmWindowMoment a b 0 = 1 := by
  unfold palmWindowMoment
  simp only [Matrix.det_isEmpty, Nat.factorial_zero, Nat.cast_one, div_one,
    setIntegral_const, smul_eq_mul, mul_one]
  simpa only [box, pow_zero] using box_volume ha hb 0

theorem palmTwoGapVoid_zero_zero : palmTwoGapVoid 0 0 = 1 := by
  unfold palmTwoGapVoid
  rw [tsum_eq_single 0]
  · simp [moment_zero (a := 0) (b := 0) le_rfl le_rfl]
  · intro k hk
    obtain ⟨hn, hu⟩ := palmWindowMoment_bounds (a := 0) (b := 0) le_rfl le_rfl k
    simp [hk] at hu
    rw [le_antisymm hu hn, mul_zero]

private theorem local_moment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < a + b) (k : ℕ) :
    palmWindowMoment a b k ≤ ((Real.pi ^ 2 / 3) * (a + b) ^ 3) ^ k / k.factorial := by
  let B := box a b k
  let f (z : Fin k → ℝ) := (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det
  let C := Real.pi ^ 2 / 3
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (C * (a + b) ^ 2) ^ k) B :=
    integrableOn_const (by simp [B, box, Real.volume_pi_Ioc])
  have hpt : ∀ᵐ z ∂(volume.restrict B), ‖f z‖ ≤ (C * (a + b) ^ 2) ^ k := by
    filter_upwards [ae_restrict_mem (box_measurable a b k)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f z from (reducedSineKernel_posSemidef z).det_nonneg)]
    exact reduced_det_le_abs_box_power hw z (fun i => abs_le_width ha hb (hz i (Set.mem_univ i)))
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B) hi hpt
  have hv : volume.real B = (a + b) ^ k := box_volume ha hb k
  rw [setIntegral_const, smul_eq_mul, hv, Real.norm_eq_abs] at h
  change (∫ z in B, f z) / _ ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [← mul_pow]
  congr 1
  dsimp [C]
  ring

private theorem tail_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < a + b)
    (h₁ : a + b ≤ 1) :
    |palmTwoGapVoid a b - (1 - (sineGapMass a + sineGapMass b) + palmWindowMoment a b 2)| ≤
      ((Real.pi ^ 2 / 3) ^ 3 * Real.exp (Real.pi ^ 2 / 3)) * (a + b) ^ 9 := by
  let C := Real.pi ^ 2 / 3
  let q (k : ℕ) := (-1 : ℝ) ^ k * palmWindowMoment a b k
  have hsum : Summable q := palmSignedSummable ha hb
  have ht : Summable (fun k => q (k + 3)) := (summable_nat_add_iff 3).mpr hsum
  have hg := (NormedSpace.expSeries_div_hasSum_exp C).mul_left (C ^ 3 * (a + b) ^ 9)
  have hdom (k : ℕ) : ‖q (k + 3)‖ ≤ (C ^ 3 * (a + b) ^ 9) * (C ^ k / k.factorial) := by
    rw [Real.norm_eq_abs]
    simp only [q, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (palmWindowMoment_bounds ha hb (k + 3)).1]
    refine (local_moment ha hb hw (k + 3)).trans ?_
    change (C * (a + b) ^ 3) ^ (k + 3) / ((k + 3).factorial : ℝ) ≤ _
    rw [mul_pow, pow_add C, pow_add ((a + b) ^ 3), ← pow_mul, ← pow_mul]
    have hd : C ^ k * C ^ 3 * ((a + b) ^ (3 * k) * (a + b) ^ (3 * 3)) ≤ (C ^ 3 * (a + b) ^ 9) * C ^ k := by
      calc
        _ = ((C ^ 3 * (a + b) ^ 9) * C ^ k) * (a + b) ^ (3 * k) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by dsimp [C]; positivity) (pow_le_one₀ hw.le h₁)
    exact (div_le_div₀ (by dsimp [C]; positivity) hd (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ k + 3 by omega)))).trans_eq (by ring)
  have ht' := (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum hdom hg.summable)
  rw [hg.tsum_eq, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs] at ht'
  have hsum3 : ∑ k ∈ Finset.range 3, q k =
      1 - (sineGapMass a + sineGapMass b) + palmWindowMoment a b 2 := by
    norm_num [Finset.sum_range_succ, q, moment_zero ha hb, palmWindowMoment_one ha hb]
    ring
  change |(∑' k, q k) - _| ≤ _
  rw [← hsum.sum_add_tsum_nat_add 3, hsum3, add_sub_cancel_left]
  exact ht'.trans_eq (by dsimp [C]; ring)

private theorem box_integrable {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : Continuous f) (a b : ℝ) : IntegrableOn f (box a b k) := by
  obtain ⟨K, hK⟩ := (isCompact_univ_pi (fun _ : Fin k =>
    isCompact_Icc (a := -a) (b := b))).exists_bound_of_continuousOn hf.continuousOn
  refine (integrableOn_const (by simp [box, Real.volume_pi_Ioc]) :
    IntegrableOn (fun _ : Fin k → ℝ => K) (box a b k)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (box_measurable a b k)] with z hz
  exact hK z fun i hi => ⟨(hz i hi).1.le, (hz i hi).2⟩

private theorem monomial_integral {a b : ℝ} (hab : -a ≤ b) (i j : ℕ) :
    (∫ z in box a b 2, z 0 ^ i * z 1 ^ j) =
      ((b ^ (i + 1) - (-a) ^ (i + 1)) / (i + 1)) * ((b ^ (j + 1) - (-a) ^ (j + 1)) / (j + 1)) := by
  let f (k : Fin 2) (u : ℝ) := if k = 0 then u ^ i else u ^ j
  let I := Ioc (-a) b
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => volume.restrict I) f
  have hr : (volume : Measure (Fin 2 → ℝ)).restrict (box a b 2) =
      Measure.pi (fun _ : Fin 2 => volume.restrict I) := Measure.restrict_pi_pi _ _
  have he (n : ℕ) : (∫ u in I, u ^ n) = (b ^ (n + 1) - (-a) ^ (n + 1)) / (n + 1) := by
    rw [← intervalIntegral.integral_of_le hab, integral_pow]
  rw [hr]
  simpa [Fin.prod_univ_two, f, he] using h

private def squareMass (a b : ℝ) : ℝ :=
  (a ^ 5 + b ^ 5) * (a ^ 3 + b ^ 3) / 15 - (b ^ 4 - a ^ 4) ^ 2 / 16

private def vand (z : Fin 2 → ℝ) := z 0 ^ 2 * z 1 ^ 2 * (z 0 - z 1) ^ 2

private theorem integral_vand {a b : ℝ} (hab : -a ≤ b) :
    (∫ z in box a b 2, vand z) = 2 * squareMass a b := by
  let m (i j : ℕ) (z : Fin 2 → ℝ) := z 0 ^ i * z 1 ^ j
  have hi (i j : ℕ) : IntegrableOn (m i j) (box a b 2) :=
    box_integrable (by dsimp [m]; fun_prop) _ _
  have he (z : Fin 2 → ℝ) : vand z = m 4 2 z - 2 * m 3 3 z + m 2 4 z := by
    dsimp [vand, m]; ring
  simp_rw [he]
  have hsub : IntegrableOn (fun z => m 4 2 z - 2 * m 3 3 z) (box a b 2) :=
    (hi 4 2).sub ((hi 3 3).const_mul 2)
  rw [integral_add hsub (hi 2 4), integral_sub (hi 4 2) ((hi 3 3).const_mul 2),
    integral_const_mul]
  dsimp only [m]
  rw [monomial_integral hab, monomial_integral hab, monomial_integral hab]
  norm_num [squareMass] <;> ring

private theorem moment_two_error {K : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < a + b) (h₁ : a + b ≤ 1)
    (hK : ∀ {t x y : ℝ}, 0 < t → t ≤ 1 → |x| ≤ t → |y| ≤ t →
      |tripleDensity x y - (Real.pi ^ 6 / 135) * x ^ 2 * y ^ 2 * (x - y) ^ 2| ≤ K * t ^ 8) :
    |palmWindowMoment a b 2 - (Real.pi ^ 6 / 135) * squareMass a b| ≤ (K / 2) * (a + b) ^ 10 := by
  let B := box a b 2
  let f (z : Fin 2 → ℝ) := tripleDensity (z 0) (z 1)
  let V := Real.pi ^ 6 / 135
  have hpt : ∀ᵐ z ∂(volume.restrict B), ‖f z - V * vand z‖ ≤ K * (a + b) ^ 8 := by
    filter_upwards [ae_restrict_mem (box_measurable a b 2)] with z hz
    rw [Real.norm_eq_abs]
    have h := hK hw h₁ (abs_le_width ha hb (hz 0 (Set.mem_univ _)))
      (abs_le_width ha hb (hz 1 (Set.mem_univ _)))
    simpa only [f, V, vand, mul_assoc] using h
  have hc : IntegrableOn (fun _ : Fin 2 → ℝ => K * (a + b) ^ 8) B :=
    integrableOn_const (by simp [B, box, Real.volume_pi_Ioc])
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B) hc hpt
  have hi : IntegrableOn f B := box_integrable (by dsimp [f, tripleDensity]; fun_prop) a b
  have hv : IntegrableOn vand B := box_integrable (by unfold vand; fun_prop) a b
  have hvol : volume.real B = (a + b) ^ 2 := box_volume ha hb 2
  rw [integral_sub hi (hv.const_mul V), integral_const_mul, integral_vand (by linarith : -a ≤ b),
    setIntegral_const, smul_eq_mul, hvol, Real.norm_eq_abs] at h
  have hm : palmWindowMoment a b 2 = (∫ z in B, f z) / 2 := by
    unfold palmWindowMoment
    simp only [reduced_det_two]
    norm_num [B, box, f, Nat.factorial]
  rw [hm]
  change |(∫ z in B, f z) / 2 - V * squareMass a b| ≤ _
  rw [show (∫ z in B, f z) / 2 - V * squareMass a b =
    ((∫ z in B, f z) - V * (2 * squareMass a b)) / 2 by ring, abs_div]
  norm_num
  linarith only [h]

private theorem window_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      |palmTwoGapVoid a b - (1 - (sineGapMass a + sineGapMass b) +
        (Real.pi ^ 6 / 135) * squareMass a b)| ≤ C * (a + b) ^ 9 := by
  obtain ⟨K, hK, hk⟩ := tripleDensity_vandermonde_error
  let E := (Real.pi ^ 2 / 3) ^ 3 * Real.exp (Real.pi ^ 2 / 3)
  refine ⟨E + K / 2, by dsimp [E]; positivity, ?_⟩
  intro a b ha hb h₁
  rcases (add_nonneg ha hb).eq_or_lt with hz | hw
  · have h0a : a = 0 := by linarith
    have h0b : b = 0 := by linarith
    subst a; subst b
    simp [sineGapMass, squareMass, palmTwoGapVoid_zero_zero]
  have ht := tail_bound ha hb hw h₁
  have hm := moment_two_error ha hb hw h₁ hk
  have hpow : (a + b) ^ 10 ≤ (a + b) ^ 9 := by
    rw [show (10 : ℕ) = 9 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_right (by positivity) h₁
  calc
    _ = |(palmTwoGapVoid a b - (1 - (sineGapMass a + sineGapMass b) + palmWindowMoment a b 2))
        + (palmWindowMoment a b 2 - (Real.pi ^ 6 / 135) * squareMass a b)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ht
      (hm.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ K / 2))) ) |>.trans_eq (by
        dsimp [E]; ring)

/-- Uniform joint small-gap expansion for every aspect ratio. -/
theorem jointGapCDF_repulsion_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      |jointGapCDF a b - jointRepulsionCoefficient a b| ≤ C * (a + b) ^ 9 := by
  obtain ⟨C, hC, h⟩ := window_expansion
  refine ⟨3 * C, by positivity, ?_⟩
  intro a b ha hb h₁
  let V := Real.pi ^ 6 / 135
  let err (x y : ℝ) := palmTwoGapVoid x y - (1 - (sineGapMass x + sineGapMass y) + V * squareMass x y)
  have h₁' : |err a 0| ≤ C * (a + b) ^ 9 := by
    have hh := h ha (le_rfl : (0 : ℝ) ≤ 0) (by linarith)
    simp only [add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) 9) hC)
  have h₂' : |err 0 b| ≤ C * (a + b) ^ 9 := by
    have hh := h (le_rfl : (0 : ℝ) ≤ 0) hb (by linarith)
    simp only [zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) 9) hC)
  have h₃ : |err a b| ≤ C * (a + b) ^ 9 := h ha hb h₁
  have he : jointGapCDF a b - jointRepulsionCoefficient a b = err a b - err a 0 - err 0 b := by
    have hz : sineGapMass 0 = 0 := by simp [sineGapMass]
    dsimp [jointGapCDF, jointRepulsionCoefficient, err, squareMass, V]
    rw [hz]
    ring
  rw [he, abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp h₁'
  obtain ⟨hl', hu'⟩ := abs_le.mp h₂'
  obtain ⟨hl'', hu''⟩ := abs_le.mp h₃
  constructor <;> linarith

/-- Exact joint repulsion along every nonnegative ray of thresholds. -/
theorem jointGapCDF_div_eighth_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t => jointGapCDF (t * a) (t * b) / t ^ 8) (𝓝[>] (0 : ℝ))
      (𝓝 (jointRepulsionCoefficient a b)) := by
  obtain ⟨C, _, h⟩ := jointGapCDF_repulsion_error
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt
  have hw : Tendsto (fun t : ℝ => t * (a + b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hi.mul_const (a + b)
  have hu : Tendsto (fun t : ℝ => C * (a + b) ^ 9 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hi.const_mul (C * (a + b) ^ 9)
  have he : Tendsto (fun t => jointGapCDF (t * a) (t * b) / t ^ 8 - jointRepulsionCoefficient a b)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hu
    filter_upwards [self_mem_nhdsWithin, hw.eventually (gt_mem_nhds zero_lt_one)] with t ht ht₁
    have ht₀ : 0 < t := ht
    have h8 : 0 < t ^ 8 := by positivity
    have hh := h (mul_nonneg ht₀.le ha) (mul_nonneg ht₀.le hb)
      (show t * a + t * b ≤ 1 by linarith only [show t * (a + b) < 1 from ht₁])
    have hscale : jointRepulsionCoefficient (t * a) (t * b) = jointRepulsionCoefficient a b * t ^ 8 := by
      unfold jointRepulsionCoefficient; ring
    have heq : jointGapCDF (t * a) (t * b) / t ^ 8 - jointRepulsionCoefficient a b =
        (jointGapCDF (t * a) (t * b) - jointRepulsionCoefficient (t * a) (t * b)) / t ^ 8 := by
      rw [hscale, sub_div, mul_div_assoc, div_self h8.ne', mul_one]
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos h8, div_le_iff₀ h8]
    exact hh.trans_eq (by ring)
  have hh := he.add (tendsto_const_nhds (x := jointRepulsionCoefficient a b))
  rw [zero_add] at hh
  exact hh.congr (fun t => sub_add_cancel _ _)

/-- Equal thresholds have leading CDF coefficient 31 pi^6 / 16200. -/
theorem jointGapCDF_equal_threshold_constant :
    Tendsto (fun t => jointGapCDF t t / t ^ 8) (𝓝[>] (0 : ℝ)) (𝓝 (31 * Real.pi ^ 6 / 16200)) := by
  have h := jointGapCDF_div_eighth_tendsto (a := 1) (b := 1) zero_le_one zero_le_one
  rw [show jointRepulsionCoefficient 1 1 = 31 * Real.pi ^ 6 / 16200 by
    unfold jointRepulsionCoefficient; ring] at h
  simpa only [mul_one] using h

end RiemannResearch.Analysis.SinePalmJointGap
