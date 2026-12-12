import RiemannResearch.RH.NymanPeriodCertificates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Sliding parameter bands forced by physical Nyman approximation -/
noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- Signed coefficient sum over the sliding half-open parameter band. -/
def bandSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, if t / 2 ≤ a i ∧ a i < t then c i else 0

private theorem generator_band {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioc (2 / 3 : ℝ) 1) :
    2 * generatorFunction a t - generatorFunction a (t/2) =
      if t/2 ≤ a ∧ a < t then (1 : ℂ) else 0 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht2 : 0 < t/2 := by positivity
  have floorAt (v x : ℝ) (hx : 0 < x) (k : ℤ)
      (h₁ : (k : ℝ)*x ≤ v) (h₂ : v < ((k : ℝ)+1)*x) : ⌊v/x⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hx).mpr (by linarith),
      (div_lt_iff₀ hx).mpr (by push_cast; linarith)⟩
  have f₁ := floorAt 1 t ht0 1 (by norm_num <;> linarith [ht.2]) (by norm_num <;> linarith [ht.1])
  have f₂ := floorAt 1 (t/2) ht2 2 (by norm_num <;> linarith [ht.2]) (by norm_num <;> linarith [ht.1])
  simp only [generatorFunction, realGenerator, Int.fract, f₁, f₂]
  by_cases h : a < t/2
  · have h₁ := floorAt a t ht0 0 (by simpa using ha.1) (by norm_num <;> linarith)
    have h₂ := floorAt a (t/2) ht2 0 (by simpa using ha.1) (by simpa using h)
    simp [h₁, h₂, not_le.mpr h] <;> ring
  · by_cases h' : a < t
    · have h₁ := floorAt a t ht0 0 (by simpa using ha.1) (by simpa using h')
      have h₂ := floorAt a (t/2) ht2 1 (by norm_num <;> linarith) (by norm_num <;> linarith)
      simp [h₁, h₂, le_of_not_gt h, h'] <;> ring
    · have h₁ := floorAt a t ht0 1 (by norm_num <;> linarith) (by norm_num <;> linarith [ha.2, ht.1])
      have h₂ := floorAt a (t/2) ht2 2 (by norm_num <;> linarith) (by norm_num <;> linarith [ha.2, ht.1])
      simp [h₁, h₂, h'] <;> ring

theorem band_residual_identity {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (2 / 3 : ℝ) 1) :
    1 - bandSum S c a t =
      2 * trialResidualFunction S c a t - trialResidualFunction S c a (t/2) := by
  have he : bandSum S c a t = ∑ i ∈ S,
      c i * (2 * generatorFunction (a i) t - generatorFunction (a i) (t/2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [generator_band (ha i hi) ht]
    split <;> simp
  rw [he]
  simp only [trialResidualFunction, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [show ∀ x y : ℂ, x*(2*y) = 2*(x*y) by intros; ring]
  ring

private theorem two_sample (x y : ℂ) : ‖2*x-y‖^2 ≤ 6*‖x‖^2+3*‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  norm_num
  nlinarith [sq_nonneg (x.re+y.re), sq_nonneg (x.im+y.im)]

private theorem band_test_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {u v : ℝ} (d : ℝ → ℝ)
    (hu : 2 / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hd0 : ∀ t ∈ Ioc u v, 0 ≤ d t)
    (hd : ∀ t ∈ Ioc u v, d t ≤ ‖1 - bandSum S c a t‖^2) :
    (∫ t in Ioc u v, d t) ≤ 6 * ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  let e := fun t => ‖trialResidualFunction S c a t‖^2
  have hi (x y : ℝ) : IntegrableOn e (Ioc x y) volume :=
    trialResidualFunction_sq_norm_integrableOn S c a ha x y
  have hhalf : u/2 ≤ v/2 := by linarith
  have hs : IntegrableOn (fun t => e (t/2)) (Ioc u v) volume := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf).mpr (hi _ _)
    convert h.comp_mul_right (c := (1/2 : ℝ)) using 1 <;> simp [div_eq_mul_inv]
  have hb := setIntegral_mono_of_nonneg hd0
    (fun t ht => (hd t ht).trans (by
      rw [band_residual_identity S c a ha ⟨hu.trans_lt ht.1, ht.2.trans hv⟩]
      exact two_sample _ _)) (((hi u v).const_mul 6).add (hs.const_mul 3))
  change (∫ t in Ioc u v, d t) ≤ ∫ t in Ioc u v, 6*e t+3*e (t/2) at hb
  rw [integral_add ((hi _ _).const_mul 6) (hs.const_mul 3), integral_const_mul, integral_const_mul,
    ← intervalIntegral.integral_of_le huv (f := fun t => e (t/2)),
    intervalIntegral.integral_comp_div e (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_of_le hhalf, smul_eq_mul] at hb
  have hdis : Disjoint (Ioc (u/2) (v/2)) (Ioc u v) := Ioc_disjoint_Ioc_of_le (by linarith)
  have hsub : Ioc (u/2) (v/2) ∪ Ioc u v ⊆ Ioc 0 1 := by
    rintro t (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htot := setIntegral_mono_set (hi 0 1) (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ ht => hsub ht)
  change (∫ t in Ioc (u/2) (v/2) ∪ Ioc u v, e t) ≤ ∫ t in Ioc 0 1, e t at htot
  rw [setIntegral_union hdis measurableSet_Ioc (hi _ _) (hi _ _)] at htot
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change _ ≤ 6 * ∫ t in Ioc (0 : ℝ) 1, e t
  linarith only [hb, htot]

/-- The signed band discrepancy is controlled in squared mean over every upper subwindow. -/
theorem band_integral_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (hu : 2 / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∫ t in Ioc u v, ‖1 - bandSum S c a t‖^2) ≤
      6 * ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 :=
  band_test_bound S c a ha _ hu huv hv (fun _ _ => sq_nonneg _) (fun _ _ => le_rfl)

/-- Only the total variation of coefficients in the interior parameter
interval enters this obstruction. All other coefficients are unrestricted. -/
theorem interior_coefficient_floor {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (hu : 2 / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (M : ℝ) (hm : (∑ i ∈ S, if u/2 < a i ∧ a i < v then ‖c i‖ else 0) ≤ M)
    (hM : M ≤ 1) :
    (v-u)*(1-M)^2 ≤ 6 * ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  have he : (v-u)*(1-M)^2 = ∫ _ : ℝ in Ioc u v, (1-M)^2 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le huv, smul_eq_mul]
  rw [he]
  apply band_test_bound S c a ha _ hu huv hv (fun _ _ => sq_nonneg _)
  intro t ht
  have hnorm : ‖bandSum S c a t‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ hm
    apply Finset.sum_le_sum
    intro i _
    by_cases h : t/2 ≤ a i ∧ a i < t
    · have hi : u/2 < a i ∧ a i < v := ⟨by linarith [ht.1, h.1], h.2.trans_le ht.2⟩
      simp [h, hi]
    · simp [h]
      split <;> positivity
  have hh := norm_sub_norm_le (1 : ℂ) (bandSum S c a t)
  rw [norm_one] at hh
  exact pow_le_pow_left₀ (sub_nonneg.mpr hM) (by linarith) 2

/-- The binary digit at the first place after the radix point, in floor form. -/
def halfDigit (x : ℝ) : ℝ := (⌊2*x⌋ : ℝ) - 2 * ⌊x⌋

theorem halfDigit_cases (x : ℝ) : halfDigit x = 0 ∨ halfDigit x = 1 := by
  have h := Int.floor_le x
  have h' := Int.lt_floor_add_one x
  have k := Int.floor_le (2*x)
  have k' := Int.lt_floor_add_one (2*x)
  have lo : 2*⌊x⌋ ≤ ⌊2*x⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hi : ⌊2*x⌋ < 2*⌊x⌋+2 := Int.floor_lt.mpr (by push_cast; linarith)
  rcases (show ⌊2*x⌋ = 2*⌊x⌋ ∨ ⌊2*x⌋ = 2*⌊x⌋+1 by omega) with he | he <;>
    simp [halfDigit, he]

def digitLoss {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ) (u : ℝ) : ℝ :=
  ‖1 - ∑ i ∈ S, c i * ((halfDigit (a i*u) - a i * halfDigit u : ℝ) : ℂ)‖^2

private theorem halfDigit_shift (x : ℝ) (z : ℤ) : halfDigit (x+z) = halfDigit x := by
  unfold halfDigit
  rw [mul_add, show 2*(z : ℝ) = ((2*z : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

private theorem digit_periodic {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (Q : ℕ) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    Function.Periodic (digitLoss S c a) (Q : ℝ) := by
  intro u
  unfold digitLoss
  rw [show halfDigit (u + (Q : ℝ)) = halfDigit u from halfDigit_shift u (Q : ℤ)]
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨z, hz⟩ := hp i hi
  rw [mul_add, hz, halfDigit_shift]

private theorem digit_quadratic_comparison (x y : ℂ) :
    (4 - 2*Real.sqrt 2)*‖x‖^2 + (1 - Real.sqrt 2)*‖y‖^2 ≤ ‖2*x-y‖^2 ∧
    ‖2*x-y‖^2 ≤ (4 + 2*Real.sqrt 2)*‖x‖^2 + (1 + Real.sqrt 2)*‖y‖^2 := by
  have h (a b : ℝ) : |4*a*b| ≤ Real.sqrt 2 * (2*a^2 + b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow (Real.sqrt _), Real.sq_sqrt (by norm_num)]
    nlinarith only [sq_nonneg (2*a^2-b^2)]
  have hre := abs_le.mp (h x.re y.re)
  have him := abs_le.mp (h x.im y.im)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  norm_num
  constructor <;> linarith only [hre.1, hre.2, him.1, him.2]

/-- Both directions of the one-period digit comparison, with no
restriction on the rational parameters beyond the common period. -/
theorem rationalTrial_digit_comparison {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (Q : ℕ) (hQ : 3 ≤ Q) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    let E := ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2
    let H := ∫ u in Ioc (1 : ℝ) (1+Q), digitLoss S c a u / u^2
    E ≤ (3 + 2*Real.sqrt 2) * H ∧ H ≤ (6 + 4*Real.sqrt 2) * E := by
  let r := fun u : ℝ => 1 - ∑ i ∈ S, c i * ((a i * ⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ)
  let F := fun u : ℝ => ‖r u‖^2/u^2
  let G := fun u : ℝ => 4*F (2*u)
  let D := fun u : ℝ => digitLoss S c a u / u^2
  have hd (u : ℝ) : digitLoss S c a u = ‖2*r u-r (2*u)‖^2 := by
    have hrow : 1 - ∑ i ∈ S, c i * ((halfDigit (a i*u)-a i*halfDigit u : ℝ) : ℂ) =
        2*r u-r (2*u) := by
      dsimp [r]
      rw [mul_sub, Finset.mul_sum]
      have hsum : ∑ i ∈ S, c i * ((halfDigit (a i*u)-a i*halfDigit u : ℝ) : ℂ) =
          (∑ i ∈ S, 2*(c i*((a i*⌊u⌋-⌊a i*u⌋ : ℝ) : ℂ))) -
          ∑ i ∈ S, c i*((a i*⌊2*u⌋-⌊a i*(2*u)⌋ : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [halfDigit, show a i*(2*u) = 2*(a i*u) by ring]
        push_cast
        ring
      rw [hsum]
      ring
    exact congrArg (fun z : ℂ => ‖z‖^2) hrow
  obtain ⟨he, hF⟩ := reciprocalTrial_full_integral S a c
  change IntegrableOn F (Ici 1) volume at hF
  have sub : (fun x : ℝ => 2*x) '' Ici 1 ⊆ Ici 1 := by
    rintro _ ⟨x, hx, rfl⟩
    change 1 ≤ x at hx
    change 1 ≤ 2*x
    linarith
  have hder (x : ℝ) (_ : x ∈ Ici (1:ℝ)) :
      HasDerivWithinAt (fun y : ℝ => 2*y) 2 (Ici 1) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt (s := Ici 1)
  have inj : InjOn (fun x : ℝ => 2*x) (Ici 1) := by
    intro x hx y hy h
    dsimp at h
    linarith
  have hG : IntegrableOn G (Ici 1) volume := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
      hder inj F).mp (hF.mono_set sub)
    convert h.const_mul 2 using 1 <;> norm_num [G, smul_eq_mul, ← mul_assoc] <;> rfl
  have hg (u : ℝ) : G u = ‖r (2*u)‖^2/u^2 := by dsimp [G,F]; ring
  have hD : IntegrableOn D (Ici 1) volume := by
    apply ((hF.const_mul 6).add (hG.const_mul 3)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [D, digitLoss, halfDigit]
      fun_prop
    · apply ae_of_all
      intro u
      change ‖digitLoss S c a u / u^2‖ ≤ 6*F u + 3*G u
      rw [hd, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), hg]
      dsimp [F]
      simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right
        (two_sample (r u) (r (2*u))) (sq_nonneg u)
  let L := 4 - 2*Real.sqrt 2
  let A := 1 - Real.sqrt 2
  let U := 4 + 2*Real.sqrt 2
  let B := 1 + Real.sqrt 2
  have hlow := setIntegral_mono_on ((hF.const_mul L).add (hG.const_mul A)) hD
    measurableSet_Ici (fun u _ => by
      change L*(‖r u‖^2/u^2)+A*G u ≤ digitLoss S c a u / u^2
      rw [hd, hg]
      simpa only [add_div, mul_div_assoc, L, A] using div_le_div_of_nonneg_right
        (digit_quadratic_comparison (r u) (r (2*u))).1 (sq_nonneg u))
  have hupp := setIntegral_mono_on hD ((hF.const_mul U).add (hG.const_mul B))
    measurableSet_Ici (fun u _ => by
      change digitLoss S c a u / u^2 ≤ U*(‖r u‖^2/u^2)+B*G u
      rw [hd, hg]
      simpa only [add_div, mul_div_assoc, U, B] using div_le_div_of_nonneg_right
        (digit_quadratic_comparison (r u) (r (2*u))).2 (sq_nonneg u))
  change (∫ u in Ici 1, L*F u + A*G u) ≤ ∫ u in Ici 1, D u at hlow
  change (∫ u in Ici 1, D u) ≤ ∫ u in Ici 1, U*F u+B*G u at hupp
  rw [integral_add (hF.const_mul L) (hG.const_mul A), integral_const_mul,
    integral_const_mul] at hlow
  rw [integral_add (hF.const_mul U) (hG.const_mul B), integral_const_mul,
    integral_const_mul] at hupp
  have htail : (∫ u in Ici (1:ℝ), G u) ≤ 2 * ∫ u in Ici (1:ℝ), F u := by
    have h := setIntegral_mono_set hF (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
      (ae_of_all _ fun _ ht => (show Ici (2:ℝ) ⊆ Ici 1 from Ici_subset_Ici.mpr (by norm_num)) ht)
    change (∫ u in Ici (2:ℝ), F u) ≤ ∫ u in Ici 1, F u at h
    change (∫ u in Ici (1:ℝ), 4*F (2*u)) ≤ _
    rw [integral_const_mul, integral_Ici_eq_integral_Ioi,
      integral_comp_mul_left_Ioi F 1 (by norm_num : (0:ℝ)<2), mul_one,
      ← integral_Ici_eq_integral_Ioi, smul_eq_mul]
    linarith
  have hp' := periodic_weighted_prefix (by omega : 0 < Q) 2 (.inr ⟨rfl,hQ⟩)
    (digit_periodic S c a Q hp) (fun _ => sq_nonneg _) hD 0
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Ioc_self, Measure.restrict_empty,
    integral_zero_measure, div_one] at hp'
  let E := ∫ u in Ici (1:ℝ), F u
  let J := ∫ u in Ici (1:ℝ), D u
  let P := ∫ u in Ioc (1 : ℝ) (1+Q), D u
  have hpre : P ≤ J := by
    apply setIntegral_mono_set hD
    · exact ae_of_all _ fun u => div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact ae_of_all _ fun _ hu => hu.1.le
  change J ≤ 2 * P at hp'
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ht : (6 - 4*Real.sqrt 2) * E ≤ J := by
    dsimp only [L, A] at hlow
    dsimp only [E, J]
    linarith only [hlow, mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hs)]
  have ht' : J ≤ (6 + 4*Real.sqrt 2) * E := by
    dsimp only [U, B] at hupp
    dsimp only [E, J]
    linarith only [hupp, mul_le_mul_of_nonneg_left htail (show 0 ≤ 1+Real.sqrt 2 by positivity)]
  dsimp only
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change (∫ t in Ioc (0:ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖^2) ≤ _ ∧
    _ ≤ _ * (∫ t in Ioc (0:ℝ) 1, ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖^2)
  rw [he]
  change E ≤ (3 + 2*Real.sqrt 2)*P ∧ P ≤ (6 + 4*Real.sqrt 2)*E
  refine ⟨?_, hpre.trans ht'⟩
  have heq : (3 + 2*Real.sqrt 2) * (6 - 4*Real.sqrt 2) = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (ht.trans hp')
    (show 0 ≤ 3 + 2*Real.sqrt 2 by positivity)
  rw [← mul_assoc, heq] at h
  linarith only [h]

/-- The one-period weighted discrepancy of binary digits controls the
whole Nyman error for every rational trial of common period at least three. -/
theorem rationalTrial_digit_upper {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (Q : ℕ) (hQ : 3 ≤ Q) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 ≤
      6 * ∫ u in Ioc (1 : ℝ) (1+Q), digitLoss S c a u / u^2 := by
  have h := (rationalTrial_digit_comparison S c a Q hQ hp).1
  apply h.trans
  apply mul_le_mul_of_nonneg_right
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · exact integral_nonneg fun u => div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A family of legal rational witnesses with vanishing weighted binary-digit
discrepancy forces saturation via the one-period Nyman criterion. -/
theorem rh_of_small_digit_periods {ι : ℕ → Type*} (S : (n : ℕ) → Finset (ι n))
    (c : (n : ℕ) → ι n → ℂ) (a : (n : ℕ) → ι n → ℝ) (Q : ℕ → ℕ)
    (hQ : ∀ n, 3 ≤ Q n) (ha : ∀ n i, i ∈ S n → a n i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ n i, i ∈ S n → ∃ z : ℤ, a n i * Q n = z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n,
      (∫ u in Ioc (1 : ℝ) (1+Q n), digitLoss (S n) (c n) (a n) u / u^2) < ε) :
    RiemannHypothesis := by
  apply rh_of_arbitrarily_small_periods S a c Q hQ ha hp
  intro ε hε
  obtain ⟨n, hn⟩ := h (ε/6) (by positivity)
  have h₁ := periodLoss_le_full_error (S n) (a n) (c n) (Q n)
  have h₂ := rationalTrial_digit_upper (S n) (c n) (a n) (Q n) (hQ n) (hp n)
  exact ⟨n, by linarith only [h₁, h₂, hn]⟩

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.band_residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_residual_identity

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.band_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_integral_le

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.interior_coefficient_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_coefficient_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.halfDigit_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms halfDigit_cases

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_digit_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_digit_upper

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rh_of_small_digit_periods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_small_digit_periods

end RiemannResearch.RH.Burnol.ContinuousNyman
