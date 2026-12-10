import RiemannResearch.RH.NymanSlidingParameterBand
import RiemannResearch.RH.CanonicalMobiusConditionalHead
import Mathlib.Algebra.Order.Chebyshev

/-! # Negative coefficient mass near the sixth reciprocal parameter -/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.RH.Burnol.ContinuousNyman

private theorem real_floor_sieve (N : ℕ) (y : ℝ) (hy : 0 ≤ y) (hyN : y < N+1) :
    (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * (⌊y/k⌋ : ℤ)) =
      if 1 ≤ y then 1 else 0 := by
  have hterm (k : ℕ) : (⌊y/k⌋ : ℤ) = ((⌊y⌋₊ / k : ℕ) : ℤ) := by
    rw [← Int.natCast_floor_eq_floor (div_nonneg hy (Nat.cast_nonneg k)), Nat.floor_div_natCast]
  simp_rw [hterm, Int.cast_natCast]
  by_cases h : 1 ≤ y
  · rw [if_pos h]
    apply RiemannResearch.RH.Pareto.finite_mobius_floor_sum
    · exact Nat.floor_pos.mpr h
    · have hh : (⌊y⌋₊ : ℝ) < N + 1 := (Nat.floor_le hy).trans_lt hyN
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  · simp [if_neg h, Nat.floor_eq_zero.mpr (lt_of_not_ge h)]

/-- Finite Möbius inversion recovers the cumulative coefficient sum of an
arbitrary continuous-parameter trial at every positive threshold in the cutoff. -/
theorem trial_mobius_threshold {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hN : 1/t < N+1) :
    (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℂ) *
      ∑ i ∈ S, c i * generatorFunction (a i) (k*t)) =
      (∑ i ∈ S, c i * (a i : ℂ)) - ∑ i ∈ S, if t ≤ a i then c i else 0 := by
  have hs (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * (⌊v/(k*t)⌋ : ℤ)) =
        if t ≤ v then 1 else 0 := by
    have hh := real_floor_sieve N (v/t) (div_nonneg hv.1 ht.le)
      ((div_le_div_of_nonneg_right hv.2 ht.le).trans_lt hN)
    simpa only [one_le_div ht, show ∀ k : ℕ, v/((k:ℝ)*t) = v/t/k by intros; ring] using hh
  have hgen (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℂ) * generatorFunction v (k*t)) =
        (v : ℂ) - (if t ≤ v then 1 else 0) := by
    have hu := hs 1 ⟨zero_le_one,le_rfl⟩
    rw [if_pos ht1] at hu
    have hg := hs v hv
    have he : (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
        realGenerator v (k*t)) = v - (if t ≤ v then 1 else 0) := by
      calc
        _ = v * (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * (⌊1/(k*t)⌋ : ℤ)) -
              ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * (⌊v/(k*t)⌋ : ℤ) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro k hk
                rw [realGenerator_eq_floor_difference]
                ring
        _ = _ := by rw [hu, hg, mul_one]
    unfold generatorFunction
    split_ifs at he ⊢ with hh <;> exact_mod_cast he
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [show ∀ x y : ℂ, x*(c i*y) = c i*(x*y) by intros; ring]
  rw [← Finset.mul_sum, hgen (a i) (ha i hi)]
  split_ifs <;> ring

private def testSix (f : ℝ → ℂ) (t : ℝ) :=
  f t - f (2*t) - f (3*t) - f (5*t) + f (6*t)

private theorem floor_sieve (x : ℝ) (hx : 0 ≤ x) (hx' : x < 7) :
    ⌊x⌋ - ⌊x/2⌋ - ⌊x/3⌋ - ⌊x/5⌋ + ⌊x/6⌋ = if 1 ≤ x then 1 else 0 := by
  have h (k : ℕ) := Int.floor_div_natCast x k
  rw [show ⌊x/2⌋ = ⌊x⌋/2 from h 2, show ⌊x/3⌋ = ⌊x⌋/3 from h 3,
    show ⌊x/5⌋ = ⌊x⌋/5 from h 5, show ⌊x/6⌋ = ⌊x⌋/6 from h 6]
  have lo := Int.floor_nonneg.mpr hx
  have hi : ⌊x⌋ < 7 := Int.floor_lt.mpr (by simpa using hx')
  have hone : 1 ≤ x ↔ (1 : ℤ) ≤ ⌊x⌋ := by rw [Int.le_floor]; norm_num
  simp only [hone]
  generalize ⌊x⌋ = n at lo hi ⊢
  interval_cases n <;> decide

private theorem generator_testSix {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioc (1/7 : ℝ) 1) :
    testSix (generatorFunction a) t = (a : ℂ) - if t ≤ a then 1 else 0 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hv (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      ((⌊v/t⌋ : ℤ) : ℂ) - (⌊v/(2*t)⌋ : ℤ) - (⌊v/(3*t)⌋ : ℤ) -
        (⌊v/(5*t)⌋ : ℤ) + (⌊v/(6*t)⌋ : ℤ) = if t ≤ v then 1 else 0 := by
    have hs := floor_sieve (v/t) (div_nonneg hv.1 ht0.le)
      ((div_lt_iff₀ ht0).mpr (by linarith [hv.2, ht.1]))
    simp only [one_le_div ht0] at hs
    have hdiv (k : ℝ) : v/(k*t) = v/t/k := by ring
    rw [hdiv 2, hdiv 3, hdiv 5, hdiv 6]
    split_ifs at hs ⊢ with hh <;> exact_mod_cast hs
  have h1 := hv 1 ⟨zero_le_one,le_rfl⟩
  rw [if_pos ht.2] at h1
  have h2 := hv a ha
  simp only [testSix, generatorFunction, realGenerator, Int.fract]
  push_cast
  linear_combination (a : ℂ) * h1 - h2

private def scales : Fin 9 → ℝ := ![1,2,3,5,6,7/6,7/3,7/2,35/6]
private def signs : Fin 9 → ℂ := ![1,-1,-1,-1,1,-1,1,1,1]

/-- Coefficient sum in the band straddling the sixth reciprocal parameter. -/
def sixthBand {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, if t ≤ a i ∧ a i < 7/6*t then c i else 0

private theorem sample_identity {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (1/7 : ℝ) (1/6)) :
    1 + sixthBand S c a t =
      ∑ j, signs j * trialResidualFunction S c a (scales j*t) := by
  have hleft : t ∈ Ioc (1/7:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hright : 7/6*t ∈ Ioc (1/7:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hscale (y : ℝ) : y*(7/6*t) = (y*(7/6))*t := by ring
  have hrow (i) (hi : i ∈ S) :
      (∑ j, signs j * generatorFunction (a i) (scales j*t)) =
        -(if t ≤ a i ∧ a i < 7/6*t then 1 else 0 : ℂ) := by
    have h := sub_eq_sub_iff_add_eq_add.mp (show
      testSix (generatorFunction (a i)) t - testSix (generatorFunction (a i)) (7/6*t) =
        ((a i : ℂ) - (if t ≤ a i then 1 else 0)) -
          ((a i : ℂ) - (if 7/6*t ≤ a i then 1 else 0)) by
        rw [generator_testSix (ha i hi) hleft, generator_testSix (ha i hi) hright])
    have hz : generatorFunction (a i) (6*(7/6*t)) = 0 := by
      simp [generatorFunction, realGenerator_eq_zero_of_one_lt (ha i hi).1 (ha i hi).2
        (show 1 < 6*(7/6*t) by linarith [ht.1])]
    simp only [testSix, hz, add_zero, hscale] at h
    norm_num at h
    have hz0 : generatorFunction (a i) (7*t) = 0 := by convert hz using 2 <;> ring
    try rw [hz0] at h
    simp [scales, signs, Fin.sum_univ_succ]
    split_ifs at h ⊢ <;> first | linarith [ht.1] | linear_combination h | linear_combination -h | simp_all
  have hconst : ∑ j, signs j = 1 := by norm_num [signs, Fin.sum_univ_succ]
  simp only [trialResidualFunction, mul_sub, mul_one, Finset.sum_sub_distrib, hconst, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum (i) (hi : i ∈ S) :
      (∑ j, signs j * (c i * generatorFunction (a i) (scales j*t))) =
        -(if t ≤ a i ∧ a i < 7/6*t then c i else 0) := by
    simp_rw [show ∀ x y : ℂ, x*(c i*y) = c i*(x*y) by intros; ring]
    rw [← Finset.mul_sum, hrow i hi]
    split <;> simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, sub_neg_eq_add]
  rfl

private theorem scale_pos (j : Fin 9) : 0 < scales j := by
  fin_cases j <;> norm_num [scales]

private theorem scale_le (j : Fin 9) : scales j ≤ 6 := by
  fin_cases j <;> norm_num [scales]

private theorem sixthBand_test_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) (d : ℝ → ℝ)
    (hd : ∀ t ∈ Ioc (1/7 : ℝ) (1/6), 0 ≤ d t)
    (hle : ∀ t ∈ Ioc (1/7 : ℝ) (1/6), d t ≤ ‖1 + sixthBand S c a t‖^2) :
    (∫ t in Ioc (1/7 : ℝ) (1/6), d t) ≤
      (1242/35) * ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  let e := fun t => ‖trialResidualFunction S c a t‖^2
  let I := Ioc (1/7 : ℝ) (1/6)
  let E := ∫ t in Ioc (0 : ℝ) 1, e t
  have hi (x y : ℝ) : IntegrableOn e (Ioc x y) volume :=
    trialResidualFunction_sq_norm_integrableOn S c a ha x y
  have hab : (1/7 : ℝ) ≤ 1/6 := by norm_num
  have hm (j : Fin 9) : 1/7 * scales j ≤ 1/6 * scales j :=
    mul_le_mul_of_nonneg_right hab (scale_pos j).le
  have hreg (j : Fin 9) : IntegrableOn (fun t => e (scales j*t)) I volume := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm j)).mpr (hi _ _)
    convert h.comp_mul_right (c := scales j) using 1 <;>
      simp [mul_comm, (scale_pos j).ne', mul_div_cancel_left₀, mul_div_cancel_right₀]
  have hsingle (j : Fin 9) : (∫ t in I, e (scales j*t)) ≤ (scales j)⁻¹*E := by
    have hsub : Ioc (1/7*scales j) (1/6*scales j) ⊆ Ioc (0:ℝ) 1 :=
      Ioc_subset_Ioc (mul_nonneg (by norm_num) (scale_pos j).le) (by linarith [scale_le j])
    have h := setIntegral_mono_set (hi 0 1) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ ht => hsub ht)
    change (∫ t in Ioc (1/7*scales j) (1/6*scales j), e t) ≤ E at h
    change (∫ t in Ioc (1/7 : ℝ) (1/6), e (scales j*t)) ≤ _
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_mul_left e (scale_pos j).ne']
    rw [mul_comm (scales j) (1/7), mul_comm (scales j) (1/6),
      intervalIntegral.integral_of_le (hm j), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (scale_pos j).le)
  have hpt (t : ℝ) (ht : t ∈ I) : ‖1 + sixthBand S c a t‖^2 ≤
      9 * ∑ j, e (scales j*t) := by
    rw [sample_identity S c a ha ht]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ
      (fun j => signs j * trialResidualFunction S c a (scales j*t))) 2
    have hsign (j : Fin 9) : ‖signs j‖ = 1 := by fin_cases j <;> simp [signs]
    simp only [norm_mul, hsign, one_mul] at hh
    apply hh.trans
    simpa [e] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 9)))
      (f := fun j => ‖trialResidualFunction S c a (scales j*t)‖))
  have hh := setIntegral_mono_of_nonneg hd (fun t ht => (hle t ht).trans (hpt t ht))
    ((integrable_finset_sum _ (fun j _ => hreg j)).const_mul 9)
  rw [integral_const_mul, integral_finset_sum _ (fun j _ => hreg j)] at hh
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 9))) (fun j _ => hsingle j)
  rw [← Finset.sum_mul] at hs
  have hval : ∑ j, (scales j)⁻¹ = 138/35 := by norm_num [scales, Fin.sum_univ_succ]
  rw [hval] at hs
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change (∫ t in I, d t) ≤ (1242/35)*E
  linarith only [hh, hs]

/-- Mean-square discrepancy of signed mass in a moving interval around 1/6.
All real parameters in [0,1] and all complex coefficients are allowed. -/
theorem sixthBand_error {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) :
    (∫ t in Ioc (1/7 : ℝ) (1/6), ‖1 + sixthBand S c a t‖^2) ≤
      (1242/35) * ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 :=
  sixthBand_test_bound S c a ha _ (fun _ _ => sq_nonneg _) (fun _ _ => le_rfl)

/-- Negative real coefficient mass in the fixed interior band controls the error. -/
theorem sixthBand_negative_mass {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : M ≤ 1)
    (hm : (∑ i ∈ S, if a i ∈ Ioo (1/7 : ℝ) (7/36) then max (-(c i).re) 0 else 0) ≤ M) :
    (5/7452)*(1-M)^2 ≤ ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  have hlow (t : ℝ) (ht : t ∈ Ioc (1/7 : ℝ) (1/6)) : (1-M)^2 ≤ ‖1 + sixthBand S c a t‖^2 := by
    have hb : -(sixthBand S c a t).re ≤ M := by
      simp only [sixthBand, Complex.re_sum, ← Finset.sum_neg_distrib]
      apply le_trans _ hm
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : t ≤ a i ∧ a i < 7/6*t
      · have ha' : a i ∈ Ioo (1/7 : ℝ) (7/36) :=
          ⟨ht.1.trans_le h.1, by linarith [h.2,ht.2]⟩
        rw [if_pos h, if_pos ha']
        exact le_max_left _ _
      · simp only [if_neg h, Complex.zero_re, neg_zero]
        split <;> simp
    have h := Complex.re_le_norm (1 + sixthBand S c a t)
    simp only [Complex.add_re, Complex.one_re] at h
    exact pow_le_pow_left₀ (sub_nonneg.mpr hM) (by linarith) 2
  have hh := sixthBand_test_bound S c a ha (fun _ => (1-M)^2) (fun _ _ => sq_nonneg _) hlow
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1/7:ℝ)≤1/6), smul_eq_mul] at hh
  linarith only [hh]

/-- No conditions are imposed on the coefficients outside the sixth band. -/
theorem sixthBand_positive_floor {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i ∈ S, a i ∈ Ioo (1/7 : ℝ) (7/36) → 0 ≤ (c i).re) :
    5/7452 ≤ ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  have h := sixthBand_negative_mass S c a ha (M := 0) (by norm_num) (by
    apply le_of_eq (Finset.sum_eq_zero _)
    intro i hi
    split_ifs with he
    · exact max_eq_right (neg_nonpos.mpr (hc i hi he))
    · rfl)
  simpa using h

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.trial_mobius_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trial_mobius_threshold

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.sixthBand_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixthBand_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.sixthBand_negative_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixthBand_negative_mass

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.sixthBand_positive_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixthBand_positive_floor

end RiemannResearch.RH.Burnol.ContinuousNyman
