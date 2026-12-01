import RiemannResearch.Analysis.SelbergShortWindowFourthMoment
import RiemannResearch.Analysis.HigherPowerErrorTransfer

/-!
# Moving the prime cutoff in Selberg's unshifted fourth moment

The quartic mean value of the omitted primes is bounded without a zero
hypothesis. At every fixed positive fraction θ of the endpoint logarithm,
the fourth approximation moment for actual zero counts is equivalent to its
usual square-root cutoff. This leaves the genuinely arithmetic remainder
at the shorter polynomial as the only unproved input.

Goldston, *Notes on Pair Correlation of Zeros and Prime Numbers*, Theorem 8
(10.5), https://arxiv.org/pdf/math/0412313#page=21, states Selberg's
classical approximation result. The cutoff comparison below uses the
prime-polynomial mean value and the first Mertens estimate already in Lean.
-/

noncomputable section

open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap

open ActualZeroDiscrepancy MicroscopicSelbergPrimeTrace PrimeMoment
open RiemannResearch.HighMomentTransfer

private theorem in_primeCutoff (x : ℝ) (p : ℕ) :
    p ∈ primeCutoff x ↔ Nat.Prime p ∧ p ≤ ⌊x⌋₊ := by
  simp only [primeCutoff, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_,hp⟩,h⟩
    exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨h.pos,hp⟩,h⟩

private theorem primeCutoff_mono {x y : ℝ} (hxy : x ≤ y) : primeCutoff x ⊆ primeCutoff y := by
  intro p hp
  obtain ⟨h, hx⟩ := (in_primeCutoff x p).mp hp
  exact (in_primeCutoff y p).mpr ⟨h,hx.trans (Nat.floor_mono hxy)⟩

private theorem polynomial_band {x y : ℝ} (hxy : x ≤ y) (t : ℝ) :
    polynomial (primeCutoff y) t - polynomial (primeCutoff x) t =
      polynomial (primeCutoff y \ primeCutoff x) t := by
  unfold polynomial
  exact ((eq_sub_iff_add_eq).mpr
    (Finset.sum_sdiff (primeCutoff_mono hxy))).symm

private theorem band_mass {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (∑ p ∈ primeCutoff y \ primeCutoff x, (p : ℝ)⁻¹) ≤
      (Real.log y + (Real.log 4 + 4)) / Real.log x := by
  let s := primeCutoff y \ primeCutoff x
  have hloc (p : ℕ) (hp : p ∈ s) : Nat.Prime p ∧ x < (p : ℝ) ∧ p ≤ ⌊y⌋₊ := by
    obtain ⟨hpy,hpx⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h,hy⟩ := (in_primeCutoff y p).mp hpy
    refine ⟨h, lt_of_not_ge (fun hle => hpx ((in_primeCutoff x p).mpr
      ⟨h,Nat.le_floor hle⟩)), hy⟩
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  calc
    _ = ∑ p ∈ s, Real.log x / (p : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p ∈ s, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hloc p hp).1]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans hx) (hloc p hp).2.1.le) (Nat.cast_nonneg p)
    _ ≤ ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Ioc.mpr ⟨(hloc p hp).1.pos,(hloc p hp).2.2⟩
      · intro p _ _
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg p)
    _ ≤ _ := by linarith only [(abs_le.mp (Zeta23.Cheb.mertensFirst (hx.le.trans hxy))).2]

private theorem polynomial_im (s : Finset ℕ) (t : ℝ) :
    polynomial s t =
      -(∑ p ∈ s, (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * dirichletPhase t p).im / Real.pi := by
  rw [Complex.im_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  unfold polynomial
  apply Finset.sum_congr rfl
  intro p _
  have him : (dirichletPhase t p).im = Real.sin (t * Real.log p) := by
    simp only [dirichletPhase, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, Real.exp_zero]
    rw [mul_comm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    him, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem polynomialFourthLe (s : Finset ℕ) {y X : ℝ}
    (hs : s ⊆ primeCutoff y) (hX : 0 ≤ X) :
    evenMoment (polynomial s) 2 0 X ≤
      (X + 52 * (⌊y⌋₊ : ℝ)^2) * 2 * (∑ p ∈ s, (p : ℝ)⁻¹)^2 := by
  classical
  let c (p : ℕ) : ℂ := (((Real.sqrt p)⁻¹ : ℝ) : ℂ)
  have H := integral_primeDirichlet_norm_pow_le (fun n : s => (n : ℕ))
    (fun n => ((in_primeCutoff y n).mp (hs n.property)).1) Subtype.val_injective
    (fun n : s => c n) 2 ⌊y⌋₊
    (fun n => ((in_primeCutoff y n).mp (hs n.property)).2) 0 X hX
  simp only [Nat.reduceMul, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, sub_zero] at H
  have hsum (t : ℝ) : (∑ n : s, c n * dirichletPhase t (n : ℕ)) =
      ∑ p ∈ s, c p * dirichletPhase t p :=
    Finset.sum_coe_sort s (fun n : ℕ => c n * dirichletPhase t n)
  have hmass : (∑ n : s, ‖c n‖^2) = ∑ p ∈ s, (p : ℝ)⁻¹ := by
    rw [Finset.sum_coe_sort s (fun p : ℕ => ‖c p‖^2)]
    apply Finset.sum_congr rfl
    intro p _
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  simp_rw [hsum, hmass] at H
  refine le_trans ?_ H
  unfold evenMoment
  apply intervalIntegral.integral_mono_on hX
  · unfold polynomial
    apply Continuous.intervalIntegrable
    fun_prop
  · unfold dirichletPhase
    apply Continuous.intervalIntegrable
    fun_prop
  · intro t _
    rw [polynomial_im s t]
    let w := ∑ p ∈ s, c p * dirichletPhase t p
    change |(-w.im / Real.pi)|^4 ≤ ‖w‖^4
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Complex.abs_im_le_norm _)

/-- The entire omitted prime band has a fourth moment at most a fixed
multiple of the interval length. Both cutoffs are allowed to move. -/
theorem selberg_prime_band_fourth {X x y : ℝ} (hX : 0 ≤ X) (hx : 1 < x)
    (hxy : x ≤ y) (hy : y^2 ≤ X) :
    evenMoment (fun t => polynomial (primeCutoff y) t - polynomial (primeCutoff x) t)
        2 0 X ≤
      106 * X * ((Real.log y + (Real.log 4 + 4)) / Real.log x)^2 := by
  simp_rw [polynomial_band hxy]
  have H := polynomialFourthLe (primeCutoff y \ primeCutoff x)
    (fun p hp => (Finset.mem_sdiff.mp hp).1) hX
  have hnon : 0 ≤ y := zero_le_one.trans (hx.le.trans hxy)
  have hfloor : (⌊y⌋₊ : ℝ)^2 ≤ X := (pow_le_pow_left₀
    (Nat.cast_nonneg _) (Nat.floor_le hnon) 2).trans hy
  have hmass := pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)))
    (band_mass hx hxy) 2
  calc
    _ ≤ _ := H
    _ ≤ (106 * X) * (∑ p ∈ primeCutoff y \ primeCutoff x, (p : ℝ)⁻¹)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hfloor]) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- Fixed fraction of the square-root cutoff logarithm. -/
def selbergReducedCutoff (θ T : ℝ) : ℝ :=
  Real.exp (θ * Real.log (Real.sqrt (2*T)))

theorem eventually_selberg_prime_band_fourth {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ T : ℝ in atTop,
      evenMoment (fun t => polynomial (primeCutoff (Real.sqrt (2*T))) t -
        polynomial (primeCutoff (selbergReducedCutoff θ T)) t) 2 0 (2*T) ≤
        T * (848 / θ^2) := by
  filter_upwards [eventually_ge_atTop ((Real.exp (Real.log 4 + 4))^2)] with T hT
  let y := Real.sqrt (2*T)
  let x := selbergReducedCutoff θ T
  have ht : 0 < T := lt_of_lt_of_le (sq_pos_of_pos (Real.exp_pos _)) hT
  have hM : Real.log 4 + 4 ≤ Real.log y := calc
    _ = Real.log (Real.exp (Real.log 4 + 4)) := (Real.log_exp _).symm
    _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) (calc
      Real.exp (Real.log 4 + 4) = Real.sqrt ((Real.exp (Real.log 4 + 4))^2) :=
        (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ y := Real.sqrt_le_sqrt (by linarith only [hT, ht]))
  have hlog : 0 < Real.log y := by linarith [Real.log_nonneg (by norm_num : 1 ≤ (4:ℝ))]
  have hy : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (mul_pos hθ hlog)
  have hxy : x ≤ y := calc
    x ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ' hlog.le)
    _ = y := Real.exp_log hy
  have bound := selberg_prime_band_fourth (X := 2*T) (by positivity) hx hxy
    (Real.sq_sqrt (by positivity : 0 ≤ 2*T)).le
  have hxlog : Real.log x = θ * Real.log y := Real.log_exp _
  have hb : (Real.log y + (Real.log 4 + 4)) / Real.log x ≤ 2 / θ := by
    rw [hxlog, div_le_div_iff₀ (mul_pos hθ hlog) hθ]
    nlinarith only [mul_le_mul_of_nonneg_left hM hθ.le]
  have hp : 0 ≤ (Real.log y + (Real.log 4 + 4)) / Real.log x := by
    apply div_nonneg _ (Real.log_pos hx).le
    linarith [Real.log_nonneg (by norm_num : 1 ≤ (4:ℝ))]
  have hsq := pow_le_pow_left₀ hp hb 2
  calc
    _ ≤ _ := bound
    _ ≤ 106 * (2*T) * (2 / θ)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- The actual discrepancy compared to the reduced prime polynomial. -/
def ReducedSelbergFourthMoment (θ : ℝ) : Prop :=
  ∃ V : ℝ, ∀ᶠ T : ℝ in atTop,
    evenMoment (fun t => discrepancy t - polynomial (primeCutoff (selbergReducedCutoff θ T)) t)
      2 0 (2*T) ≤ T * V

private theorem residual_fourth_transfer (s t : Finset ℕ) {X : ℝ} (hX : 0 ≤ X) :
    evenMoment (fun u => discrepancy u - polynomial s u) 2 0 X ≤
      8 * (evenMoment (fun u => discrepancy u - polynomial t u) 2 0 X +
        evenMoment (fun u => polynomial t u - polynomial s u) 2 0 X) := by
  have hp (w : Finset ℕ) : Continuous (polynomial w) := by unfold polynomial; fun_prop
  have hi (w : Finset ℕ) := discrepancy_sub_continuous_shift_pow_intervalIntegrable
    (polynomial w) (hp w) 0 0 X 4
  simp only [add_zero] at hi
  have hj : IntervalIntegrable (fun u => ‖polynomial t u - polynomial s u‖^4) volume 0 X :=
    ((hp t).sub (hp s)).norm.pow 4 |>.intervalIntegrable 0 X
  unfold evenMoment
  simp only [Nat.reduceMul]
  calc
    _ ≤ ∫ u in (0:ℝ)..X, 8 * (‖discrepancy u - polynomial t u‖^4 +
        ‖polynomial t u - polynomial s u‖^4) := by
      apply intervalIntegral.integral_mono_on hX (hi s) (((hi t).add hj).const_mul _)
      intro u _
      have hn : ‖discrepancy u - polynomial s u‖ ≤
          ‖discrepancy u - polynomial t u‖ + ‖polynomial t u - polynomial s u‖ := by
        calc
          _ = ‖(discrepancy u - polynomial t u) + (polynomial t u - polynomial s u)‖ := by
            congr 1
            ring
          _ ≤ _ := norm_add_le _ _
      have h4 := RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred
        (norm_nonneg (discrepancy u - polynomial t u))
        (norm_nonneg (polynomial t u - polynomial s u)) 4 (by decide)
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans (by norm_num at h4 ⊢; exact h4)
    _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi t) hj]

private theorem swap_fourth (s t : Finset ℕ) (X : ℝ) :
    evenMoment (fun u => polynomial s u - polynomial t u) 2 0 X =
      evenMoment (fun u => polynomial t u - polynomial s u) 2 0 X := by
  unfold evenMoment
  apply intervalIntegral.integral_congr
  intro u _
  change ‖polynomial s u - polynomial t u‖^4 = ‖polynomial t u - polynomial s u‖^4
  rw [norm_sub_rev (polynomial s u) (polynomial t u)]

/-- A smaller fixed positive power of the height is sufficient and necessary.
The polynomial cutoff transfer is unconditional; the approximation of the
actual zero count by the shorter polynomial is the arithmetic obligation. -/
theorem unshiftedSelbergFourthMoment_iff_reduced {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    UnshiftedSelbergFourthMoment ↔ ReducedSelbergFourthMoment θ := by
  constructor
  · rintro ⟨V,hV⟩
    refine ⟨8 * (V + 848/θ^2), ?_⟩
    filter_upwards [hV,eventually_selberg_prime_band_fourth hθ hθ',
      eventually_ge_atTop (0:ℝ)] with T hr hb ht
    have tr := residual_fourth_transfer (primeCutoff (selbergReducedCutoff θ T))
      (primeCutoff (Real.sqrt (2*T))) (X := 2*T) (by positivity)
    nlinarith only [tr,hr,hb]
  · rintro ⟨V,hV⟩
    refine ⟨8 * (V + 848/θ^2), ?_⟩
    filter_upwards [hV,eventually_selberg_prime_band_fourth hθ hθ',
      eventually_ge_atTop (0:ℝ)] with T hr hb ht
    have tr := residual_fourth_transfer (primeCutoff (Real.sqrt (2*T)))
      (primeCutoff (selbergReducedCutoff θ T)) (X := 2*T) (by positivity)
    rw [swap_fourth] at hb
    nlinarith only [tr,hr,hb]

/-- Transport Goldston's classical argument estimate at the reduced cutoff
into the actual zero-count convention. The count and the conventional argument
differ by one off the zero ordinates. The latter form a null set. -/
theorem unshiftedSelbergFourthMoment_of_classical_reduced
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (S : ℝ → ℝ) (hnorm : ∀ t, 0 < t → RvM.GoodHeight t → discrepancy t = S t + 1)
    {C : ℝ} (hsource : ∀ᶠ T : ℝ in atTop,
      evenMoment (fun t => S t - polynomial (primeCutoff (selbergReducedCutoff θ T)) t)
        2 0 (2*T) ≤ (2*T)*C) :
    UnshiftedSelbergFourthMoment := by
  apply (unshiftedSelbergFourthMoment_iff_reduced hθ hθ').mpr
  refine ⟨16*(C+1), ?_⟩
  filter_upwards [hsource,eventually_ge_atTop (0:ℝ)] with T hT ht
  let X := 2*T
  let p := polynomial (primeCutoff (selbergReducedCutoff θ T))
  have hp : Continuous p := by
    change Continuous (polynomial (primeCutoff (selbergReducedCutoff θ T)))
    unfold polynomial
    fun_prop
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hf (c : ℝ) : IntervalIntegrable (fun t => ‖discrepancy t - (p t+c)‖^4) volume 0 X := by
    simpa only [add_zero] using discrepancy_sub_continuous_shift_pow_intervalIntegrable
      (fun t => p t+c) (hp.add continuous_const) 0 0 X 4
  have hclass : evenMoment (fun t => discrepancy t - (p t+1)) 2 0 X =
      evenMoment (fun t => S t - p t) 2 0 X := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_goodHeight] with t hg
    intro hmem
    rw [Set.uIoc_of_le hX] at hmem
    change ‖discrepancy t - (p t+1)‖^4 = ‖S t-p t‖^4
    rw [hnorm t hmem.1 hg]
    congr 2
    ring
  have hr : evenMoment (fun t => discrepancy t - (p t+1)) 2 0 X ≤ X*C :=
    hclass.trans_le hT
  have hf0 : IntervalIntegrable (fun t => ‖discrepancy t - p t‖^4) volume 0 X := by
    simpa only [add_zero] using hf 0
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 X := intervalIntegrable_const
  have hcomp : evenMoment (fun t => discrepancy t - p t) 2 0 X ≤
      8 * (evenMoment (fun t => discrepancy t - (p t+1)) 2 0 X + X) := by
    unfold evenMoment
    simp only [Nat.reduceMul]
    calc
      _ ≤ ∫ t in (0:ℝ)..X, 8*(‖discrepancy t-(p t+1)‖^4+1) := by
        apply intervalIntegral.integral_mono_on hX hf0 (((hf 1).add hc).const_mul _)
        intro t _
        let a := discrepancy t - (p t+1)
        have eqn : discrepancy t-p t = a+1 := by dsimp [a]; ring
        have habs : ‖discrepancy t-p t‖ ≤ ‖a‖+1 := by
          rw [eqn]
          simpa only [norm_one] using norm_add_le a (1:ℝ)
        have h4 := RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred (norm_nonneg a)
          (zero_le_one : (0:ℝ) ≤ 1) 4 (by decide)
        apply (pow_le_pow_left₀ (norm_nonneg _) habs 4).trans
        simpa only [Nat.reduceSub, Nat.reducePow, one_pow, show (2:ℝ)^3 = 8 by norm_num] using h4
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf 1) hc,
          intervalIntegral.integral_const]
        simp
  change evenMoment (fun t => discrepancy t - p t) 2 0 X ≤ _
  dsimp only [X] at hr hcomp ⊢
  nlinarith only [hr,hcomp]

end RiemannResearch.Analysis.MontgomeryPositiveGap
