import RiemannResearch.Analysis.SelbergFourthProvider

/-!
# Dyadic Selberg fourth approximation bounds imply the global bound

For a fixed power at most 1 / 8 freeze the endpoint prime cutoff. On blocks
above the square root of the global height, use the short prime-band estimate.
On the initial interval use the pointwise zero-count and prime bounds.
The interval [0,X] is covered without assuming a uniform short-interval
estimate for the actual zeta argument.
The external dyadic target matches the scale in Simonič, Trudgian and
Turnage-Butterbaugh, Theorem 5 (16), https://arxiv.org/pdf/2010.10675#page=7.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

open ActualZeroDiscrepancy MicroscopicSelbergPrimeTrace RiemannResearch.HighMomentTransfer

/-- The discrepancy at one height, compared with primes through U ^ c on [U,2U]. -/
def DyadicSelbergFourthMoment (c : ℝ) : Prop :=
  ∃ D : ℝ, ∀ᶠ U : ℝ in atTop,
    evenMoment (fun t => discrepancy t - polynomial (primeCutoff (U ^ c)) t)
      2 U (2 * U) ≤ D*U

private theorem residual_integrable (s : Finset ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖discrepancy t - polynomial s t‖^4) volume a b := by
  have hc : Continuous (polynomial s) := by unfold polynomial; fun_prop
  simpa only [add_zero] using discrepancy_sub_continuous_shift_pow_intervalIntegrable
    (polynomial s) hc 0 a b 4

private theorem band_swap (s t : Finset ℕ) (X : ℝ) :
    evenMoment (fun u => polynomial s u - polynomial t u) 2 0 X =
      evenMoment (fun u => polynomial t u - polynomial s u) 2 0 X := by
  unfold evenMoment
  apply intervalIntegral.integral_congr
  intro u _
  change ‖polynomial s u-polynomial t u‖^4 = ‖polynomial t u-polynomial s u‖^4
  rw [norm_sub_rev (polynomial s u) (polynomial t u)]

private theorem polynomial_abs_le_cutoff {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    |polynomial (primeCutoff y) t| ≤ y := by
  let s := primeCutoff y
  unfold polynomial
  calc
    _ ≤ ∑ p ∈ s, |(-(Real.pi*Real.sqrt p)⁻¹)*Real.sin (t*Real.log p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hpo : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have hsp : 1 ≤ Real.sqrt (p:ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hpo
      have hpip : 1 ≤ Real.pi*Real.sqrt (p:ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hsp
      rw [abs_mul,abs_neg,abs_inv,abs_of_pos (zero_lt_one.trans_le hpip)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_nonneg.mpr
        (zero_le_one.trans hpip))).trans (by simpa using inv_le_one_of_one_le₀ hpip)
    _ = (s.card : ℝ) := by simp
    _ ≤ (⌊y⌋₊ : ℝ) := by
      have hcard := Finset.card_le_card (show s ⊆ Finset.Ioc 0 ⌊y⌋₊ from
        fun _ hp => (Finset.mem_filter.mp hp).1)
      simpa using (Nat.cast_le.mpr hcard : (s.card : ℝ) ≤ (Finset.Ioc 0 ⌊y⌋₊).card)
    _ ≤ _ := Nat.floor_le hy

private theorem quartic_window_transfer (s t : Finset ℕ) {a b : ℝ} (hab : a ≤ b) :
    evenMoment (fun u => discrepancy u - polynomial s u) 2 a b ≤
      8*(evenMoment (fun u => discrepancy u - polynomial t u) 2 a b +
        evenMoment (fun u => polynomial t u - polynomial s u) 2 a b) := by
  have hc (w : Finset ℕ) : Continuous (polynomial w) := by unfold polynomial; fun_prop
  have he : IntervalIntegrable (fun u => ‖polynomial t u - polynomial s u‖^4) volume a b :=
    (((hc t).sub (hc s)).norm.pow 4).intervalIntegrable (μ := volume) a b
  unfold evenMoment
  simp only [Nat.reduceMul]
  calc
    _ ≤ ∫ u in a..b, 8*(‖discrepancy u-polynomial t u‖^4 +
        ‖polynomial t u-polynomial s u‖^4) := by
      apply intervalIntegral.integral_mono_on hab (residual_integrable s a b)
        (((residual_integrable t a b).add he).const_mul _)
      intro u _
      have h := norm_add_le (discrepancy u-polynomial t u) (polynomial t u-polynomial s u)
      rw [show (discrepancy u-polynomial t u)+(polynomial t u-polynomial s u) =
        discrepancy u-polynomial s u by ring] at h
      have h4 := RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred
        (norm_nonneg (discrepancy u-polynomial t u)) (norm_nonneg (polynomial t u-polynomial s u))
        4 (by decide)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 4).trans (by norm_num at h4 ⊢; exact h4)
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (residual_integrable t a b) he]

private theorem dyadic_primitive_bound (F : ℝ → ℝ) {H B J D : ℝ}
    (hH : 0 < H) (hHB : H ≤ B) (hD : 0 ≤ D)
    (hhead : ∀ z, H ≤ z → z ≤ B → z ≤ 2 * H → F z ≤ J)
    (hblock : ∀ z, H ≤ z → 2 * z ≤ B → F (2 * z) - F z ≤ D * z) :
    F B ≤ J+D*B := by
  have hi : ∀ n : ℕ, ∀ z : ℝ, H ≤ z → z ≤ B → z ≤ H*2^n → F z ≤ J+D * z := by
    intro n
    induction n with
    | zero =>
      intro z hz hzb hu
      norm_num at hu
      have hh := hhead z hz hzb (by linarith)
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg hD (hH.le.trans hz)))
    | succ n ih =>
      intro z hz hzb hu
      by_cases hlow : z ≤ 2 * H
      · exact (hhead z hz hzb hlow).trans (le_add_of_nonneg_right (mul_nonneg hD (hH.le.trans hz)))
      have hhalf : H ≤ z/2 := by linarith
      rw [pow_succ] at hu
      have hw := hblock (z/2) hhalf (by linarith)
      rw [show 2*(z/2) = z by ring] at hw
      have hh := ih (z/2) hhalf (by linarith) (by linarith)
      linarith only [hh, hw]
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near ((one_le_div hH).mpr hHB) (by norm_num : (1:ℝ)<2)
  exact hi (n+1) B hHB le_rfl (((div_lt_iff₀ hH).mp hn).le.trans_eq (mul_comm _ _))

private theorem short_prime_fourth_of_dyadic {c : ℝ} (hc : 0 < c) (hc8 : c ≤ 1 / 8)
    (hs : DyadicSelbergFourthMoment c) :
    ∃ D : ℝ, ∀ᶠ B : ℝ in atTop,
      evenMoment (fun t => discrepancy t - polynomial (primeCutoff (B^c)) t)
        2 0 B ≤ D*B := by
  obtain ⟨D,hD⟩ := hs
  obtain ⟨U₀,hU⟩ := eventually_atTop.mp hD
  obtain ⟨C,hC,hpoint⟩ := exists_abs_discrepancy_le_log
  let K := Real.log 4 + 4
  let M := C*(9+Real.log 6)+1
  let d := 8*(max D 0+1908)
  refine ⟨2*M^4+d,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (U₀^2),
    eventually_ge_atTop ((Real.exp (K/c))^2)] with B hB hU₀ hK
  let H := Real.sqrt B
  let y := B^c
  let s := primeCutoff y
  let f := fun t : ℝ => ‖discrepancy t - polynomial s t‖^4
  let F := fun z : ℝ => ∫ t in (0:ℝ)..z, f t
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hH0 : 0 < H := Real.sqrt_pos.mpr hB0
  have hH2 : H^2 = B := Real.sq_sqrt hB0.le
  have hH1 : 1 ≤ H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB1
  have hHB : H ≤ B := by nlinarith only [hH1,hH2,sq_nonneg (H-1)]
  have hU₀H : U₀ ≤ H := by
    calc
      U₀ ≤ |U₀| := le_abs_self _
      _ = Real.sqrt (U₀^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ H := Real.sqrt_le_sqrt hU₀
  have heK : Real.exp (K/c) ≤ H := by
    calc
      Real.exp (K/c) = Real.sqrt ((Real.exp (K/c))^2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ H := Real.sqrt_le_sqrt hK
  have hU1 : 1 < H := by
    rw [show H = Real.sqrt B from rfl]
    exact (by simpa using (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ)<B by linarith)))
  have hKpos : 0 < K := by dsimp [K]; linarith [Real.log_nonneg (by norm_num : 1 ≤ (4:ℝ))]
  have hy0 : 0 < y := Real.rpow_pos_of_pos hB0 _
  have hsquare : y^2 ≤ H := by
    dsimp [y,H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num; linarith)
  have hG : (B^(1 / 8:ℝ))^4 = H := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, Real.sqrt_eq_rpow]
    norm_num
  have hOne : 1 ≤ B^(1 / 8:ℝ) := Real.one_le_rpow hB1 (by norm_num)
  have hMt : 0 ≤ M := by
    dsimp [M]
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)
    positivity
  have hhead (z : ℝ) (hz : H ≤ z) (_ : z ≤ B) (hzH : z ≤ 2 * H) :
      F z ≤ (2*M^4)*B := by
    have hz0 := hH0.le.trans hz
    have hm (t : ℝ) (ht : t ∈ Set.Icc 0 z) : f t ≤ M^4*H := by
      have hlog : Real.log (t+4) ≤ Real.log 6 + Real.log B := by
        rw [← Real.log_mul (by norm_num) hB0.ne']
        apply Real.log_le_log (by linarith [ht.1])
        linarith [ht.2, hHB, hB]
      have hr : Real.log B ≤ 8*B^(1 / 8:ℝ) := by
        rw [Real.rpow_def_of_pos hB0]
        nlinarith only [Real.add_one_le_exp (Real.log B * (1 / 8 : ℝ))]
      have hg0 : 0 ≤ 1 + Real.log 6 := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)]
      have hg : 1 + Real.log (t+4) ≤ (9+Real.log 6)*B^(1 / 8:ℝ) := by
        nlinarith only [hlog,hr,mul_le_mul_of_nonneg_left hOne hg0]
      have hpol := (polynomial_abs_le_cutoff hy0.le t).trans
        (Real.rpow_le_rpow_of_exponent_le hB1 hc8)
      have hab : ‖discrepancy t - polynomial s t‖ ≤ M*B^(1 / 8:ℝ) := by
        have hh := norm_sub_le (discrepancy t) (polynomial s t)
        simp only [Real.norm_eq_abs] at hh ⊢
        dsimp only [M]
        nlinarith only [hh,(hpoint t ht.1).trans (mul_le_mul_of_nonneg_left hg hC.le),hpol]
      change ‖discrepancy t-polynomial s t‖^4 ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hab 4).trans_eq (by rw [mul_pow,hG])
    calc
      F z ≤ ∫ _t in (0:ℝ)..z, M^4*H := intervalIntegral.integral_mono_on hz0
        (residual_integrable s _ _) intervalIntegrable_const hm
      _ = z*(M^4*H) := by simp <;> ring
      _ ≤ (2 * H)*(M^4*H) := mul_le_mul_of_nonneg_right hzH
        (mul_nonneg (pow_nonneg hMt 4) hH0.le)
      _ = (2*M^4)*B := by rw [← hH2]; ring
  have hblock (U : ℝ) (hHU : H ≤ U) (hUB : 2 * U ≤ B) : F (2 * U) - F U ≤ d*U := by
    have hU1' := hU1.trans_le hHU
    have hu₀ := zero_lt_one.trans hU1'
    have hU₂ : U ≤ B := by linarith
    let x := U ^ c
    have hx1 : 1 < x := Real.one_lt_rpow hU1' hc
    have hxy : x ≤ y := Real.rpow_le_rpow hu₀.le hU₂ hc.le
    have hy2 := hsquare.trans hHU
    have hhlog : Real.log B ≤ 2*Real.log U := by
      have hb := Real.log_le_log hB0 (show B ≤ U^2 by rw [← hH2]; exact pow_le_pow_left₀ hH0.le hHU 2)
      simpa only [Real.log_pow,Nat.cast_ofNat] using hb
    have hk : K/c ≤ Real.log U := by
      calc
        _ = Real.log (Real.exp (K/c)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (heK.trans hHU)
    have hb3 : (Real.log y + K) / Real.log x ≤ 3 := by
      apply (div_le_iff₀ (Real.log_pos hx1)).mpr
      dsimp only [x,y]
      rw [Real.log_rpow hB0,Real.log_rpow hu₀]
      have hk' := (div_le_iff₀ hc).mp hk
      nlinarith only [hk',mul_le_mul_of_nonneg_left hhlog hc.le]
    have hbpos : 0 ≤ (Real.log y + K) / Real.log x := div_nonneg
      (add_nonneg (Real.log_nonneg (Real.one_le_rpow hB1 hc.le)) hKpos.le) (Real.log_pos hx1).le
    have hp := selberg_prime_band_fourth (X := 2 * U) (by positivity) hx1 hxy
      (hy2.trans (by linarith))
    have hb : evenMoment (fun t => polynomial (primeCutoff x) t - polynomial s t)
        2 U (2 * U) ≤ 1908*U := by
      have hcontinuous (k : Finset ℕ) : Continuous (polynomial k) := by unfold polynomial; fun_prop
      have hint := (((hcontinuous (primeCutoff x)).sub (hcontinuous s)).norm.pow 4).intervalIntegrable
        (μ := volume) 0 (2 * U)
      calc
        _ ≤ evenMoment (fun t => polynomial (primeCutoff x) t-polynomial s t) 2 0 (2 * U) :=
          intervalIntegral.integral_mono_interval hu₀.le (by linarith) le_rfl
            (Filter.Eventually.of_forall fun _ => by positivity) hint
        _ = evenMoment (fun t => polynomial s t-polynomial (primeCutoff x) t) 2 0 (2 * U) :=
          band_swap _ _ _
        _ ≤ _ := hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbpos hb3 2)
          (show 0 ≤ 106*(2 * U) by positivity)).trans_eq (by ring))
    have hl := hU U (hU₀H.trans hHU)
    have htr := quartic_window_transfer s (primeCutoff x) (show U ≤ 2 * U by linarith)
    have hint := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (residual_integrable s 0 U) (residual_integrable s U (2 * U))
    have heq : F (2 * U) - F U = evenMoment (fun t => discrepancy t-polynomial s t) 2 U (2 * U) := by
      dsimp only [F,f,evenMoment]
      linarith only [hint]
    rw [heq]
    dsimp only [d]
    nlinarith only [htr,hl,hb, mul_le_mul_of_nonneg_right (le_max_left D 0) hu₀.le]
  have ht := dyadic_primitive_bound F hH0 hHB (by dsimp [d]; positivity)
    hhead hblock
  change F B ≤ _
  linarith only [ht]

/-- A dyadic approximation at any fixed positive power c≤1 / 8 promotes to
the actual zero-count approximation at Goldston's full square-root cutoff. -/
theorem unshiftedSelbergFourthMoment_of_dyadic_short {c : ℝ}
    (hc : 0 < c) (hc8 : c ≤ 1 / 8) (hs : DyadicSelbergFourthMoment c) :
    UnshiftedSelbergFourthMoment := by
  obtain ⟨D,hD⟩ := short_prime_fourth_of_dyadic hc hc8 hs
  apply (unshiftedSelbergFourthMoment_iff_reduced (θ := 2*c) (by positivity) (by linarith)).mpr
  refine ⟨2*D,?_⟩
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hD
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have ht := hT₀ (2*T) (by linarith [le_max_left T₀ 1,le_max_right T₀ 1])
  have hTpos : 0 < T := by linarith [le_max_right T₀ 1]
  have ht' : 0 < 2*T := by positivity
  have hy : selbergReducedCutoff (2*c) T = (2*T)^c := by
    unfold selbergReducedCutoff
    rw [Real.sqrt_eq_rpow, Real.log_rpow ht', Real.rpow_def_of_pos ht']
    congr 1
    ring
  rw [hy]
  linarith only [ht]

/-- The short dyadic estimate in the classical argument convention suffices.
Only values at positive good heights enter the normalization. -/
theorem unshiftedSelbergFourthMoment_of_classical_dyadic {c : ℝ}
    (hc : 0 < c) (hc8 : c ≤ 1 / 8)
    (S : ℝ → ℝ) (hnorm : ∀ t, 0 < t → RvM.GoodHeight t → discrepancy t = S t + 1)
    {C : ℝ} (hsource : ∀ᶠ U : ℝ in atTop,
      evenMoment (fun t => S t - polynomial (primeCutoff (U ^ c)) t)
        2 U (2 * U) ≤ C * U) : UnshiftedSelbergFourthMoment := by
  apply unshiftedSelbergFourthMoment_of_dyadic_short hc hc8
  refine ⟨8*(C+1),?_⟩
  filter_upwards [hsource,eventually_ge_atTop (0:ℝ)] with U hsource hU
  let p := polynomial (primeCutoff (U ^ c))
  have hp : Continuous p := by
    change Continuous (polynomial (primeCutoff (U ^ c)))
    unfold polynomial
    fun_prop
  have hU₂ : U ≤ 2 * U := by linarith
  have hf (d : ℝ) : IntervalIntegrable (fun t => ‖discrepancy t - (p t+d)‖^4)
      volume U (2 * U) := by
    simpa only [add_zero] using discrepancy_sub_continuous_shift_pow_intervalIntegrable
      (fun t => p t+d) (hp.add continuous_const) 0 U (2 * U) 4
  have hclass : evenMoment (fun t => discrepancy t - (p t+1)) 2 U (2 * U) =
      evenMoment (fun t => S t - p t) 2 U (2 * U) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_goodHeight] with t hg
    intro hmem
    rw [Set.uIoc_of_le hU₂] at hmem
    change ‖discrepancy t - (p t+1)‖^4 = ‖S t-p t‖^4
    rw [hnorm t (hU.trans_lt hmem.1) hg]
    congr 2
    ring
  have hr : evenMoment (fun t => discrepancy t - (p t+1)) 2 U (2 * U) ≤ C * U :=
    hclass.trans_le hsource
  have hf0 : IntervalIntegrable (fun t => ‖discrepancy t - p t‖^4) volume U (2 * U) := by
    simpa only [add_zero] using hf 0
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume U (2 * U) :=
    intervalIntegrable_const
  have hcomp : evenMoment (fun t => discrepancy t - p t) 2 U (2 * U) ≤
      8 * (evenMoment (fun t => discrepancy t - (p t+1)) 2 U (2 * U) + U) := by
    unfold evenMoment
    simp only [Nat.reduceMul]
    calc
      _ ≤ ∫ t in U..(2 * U), 8*(‖discrepancy t-(p t+1)‖^4+1) := by
        apply intervalIntegral.integral_mono_on hU₂ hf0 (((hf 1).add hconst).const_mul _)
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
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf 1) hconst,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul,mul_one]
        ring
  change evenMoment (fun t => discrepancy t - p t) 2 U (2 * U) ≤ _
  nlinarith only [hr,hcomp]

/-- The source premise written in the repository's right-continuous
classical argument convention, with the constant one explicit. -/
theorem unshiftedSelbergFourthMoment_of_normalized_dyadic {c C : ℝ}
    (hc : 0 < c) (hc8 : c ≤ 1 / 8) (hs : ∀ᶠ U : ℝ in atTop,
      evenMoment (fun t => discrepancy t - 1 - polynomial (primeCutoff (U ^ c)) t)
        2 U (2 * U) ≤ C * U) : UnshiftedSelbergFourthMoment :=
  unshiftedSelbergFourthMoment_of_classical_dyadic hc hc8 (fun t => discrepancy t-1)
    (fun t _ _ => by ring) hs

end RiemannResearch.Analysis.MontgomeryPositiveGap
