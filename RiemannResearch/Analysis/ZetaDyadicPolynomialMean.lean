import RiemannResearch.Analysis.DirichletPolynomialMeanValue
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Uniform plain zeta mean from the Euler remainder

We use the actual summation-by-parts identity at N = ceil S and the translated
Dirichlet polynomial mean value.  A dyadic L² bound on the tail before
multiplication by s is all that is needed for a single constant on the closed
strip.  Compare Donà, Helfgott and Zúñiga Alterman, J. Théor. Nombres Bordeaux
34 (2022), §4.1, equations (4.2)–(4.3).
-/

noncomputable section
open Complex Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis

def zetaMeanPrefix (N : ℕ) (σ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (Real.exp (-σ * Real.log n) : ℂ) * Complex.exp (I * t * (-Real.log n))

theorem zetaMeanPrefix_eq (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) = zetaMeanPrefix N σ t := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this; linarith
  have hf : (Finset.range (N + 1)).erase 0 = Finset.Icc 1 N := by
    ext k; simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  have h := Finset.sum_erase_add (Finset.range (N + 1)) (fun n : ℕ => 1 / (n : ℂ) ^ z)
    (Finset.mem_range.mpr (show 0 < N + 1 by omega))
  simp [hf, Complex.zero_cpow hz] at h
  change (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ z) = _
  simp only [one_div]
  rw [← h]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  rw [Complex.cpow_def_of_ne_zero (show (n : ℂ) ≠ 0 by exact_mod_cast hn'.ne'),
    ← Complex.exp_neg, Complex.ofReal_exp,← Complex.exp_add]
  rw [show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) by
    simpa using (Complex.ofReal_log hnR.le).symm]
  congr 1
  dsimp [z]
  push_cast
  ring

private theorem zetaMeanPrefix_dyadic {N : ℕ} (hN : 0 < N) {σ S : ℝ}
    (hσ : 1 / 2 ≤ σ) (hS : 1 ≤ S) :
    (∫ t in S..2 * S, ‖zetaMeanPrefix N σ t‖ ^ 2) ≤ (12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)) * (S + N) * (1 + Real.log N) := by
  let a (n : ℕ) : ℂ := (Real.exp (-σ * Real.log n) : ℂ)
  have ha : (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ≤ 1 + Real.log N := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hpos : 0 < (n : ℝ) := zero_lt_one.trans_le h1
        simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [← Real.exp_nat_mul, one_div,← Real.exp_log hpos,← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        simp only [Real.log_exp, Nat.cast_ofNat]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hσ) (Real.log_nonneg h1)]
      _ = (harmonic N : ℝ) := by simp [harmonic_eq_sum_Icc, one_div]
      _ ≤ _ := harmonic_le_one_add_log N
  have hw := dirichlet_polynomial_second_moment_window_le N a (show S ≤ 2 * S by linarith) hN
  rw [show 2 * S - S = S by ring] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left ha (by positivity))

/-- The summation-by-parts tail has a factor s on the block. Its unmultiplied
L² cost of order 1 / S gives a uniform O(S log S) plain mean square. -/
theorem plainZeta_dyadic_mean_and_residual_of_eulerTail {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ {N : ℕ}, 1 ≤ N → ∀ {σ S : ℝ}, 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ S → S ≤ (N : ℝ) →
      (∫ t in S..2 * S, ‖(∫ x in Ioi (N : ℝ),
        ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1))‖ ^ 2) ≤ C / S) :
    ∃ B H : ℝ, 0 ≤ B ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      (∫ t in S..2 * S, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ B * S * Real.log S ∧
      (∫ t in S..2 * S, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - zetaMeanPrefix ⌈S⌉₊ σ t‖ ^ 2) ≤ B * S := by
  let D := 12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨27 * D + 27 + 27 * C, Real.exp 1, by positivity, Real.one_lt_exp_iff.mpr zero_lt_one,?_⟩
  intro S hS σ hσ
  let N := ⌈S⌉₊
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let P := zetaMeanPrefix N σ
  let J (t : ℝ) : ℂ := ∫ x in Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (z t + 1)
  let E (t : ℝ) : ℂ := -((N : ℂ) ^ (1 - z t)) / (1 - z t) + (-((N : ℂ) ^ (-z t))) / 2
  have hS1 : 1 ≤ S := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hS
  have hSp : 0 < S := zero_lt_one.trans_le hS1
  have hL : 1 ≤ Real.log S := by simpa using Real.log_le_log (Real.exp_pos 1) hS
  have hN : S ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) ≤ 2 * S := (Nat.ceil_lt_add_one hSp.le).le.trans (by linarith)
  have hN1 : 1 ≤ N := by exact_mod_cast hS1.trans hN
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hσp : 0 < σ := by linarith only [hσ.1]
  have hst : S ≤ 2 * S := by linarith
  have hrepr (t : ℝ) (ht : t ∈ Icc S (2 * S)) : riemannZeta (z t) = P t + E t + z t * J t := by
    have hre : (z t).re = σ := by simp [z]
    have hz : z t ≠ 1 := by intro hh; have he := congrArg Complex.im hh; simp [z] at he; linarith only [hSp, ht.1, he]
    rw [← Zeta0EqZeta (N := N) (by omega) (hre.symm ▸ hσp) hz]
    unfold riemannZeta0
    rw [show (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ (z t)) = P t from zetaMeanPrefix_eq N hσp t]
    dsimp only [E, J]
    ring
  have hE (t : ℝ) (ht : t ∈ Icc S (2 * S)) : ‖E t‖ ≤ 3 := by
    have hnr : 1 ≤ (N : ℝ) := by exact_mod_cast hN1
    have hre : (z t).re = σ := by simp [z]
    have hh : t ≤ ‖1 - z t‖ := by
      have hv := Complex.abs_im_le_norm (1 - z t)
      simpa [z, abs_of_nonneg (hSp.le.trans ht.1)] using hv
    have hn1 := Real.rpow_le_rpow_of_exponent_le hnr (show 1 - σ ≤ 1 by linarith)
    rw [Real.rpow_one] at hn1
    have hsmall := Real.rpow_le_one_of_one_le_of_nonpos hnr (neg_nonpos.mpr hσp.le)
    apply (norm_add_le _ _).trans
    simp only [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos (show 0 < N by omega),
      Complex.sub_re, Complex.one_re, Complex.neg_re, hre]
    have ha : (N : ℝ) ^ (1 - σ) / ‖1 - z t‖ ≤ 2 := (div_le_iff₀ (hSp.trans_le (ht.1.trans hh))).2
      (hn1.trans (by linarith only [hN', ht.1, hh]))
    norm_num only [Complex.norm_ofNat]
    linarith only [ha, hsmall]
  have hpC : Continuous P := by
    change Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
      (Real.exp (-σ * Real.log n) : ℂ) * Complex.exp (I * t * (-Real.log n)))
    fun_prop
  have hzC : Continuous z := by dsimp [z]; fun_prop
  have hzone (t : ℝ) (ht : t ∈ uIcc S (2 * S)) : z t ≠ 1 := by
    rw [uIcc_of_le hst] at ht
    intro hh; have e := congrArg Complex.im hh
    simp [z] at e
    linarith only [e, ht.1, hSp]
  have hz0 (t : ℝ) : z t ≠ 0 := by
    intro hh; have e := congrArg Complex.re hh; simp [z] at e; linarith
  have hzc : ContinuousOn (fun t => riemannZeta (z t)) (uIcc S (2 * S)) := fun t ht =>
    ((analyticAt_riemannZeta (hzone t ht)).continuousAt.comp hzC.continuousAt).continuousWithinAt
  have hNc (f : ℝ → ℂ) (hf : Continuous f) : Continuous (fun t => (N : ℂ) ^ (f t)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hn]; fun_prop
  have hEC : ContinuousOn E (uIcc S (2 * S)) := by
    apply ContinuousOn.add
    · exact (hNc _ (continuous_const.sub hzC)).neg.continuousOn.div
        (continuous_const.sub hzC).continuousOn (fun t ht => sub_ne_zero.mpr (hzone t ht).symm)
    · exact ((hNc _ hzC.neg).neg.div_const 2).continuousOn
  have hJC : ContinuousOn J (uIcc S (2 * S)) := by
    apply (((hzc.sub hpC.continuousOn).sub hEC).div hzC.continuousOn (fun t _ => hz0 t)).congr
    intro t ht
    have hh := hrepr t (by rwa [← uIcc_of_le hst])
    apply (eq_div_iff (hz0 t)).2
    change J t * z t = riemannZeta (z t) - P t - E t
    rw [hh]
    ring
  let q (t : ℝ) := 3 * ‖P t‖ ^ 2 + 27 + (27 * S ^ 2) * ‖J t‖ ^ 2
  have hpc := hpC.norm.pow 2
  have hjc := hJC.norm.pow 2
  have hqc : ContinuousOn q (uIcc S (2 * S)) :=
    ((continuousOn_const.mul hpc.continuousOn).add continuousOn_const).add (continuousOn_const.mul hjc)
  have hpoint (t : ℝ) (ht : t∈Icc S (2 * S)) : ‖riemannZeta (z t)‖ ^ 2 ≤ q t := by
    have hz : ‖z t‖ ≤ 3 * S := by
      have hh := Complex.norm_le_abs_re_add_abs_im (z t)
      simp [z, abs_of_nonneg hσp.le, abs_of_nonneg (hSp.le.trans ht.1)] at hh
      linarith only [hh, hσ.2, ht.2, hS1]
    have hh := norm_add_le (P t + E t) (z t * J t)
    rw [norm_mul] at hh
    have hZ := mul_le_mul_of_nonneg_right hz (norm_nonneg (J t))
    have hu : ‖riemannZeta (z t)‖ ≤ ‖P t‖ + 3 + (3 * S) * ‖J t‖ := by
      rw [hrepr t ht]
      linarith only [hh, hZ, norm_add_le (P t) (E t), hE t ht]
    have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
    dsimp [q]
    nlinarith only [hv, sq_nonneg (‖P t‖ - 3), sq_nonneg (‖P t‖ - 3 * S * ‖J t‖), sq_nonneg (3 - 3 * S * ‖J t‖)]
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => ‖riemannZeta (z t)‖ ^ 2) (g := q) hst (hzc.norm.pow 2).intervalIntegrable hqc.intervalIntegrable hpoint
  have hI (a b : ℝ) : IntervalIntegrable (fun t => 3 * ‖P t‖ ^ 2) volume a b :=
    (continuous_const.mul hpc).intervalIntegrable a b
  dsimp only [q] at hmain
  rw [intervalIntegral.integral_add (f := fun t => 3 * ‖P t‖ ^ 2 + 27)
      (g := fun t => (27 * S ^ 2) * ‖J t‖ ^ 2)
      ((hI _ _).add (continuous_const.intervalIntegrable _ _))
      (continuousOn_const.mul hjc).intervalIntegrable,
    intervalIntegral.integral_add (f := fun t => 3 * ‖P t‖ ^ 2)
      (g := fun _ => (27 : ℝ)) (hI _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, show 2 * S - S = S by ring] at hmain
  have hpp := zetaMeanPrefix_dyadic (N := N) (by omega) hσ.1 hS1
  have hlN : Real.log N ≤ Real.log 2 + Real.log S := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hSp.ne']
    exact Real.log_le_log (hSp.trans_le hN) hN'
  have hpp' : (∫ t in S..2 * S, ‖P t‖ ^ 2) ≤ 9 * D * S * Real.log S := by
    apply hpp.trans
    change D * (S + N) * (1 + Real.log N) ≤ _
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hA : S + N ≤ 3 * S := by linarith only [hN']
    have hB : 1 + Real.log N ≤ 3 * Real.log S := by linarith only [hL, hlN, h1]
    have hx := mul_le_mul hA hB (show 0 ≤ 1 + Real.log N by linarith [Real.log_nonneg (hS1.trans hN)]) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hx hD]
  have htail' := mul_le_mul_of_nonneg_left (htail hN1 hσ.1 hσ.2 hS1 hN) (show 0 ≤ 27 * S ^ 2 by positivity)
  have herr : (27 * S ^ 2) * (C / S) = 27 * C * S := by field_simp
  rw [herr] at htail'
  constructor
  · change _ ≤ (27 * D + 27 + 27 * C) * S * Real.log S
    nlinarith only [hmain, hpp', htail', mul_nonneg hSp.le (sub_nonneg.mpr hL),
      mul_nonneg (mul_nonneg hC hSp.le) (sub_nonneg.mpr hL)]
  · let R (t : ℝ) := riemannZeta (z t) - P t
    change (∫ t in S..2 * S, ‖R t‖ ^ 2) ≤ (27 * D + 27 + 27 * C) * S
    have hpt (t : ℝ) (ht : t∈Icc S (2 * S)) : ‖R t‖ ^ 2 ≤ 27 + (27 * S ^ 2) * ‖J t‖ ^ 2 := by
      have hz : ‖z t‖ ≤ 3 * S := by
        have hh := Complex.norm_le_abs_re_add_abs_im (z t)
        simp [z, abs_of_nonneg hσp.le, abs_of_nonneg (hSp.le.trans ht.1)] at hh
        linarith only [hh, hσ.2, ht.2, hS1]
      have hrepr' : R t = E t + z t * J t := by dsimp [R]; rw [hrepr t ht]; ring
      rw [hrepr']
      have hn := norm_add_le (E t) (z t * J t)
      rw [norm_mul] at hn
      have hu : ‖E t + z t * J t‖ ≤ 3 + 3 * S * ‖J t‖ := by
        linarith only [hn, hE t ht, mul_le_mul_of_nonneg_right hz (norm_nonneg (J t))]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (3 - 3 * S * ‖J t‖),
        sq_nonneg (S * ‖J t‖)]
    have hh := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun t => ‖R t‖ ^ 2) (g := fun t => 27 + (27 * S ^ 2) * ‖J t‖ ^ 2)
      hst ((hzc.sub hpC.continuousOn).norm.pow 2).intervalIntegrable
      (continuousOn_const.add (continuousOn_const.mul hjc)).intervalIntegrable hpt
    rw [intervalIntegral.integral_add (f := fun _ => (27 : ℝ)) (g := fun t => (27 * S ^ 2) * ‖J t‖ ^ 2)
      (continuous_const.intervalIntegrable _ _) (continuousOn_const.mul hjc).intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      show 2 * S - S = S by ring] at hh
    nlinarith only [hh, htail', mul_nonneg hD hSp.le]

theorem plainZeta_dyadic_mean_of_eulerTail {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ {N : ℕ}, 1 ≤ N → ∀ {σ S : ℝ}, 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ S → S ≤ (N : ℝ) →
      (∫ t in S..2 * S, ‖(∫ x in Ioi (N : ℝ),
        ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1))‖ ^ 2) ≤ C / S) :
    ∃ B H : ℝ, 0 ≤ B ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      (∫ t in S..2 * S, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ B * S * Real.log S := by
  obtain ⟨B, H, hB, hH, hm⟩ := plainZeta_dyadic_mean_and_residual_of_eulerTail hC htail
  exact ⟨B, H, hB, hH, fun S hS σ hσ => (hm S hS σ hσ).1⟩

#print axioms plainZeta_dyadic_mean_of_eulerTail
end RiemannResearch.Analysis
