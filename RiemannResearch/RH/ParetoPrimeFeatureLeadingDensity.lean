import RiemannResearch.RH.ParetoPrimeFeatureEscape
import RiemannResearch.RH.ParetoResiduePhysicalAsymptotic

/-! # Leading local density of the actual prime-period feature

At a fixed critical-line height, the logarithmically scaled rank-one legal
density has an explicit limit. The global envelope yields the same coefficient
for its trace on every fixed set of finite Lebesgue measure. -/
noncomputable section

namespace RiemannResearch.RH.Pareto
open Filter MeasureTheory Set
open scoped Topology
open MellinFrequency (criticalPoint criticalPoint_re criticalPoint_ne_zero criticalPoint_ne_one)

private theorem critical_power_norm_sq {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ (-criticalPoint t)‖ ^ 2 = 1 / (p : ℝ) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ hpC,
    Complex.norm_natCast_cpow_of_pos hp]
  rw [Complex.add_re, Complex.neg_re, criticalPoint_re]
  norm_num [Real.rpow_neg_one, one_div]

/-- The conductor factor has the same leading squared modulus for every
height schedule. Its oscillating phase is removed before taking the limit. -/
theorem prime_scaled_mellin_symbol_tendsto (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (hp : ∀ j, 0 < P j) (t : ℕ → ℝ) :
    Tendsto (fun j => (P j : ℝ) *
      ‖1 / (P j : ℂ) - (P j : ℂ) ^ (-criticalPoint (t j))‖ ^ 2) atTop (𝓝 1) := by
  let a (j : ℕ) : ℂ := 1 / (P j : ℂ)
  let b (j : ℕ) : ℂ := (P j : ℂ) ^ (-criticalPoint (t j))
  have hpr (j : ℕ) : (P j : ℝ) ≠ 0 := by exact_mod_cast (hp j).ne'
  have hb (j : ℕ) : ‖b j‖ ^ 2 = 1 / (P j : ℝ) := critical_power_norm_sq (hp j) (t j)
  have hb0 (j : ℕ) : b j ≠ 0 := by
    intro h
    have hsq := hb j
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (one_div_ne_zero (hpr j)) hsq.symm
  have hs (j : ℕ) : ‖a j / b j‖ ^ 2 = 1 / (P j : ℝ) := by
    rw [norm_div, div_pow, hb]
    dsimp only [a]
    rw [norm_div, norm_one, Complex.norm_natCast]
    field_simp [hpr j] <;> ring
  have hinv : Tendsto (fun j => 1 / (P j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hP)
  have hratio : Tendsto (fun j => a j / b j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hroot := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hinv
    rw [Real.sqrt_zero] at hroot
    apply hroot.congr' (Eventually.of_forall fun j => ?_)
    change Real.sqrt (1 / (P j : ℝ)) = ‖a j / b j‖
    rw [← hs j, Real.sqrt_sq (norm_nonneg _)]
  have hdiff : Tendsto (fun j => a j / b j - 1) atTop (𝓝 (0 - 1 : ℂ)) :=
    hratio.sub tendsto_const_nhds
  have hnorm : Tendsto (fun j => ‖a j / b j - 1‖ ^ 2) atTop (𝓝 1) := by
    simpa only [zero_sub, norm_neg, norm_one, one_pow] using hdiff.norm.pow 2
  apply hnorm.congr' (Eventually.of_forall fun j => ?_)
  change ‖a j / b j - 1‖ ^ 2 = (P j : ℝ) * ‖a j - b j‖ ^ 2
  have hdiff' : a j / b j - 1 = (a j - b j) / b j := by rw [sub_div, div_self (hb0 j)]
  rw [hdiff', norm_div, div_pow, hb]
  field_simp [hpr j] <;> ring

/-- The leading, uncentered Taylor coefficient of the actual normalized prime
feature at every fixed height and every fixed unfolded position. -/
theorem actualPrimeUnfoldedFeature_log_density_tendsto (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (hp : ∀ j, (P j).Prime) (c x : ℝ) :
    Tendsto (fun j => Real.log (P j : ℝ) * ‖actualPrimeUnfoldedFeature (P j) c x‖ ^ 2)
      atTop (𝓝 (‖riemannZeta (criticalPoint c) / criticalPoint c‖ ^ 2 /
        (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant))) := by
  let C := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
  let t (j : ℕ) := c + 2 * Real.pi * x / Real.log (P j : ℝ)
  let s (j : ℕ) := criticalPoint (t j)
  let E := riemannZeta (criticalPoint c) / criticalPoint c
  have hC : 0 < C := by
    have h := (actualPrimeGenerator_scaled_norm_bounds 1 (by decide)).1
    norm_num only [Nat.cast_one, div_one, one_mul] at h
    dsimp only [C]
    linarith only [h, sq_nonneg ‖actualPrimeGenerator 1‖]
  have hlog : Tendsto (fun j => Real.log (P j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  have hshift : Tendsto (fun j => 2 * Real.pi * x / Real.log (P j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have ht : Tendsto t atTop (𝓝 c) := by
    simpa only [t, add_zero] using (tendsto_const_nhds (x := c)).add hshift
  have hc : Continuous criticalPoint := by unfold MellinFrequency.criticalPoint; fun_prop
  have hs : Tendsto s atTop (𝓝 (criticalPoint c)) := (hc.tendsto c).comp ht
  have hz : Tendsto (fun j => riemannZeta (s j)) atTop (𝓝 (riemannZeta (criticalPoint c))) :=
    (differentiableAt_riemannZeta (criticalPoint_ne_one c)).continuousAt.tendsto.comp hs
  have hE : Tendsto (fun j => ‖riemannZeta (s j) / s j‖ ^ 2) atTop (𝓝 (‖E‖ ^ 2)) :=
    (hz.div hs (criticalPoint_ne_zero c)).norm.pow 2
  have hn : Tendsto (fun j => (P j : ℝ) * ‖actualPrimeGenerator (P j)‖ ^ 2) atTop (𝓝 C) :=
    actualPrimeGenerator_scaled_norm_tendsto.comp hP
  have hsym := prime_scaled_mellin_symbol_tendsto P hP (fun j => (hp j).pos) t
  change Tendsto _ _ (𝓝 (‖E‖ ^ 2 / C))
  rw [show ‖E‖ ^ 2 / C = (1 / C) * ‖E‖ ^ 2 by ring]
  apply ((hsym.div hn hC.ne').mul hE).congr' (Eventually.of_forall fun j => ?_)
  change (((P j : ℝ) * ‖1 / (P j : ℂ) - (P j : ℂ) ^ (-s j)‖ ^ 2) /
    ((P j : ℝ) * ‖actualPrimeGenerator (P j)‖ ^ 2)) * ‖riemannZeta (s j) / s j‖ ^ 2 = _
  rw [actualPrimeUnfoldedFeature_norm_sq_eq (hp j) c x]
  change _ = Real.log (P j : ℝ) * ((‖1 / (P j : ℂ) - (P j : ℂ) ^ (-s j)‖ ^ 2 /
    ‖actualPrimeGenerator (P j)‖ ^ 2) * ‖riemannZeta (s j) / s j‖ ^ 2 / Real.log (P j : ℝ))
  have hj : (P j : ℝ) ≠ 0 := by exact_mod_cast (hp j).pos.ne'
  have hL : 0 < Real.log (P j : ℝ) := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  rw [mul_div_mul_left _ _ hj, mul_comm (Real.log (P j : ℝ)), div_mul_cancel₀ _ hL.ne']

/-- The logarithmically scaled actual rank-one legal trace on every fixed set
of finite Lebesgue measure. -/
theorem actualPrimeUnfoldedFeature_log_set_trace_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ)
    (W : Set ℝ) (hfin : volume W ≠ ⊤) :
    Tendsto (fun j => Real.log (P j : ℝ) * ∫ x in W, ‖actualPrimeUnfoldedFeature (P j) c x‖ ^ 2)
      atTop (𝓝 ((volume W).toReal * (‖riemannZeta (criticalPoint c) / criticalPoint c‖ ^ 2 /
        (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)))) := by
  let K := ‖riemannZeta (criticalPoint c) / criticalPoint c‖ ^ 2 /
    (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)
  have h : Tendsto (fun j => ∫ x in W,
      Real.log (P j : ℝ) * ‖actualPrimeUnfoldedFeature (P j) c x‖ ^ 2)
      atTop (𝓝 (∫ _ in W, K)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (784 : ℝ))
    · exact fun j => ((actualPrimeUnfoldedFeature_integrable (hp j) c).integrableOn.const_mul
        (Real.log (P j : ℝ))).aestronglyMeasurable
    · exact integrableOn_const hfin
    · intro j
      apply ae_of_all
      intro x
      have hL : 0 < Real.log (P j : ℝ) := Real.log_pos (by exact_mod_cast (hp j).one_lt)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le (sq_nonneg _)), mul_comm]
      exact (le_div_iff₀ hL).mp (actualPrimeUnfoldedFeature_norm_sq_le (hp j) c x)
    · exact ae_of_all _ fun x => actualPrimeUnfoldedFeature_log_density_tendsto P hP hp c x
  simpa only [integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, K] using h

end RiemannResearch.RH.Pareto
