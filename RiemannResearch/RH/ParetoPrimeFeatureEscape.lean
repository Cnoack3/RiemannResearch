/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth

/-! # Local mass of the normalized prime-period Mellin feature

The exact residue Mellin identity and the contribution of coordinates below the
period give an explicit bound on the whole critical line. The unfolded feature
has unit total mass and vanishing mass on every set of finite Lebesgue measure,
uniformly in its center. Source: user-provided finite-head and Mellin argument.
-/
noncomputable section

namespace RiemannResearch.RH.Pareto
open RiemannResearch.RH.ArithmeticCumulative

/-- The physical coordinates below the period give an explicit part of the full norm. -/
theorem actualPrimeGenerator_head_le_norm_sq {p : ℕ} (hp : 1 < p) :
    (∑ n ∈ Finset.Ico 1 p, (n : ℝ) / ((n : ℝ) + 1) / (p : ℝ)^2) ≤
      ‖actualPrimeGenerator p‖ ^ 2 := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsum := hilbertSequence_square_summable (actualPrimeGenerator p)
  rw [actualPrimeGenerator_sequence] at hsum
  rw [actualPrimeGenerator_norm_sq]
  calc
    _ = ∑ n ∈ Finset.Ico 1 p, positiveWeight n * residueFraction p n ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn1, hnp⟩ := Finset.mem_Ico.mp hn
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simp only [positiveWeight, residueFraction, Nat.mod_eq_of_lt hnp]
      field_simp [hnR.ne', hpR.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
    _ ≤ _ := hsum.sum_le_tsum _ (fun n _ => mul_nonneg (positiveWeight_nonneg n) (sq_nonneg _))

/-- The positive coordinates strictly below a period of length at least two
give a norm lower bound uniform in the period. -/
theorem actualPrimeGenerator_norm_sq_lower {p : ℕ} (hp : 1 < p) :
    1 / (4 * (p : ℝ)) ≤ ‖actualPrimeGenerator p‖ ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
  have hpR : 0 < (p : ℝ) := by linarith
  calc
    _ = ((p : ℝ) / 2) * ((1/2 : ℝ) / (p : ℝ)^2) := by
      field_simp [hpR.ne']
      ring
    _ ≤ ((p - 1 : ℕ) : ℝ) * ((1/2 : ℝ) / (p : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Nat.cast_sub hp.le, Nat.cast_one]
      linarith
    _ = ∑ n ∈ Finset.Ico 1 p, (1/2 : ℝ) / (p : ℝ)^2 := by
      simp [Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Ico 1 p, (n : ℝ) / ((n : ℝ) + 1) / (p : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (by linarith)) (sq_nonneg _)
    _ ≤ _ := actualPrimeGenerator_head_le_norm_sq hp

end RiemannResearch.RH.Pareto

namespace RiemannResearch.RH.Pareto
open Filter MeasureTheory Set
open scoped Topology
open MellinFrequency (criticalPoint criticalPoint_re criticalPoint_ne_zero criticalPoint_ne_one)

private theorem primeCrit_symbol_norm_sq_le {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖1 / (p : ℂ) - (p : ℂ) ^ (-criticalPoint t)‖ ^ 2 ≤ 4 / (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  let w := (p : ℂ) ^ (-criticalPoint t)
  have hw : ‖w‖ ^ 2 = 1 / (p : ℝ) := by
    dsimp only [w]
    rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ hpC,
      Complex.norm_natCast_cpow_of_pos hp.pos]
    rw [Complex.add_re, Complex.neg_re, criticalPoint_re]
    norm_num [Real.rpow_neg_one, one_div]
  have hle := norm_sub_le (1 / (p : ℂ)) w
  rw [norm_div, norm_one, Complex.norm_natCast] at hle
  have h1 : 1 / (p : ℝ) ≤ 1 := (div_le_one hpR).2 hp1
  have hpos : 0 ≤ 1 / (p : ℝ) := by positivity
  have hab : (1 / (p : ℝ)) ^ 2 ≤ 1 / (p : ℝ) := by
    nlinarith only [mul_nonneg hpos (sub_nonneg.mpr h1)]
  change ‖1 / (p : ℂ) - w‖ ^ 2 ≤ _
  calc
    _ ≤ (1 / (p : ℝ) + ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ 2 * ((1 / (p : ℝ))^2 + ‖w‖^2) := by
      nlinarith only [sq_nonneg (1 / (p : ℝ) - ‖w‖)]
    _ ≤ 2 * (1 / (p : ℝ) + 1 / (p : ℝ)) := by
      rw [hw]
      exact mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) (by norm_num)
    _ = _ := by ring

/-- The exact unfolded density retains the conductor symbol and the physical norm. -/
theorem actualPrimeUnfoldedFeature_norm_sq_eq {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    let s := criticalPoint (c + 2 * Real.pi * x / Real.log (p : ℝ))
    ‖actualPrimeUnfoldedFeature p c x‖ ^ 2 =
      (‖1 / (p : ℂ) - (p : ℂ) ^ (-s)‖ ^ 2 / ‖actualPrimeGenerator p‖ ^ 2) *
        ‖riemannZeta s / s‖ ^ 2 / Real.log (p : ℝ) := by
  let t := c + 2 * Real.pi * x / Real.log (p : ℝ)
  let s := criticalPoint t
  let z := 1 / (p : ℂ) - (p : ℂ) ^ (-s)
  let a := ‖actualPrimeGenerator p‖
  let l := Real.log (p : ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hs : s ≠ 0 := criticalPoint_ne_zero t
  have hM : paretoMellin (actualPrimeGenerator p) s = z * (riemannZeta s / s) := by
    apply mul_left_cancel₀ hs
    rw [actualPrimeGenerator_mellin_zeta p hp.pos s (by simp [s]) (criticalPoint_ne_one t)]
    dsimp only [z]
    field_simp [hs]
  change ‖(Real.sqrt l⁻¹ : ℂ) * paretoMellin (actualPrimeUnit p) s‖ ^ 2 =
    (‖z‖^2 / a^2) * ‖riemannZeta s / s‖ ^ 2 / l
  rw [actualPrimeUnit, paretoMellin_smul, hM, norm_mul, norm_smul, norm_mul,
    mul_pow, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (inv_nonneg.mpr hl.le), Real.norm_eq_abs, sq_abs]
  change l⁻¹ * ((a⁻¹) ^ 2 * (‖z‖ ^ 2 * ‖riemannZeta s / s‖ ^ 2)) = _
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- The feature estimate keeps the exact critical-line zeta envelope. -/
theorem actualPrimeUnfoldedFeature_norm_sq_le_mellin {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    let s := criticalPoint (c + 2 * Real.pi * x / Real.log (p : ℝ))
    ‖actualPrimeUnfoldedFeature p c x‖ ^ 2 ≤
      16 * ‖riemannZeta s / s‖ ^ 2 / Real.log (p : ℝ) := by
  let t := c + 2 * Real.pi * x / Real.log (p : ℝ)
  let s := criticalPoint t
  let z := 1 / (p : ℂ) - (p : ℂ) ^ (-s)
  let a := ‖actualPrimeGenerator p‖
  let l := Real.log (p : ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  have ha : 0 < a := norm_pos_iff.mpr (actualPrimeGenerator_ne_zero hp)
  have hz : ‖z‖ ^ 2 ≤ 4 / (p : ℝ) := primeCrit_symbol_norm_sq_le hp t
  have hz' : ‖z‖ ^ 2 ≤ 16 * a ^ 2 := calc
    _ ≤ 4 / (p : ℝ) := hz
    _ = 16 * (1 / (4 * (p : ℝ))) := by
      field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.pos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (actualPrimeGenerator_norm_sq_lower hp.one_lt) (by norm_num)
  have hquot : ‖z‖ ^ 2 / a ^ 2 ≤ 16 := (div_le_iff₀ (sq_pos_of_pos ha)).2 hz'
  rw [actualPrimeUnfoldedFeature_norm_sq_eq hp c x]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hquot (sq_nonneg _)) hl.le

/-- An elementary summation-by-parts bound controls the zeta envelope on the
entire critical line. No zero hypothesis enters. -/
theorem criticalPoint_norm_zeta_div_le_seven (t : ℝ) :
    ‖riemannZeta (criticalPoint t) / criticalPoint t‖ ≤ 7 := by
  let s := criticalPoint t
  have hr : s.re = 1 / 2 := criticalPoint_re t
  have hn : 1 / 2 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hr, abs_of_nonneg (by norm_num)] at h
    exact h
  have hd : 1 / 2 ≤ ‖1 - s‖ := by
    have h := Complex.abs_re_le_norm (1 - s)
    rw [Complex.sub_re, Complex.one_re, hr] at h
    norm_num at h
    exact h
  have hh := Zeta23.RvM.norm_riemannZeta_le_of_re_pos
    (show 0 < s.re by rw [hr]; norm_num) (criticalPoint_ne_one t)
  rw [hr] at hh
  have hi : 1 / ‖1-s‖ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  change ‖riemannZeta s / s‖ ≤ 7
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖s‖)]
  linarith only [hi, hh, hn]

/-- Uniform in the unfolding center and the position. -/
theorem actualPrimeUnfoldedFeature_norm_sq_le {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    ‖actualPrimeUnfoldedFeature p c x‖ ^ 2 ≤ 784 / Real.log (p : ℝ) := by
  let t := c + 2 * Real.pi * x / Real.log (p : ℝ)
  have h := criticalPoint_norm_zeta_div_le_seven t
  have hsq := mul_self_le_mul_self (norm_nonneg _) h
  apply (actualPrimeUnfoldedFeature_norm_sq_le_mellin hp c x).trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  change 16 * ‖riemannZeta (criticalPoint t) / criticalPoint t‖ ^ 2 ≤ 784
  nlinarith only [hsq]

/-- Any bounded window has legal mass at most its length times the uniform
density bound. The center is arbitrary. -/
theorem actualPrimeUnfoldedFeature_window_mass_le {p : ℕ} (hp : p.Prime)
    (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ‖actualPrimeUnfoldedFeature p c x‖ ^ 2) ≤
      (b-a) * 784 / Real.log (p : ℝ) := by
  calc
    _ ≤ ∫ _ in a..b, (784 / Real.log (p : ℝ)) :=
      intervalIntegral.integral_mono_on hab
        (actualPrimeUnfoldedFeature_integrable hp c).intervalIntegrable
        (continuous_const.intervalIntegrable _ _)
        (fun x _ => actualPrimeUnfoldedFeature_norm_sq_le hp c x)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Local mass escapes on every fixed bounded interval, even for arbitrary
moving centers, along every divergent prime-period schedule. -/
theorem actualPrimeUnfoldedFeature_window_mass_tendsto_zero (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℕ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun j => ∫ x in a..b, ‖actualPrimeUnfoldedFeature (P j) (c j) x‖ ^ 2)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun j => Real.log (P j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  exact squeeze_zero
    (fun _ => intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _))
    (fun j => actualPrimeUnfoldedFeature_window_mass_le (hp j) (c j) hab)
    (tendsto_const_nhds.div_atTop hlog)
end RiemannResearch.RH.Pareto

namespace RiemannResearch.RH.Pareto
open Filter MeasureTheory Set
open scoped Topology

/-- The legal mass bound extends to disconnected windows and to every
measurable set of finite Lebesgue measure. -/
theorem actualPrimeUnfoldedFeature_set_mass_le {p : ℕ} (hp : p.Prime)
    (c : ℝ) (W : Set ℝ) (hW : MeasurableSet W) (hfin : volume W ≠ ⊤) :
    (∫ x in W, ‖actualPrimeUnfoldedFeature p c x‖ ^ 2) ≤
      (volume W).toReal * 784 / Real.log (p : ℝ) := by
  calc
    _ ≤ ∫ _ in W, (784 / Real.log (p : ℝ)) :=
      setIntegral_mono_on (actualPrimeUnfoldedFeature_integrable hp c).integrableOn
        (integrableOn_const (hs := hfin)) hW
        (fun x _ => actualPrimeUnfoldedFeature_norm_sq_le hp c x)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, measureReal_def]; ring

theorem actualPrimeUnfoldedFeature_set_mass_tendsto_zero (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℕ → ℝ)
    (W : Set ℝ) (hW : MeasurableSet W) (hfin : volume W ≠ ⊤) :
    Tendsto (fun j => ∫ x in W, ‖actualPrimeUnfoldedFeature (P j) (c j) x‖ ^ 2)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun j => Real.log (P j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun j => actualPrimeUnfoldedFeature_set_mass_le (hp j) (c j) W hW hfin)
    (tendsto_const_nhds.div_atTop hlog)

end RiemannResearch.RH.Pareto
