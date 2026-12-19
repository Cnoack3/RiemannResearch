import RiemannResearch.RH.ParetoFiniteSimplicity
import RiemannResearch.RH.ParetoFiniteMellinHalfPlane
import Mathlib.Tactic

/-! # Low height passing from the exact modulo six identity

Source: the user's passing question. A signed residual has two nonzero
classes in each period. Translation by two and four separates their
supports and controls its absolute Mellin integral on the critical line.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloSix

open ModuloSimplicity
open MellinFrequency (criticalPoint criticalPoint_ne_one)
open RiemannResearch.RH.ParetoAtomMellinSignature
open RiemannResearch.RH.ParetoFiniteMellinHalfPlane
open RiemannResearch.RH.ParetoResidualBoundaryEnergy

def atoms := normalizedResidueHilbert 2 (by decide) +
  (normalizedResidueHilbert 3 (by decide) + normalizedResidueHilbert 6 (by decide))

def residual := hilbertOne - atoms

theorem pattern (n : ℕ) (hn : 0 < n) :
    hilbertSequence residual n =
      if n % 6 = 0 then 1 else if n % 6 = 5 then -1 else 0 := by
  change hilbertSequenceLinear (hilbertOne - atoms) n = _
  rw [map_sub]
  change hilbertSequence hilbertOne n - hilbertSequence atoms n = _
  simp only [hilbertOne_sequence, zeroAnchor, hn.ne', if_false, atoms,
    hilbertSequence_add, Pi.add_apply, normalizedResidueHilbert_sequence,
    ArithmeticCumulative.residueFraction]
  rw [show n % 2 = n % 6 % 2 by omega, show n % 3 = n % 6 % 3 by omega]
  have h := Nat.mod_lt n (by decide : 0 < 6)
  interval_cases h6 : n % 6 <;> norm_num

theorem residual_bound (n : ℕ) : |hilbertSequence residual n| ≤ 1 := by
  by_cases h : n = 0
  · simp [h]
  rw [pattern n (by omega)]
  split_ifs <;> norm_num

def mass (x : ℝ) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun y => |hilbertSequence residual ⌊y⌋₊| * y ^ (-1 / 2 - 1 : ℝ)) x

theorem mass_identity (t : ℝ) :
    mass = (Ioi (1:ℝ)).indicator (fun x : ℝ =>
      ‖(hilbertSequence residual ⌊x⌋₊ : ℂ) * (x:ℂ) ^ (-criticalPoint t - 1)‖) := by
  funext x
  by_cases h : x ∈ Ioi (1:ℝ)
  · rw [mass, indicator_of_mem h, indicator_of_mem h, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one h),
      Complex.sub_re, Complex.neg_re, MellinFrequency.criticalPoint_re, Complex.one_re, neg_div]
  · rw [mass, indicator_of_notMem h, indicator_of_notMem h]

theorem mass_integrable : Integrable mass := by
  rw [mass_identity 0]
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  exact (paretoMellin_step_integrable_of_bounded residual residual_bound
    (criticalPoint 0) (by simp)).norm

theorem mass_eq {x : ℝ} (hx : 1 < x) :
    mass x = if ⌊x⌋₊ % 6 = 0 ∨ ⌊x⌋₊ % 6 = 5 then x ^ (-1 / 2 - 1 : ℝ) else 0 := by
  rw [mass, indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx),
    pattern _ (Nat.floor_pos.mpr hx.le)]
  split_ifs <;> norm_num <;> tauto

def envelope (x : ℝ) :=
  (Ioc (1:ℝ) 5).indicator (fun _ => (9 / 100 : ℝ)) x +
  (Ioi (5:ℝ)).indicator (fun y => y ^ (-1 / 2 - 1 : ℝ)) x

private theorem sqrt_five : 20 / 9 ≤ Real.sqrt 5 := by
  exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem five_bound : (5:ℝ) ^ (-1 / 2 - 1 : ℝ) ≤ 9 / 100 := by
  rw [neg_div, Real.rpow_sub_one (by norm_num : (5:ℝ) ≠ 0),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5), ← Real.sqrt_eq_rpow, ← one_div]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5),
    div_le_iff₀ (by positivity : 0 < Real.sqrt 5)]
  linarith [sqrt_five]

private theorem envelope_bound :
    Integrable envelope ∧ (∫ x, envelope x) ≤ 63 / 50 := by
  have h₁ : IntegrableOn (fun _ => (9 / 100 : ℝ)) (Ioc (1:ℝ) 5) :=
    integrableOn_const (by simp)
  have h₂ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-1 / 2 - 1 : ℝ) < -1)
    (by norm_num : (0:ℝ) < 5)
  have h := (integrable_indicator_iff measurableSet_Ioc).mpr h₁
  have k := (integrable_indicator_iff measurableSet_Ioi).mpr h₂
  refine ⟨h.add k, ?_⟩
  unfold envelope
  rw [integral_add h k, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi, setIntegral_const,
    integral_Ioi_rpow_of_lt (by norm_num : (-1 / 2 - 1 : ℝ) < -1) (by norm_num),
    show (-1 / 2 - 1 + 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5),
    ← Real.sqrt_eq_rpow]
  have hi : (Real.sqrt 5)⁻¹ ≤ 9 / 20 := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < Real.sqrt 5)]
    linarith [sqrt_five]
  norm_num [Measure.real, Real.volume_Ioc, smul_eq_mul]
  linarith

private theorem mass_small {x : ℝ} (hx : x < 5) : mass x = 0 := by
  by_cases h : 1 < x
  · rw [mass_eq h, if_neg]
    have h₀ := Nat.floor_pos.mpr h.le
    have h₁ : ⌊x⌋₊ < 5 := (Nat.floor_lt (by linarith : 0 ≤ x)).mpr (by norm_num; linarith)
    omega
  · exact indicator_of_notMem (show x ∉ Ioi (1:ℝ) from h) _

theorem translated (x : ℝ) (hne : x ≠ 1) : mass x + mass (x + 2) + mass (x + 4) ≤ envelope x := by
  by_cases hx : 1 < x
  · have hle (y : ℝ) (hy : x ≤ y) (h5 : 5 ≤ y) :
        y ^ (-1 / 2 - 1 : ℝ) ≤ envelope x := by
      unfold envelope
      by_cases h : x ≤ 5
      · rw [indicator_of_mem (show x ∈ Ioc (1:ℝ) 5 from ⟨hx,h⟩),
          indicator_of_notMem (show x ∉ Ioi (5:ℝ) from not_lt.mpr h), add_zero]
        exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 5) h5
          (by norm_num)).trans five_bound
      · rw [indicator_of_notMem (show x ∉ Ioc (1:ℝ) 5 from fun hh => h hh.2),
          indicator_of_mem (show x ∈ Ioi (5:ℝ) from lt_of_not_ge h), zero_add]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num)
    have hx0 : 0 ≤ x := by linarith
    have hn := Nat.floor_pos.mpr hx.le
    have low : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have h2 : ⌊x + 2⌋₊ = ⌊x⌋₊ + 2 := by
      simpa using Nat.floor_add_natCast hx0 2
    have h4 : ⌊x + 4⌋₊ = ⌊x⌋₊ + 4 := by
      simpa using Nat.floor_add_natCast hx0 4
    rw [mass_eq hx, mass_eq (by linarith : 1 < x + 2),
      mass_eq (by linarith : 1 < x + 4), h2, h4]
    have hl (n : ℕ) (hn' : 0 < n) (hp : n % 6 = 0 ∨ n % 6 = 5) : (5:ℝ) ≤ n := by
      exact_mod_cast (show 5 ≤ n by omega)
    by_cases a : ⌊x⌋₊ % 6 = 0 ∨ ⌊x⌋₊ % 6 = 5
    · rw [if_pos a, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
      exact hle x le_rfl ((hl _ hn a).trans low)
    rw [if_neg a, zero_add]
    by_cases b : (⌊x⌋₊ + 2) % 6 = 0 ∨ (⌊x⌋₊ + 2) % 6 = 5
    · rw [if_pos b, if_neg (by omega), add_zero]
      have hi := hl (⌊x⌋₊ + 2) (by omega) b
      push_cast at hi
      exact hle _ (by linarith) (by linarith)
    rw [if_neg b, zero_add, if_pos (by omega)]
    exact hle _ (by linarith) (by linarith)
  · rw [mass_small (by linarith : x < 5), mass_small (by linarith : x + 2 < 5)]
    have h : x < 1 := lt_of_le_of_ne (le_of_not_gt hx) hne
    rw [mass_small (by linarith : x + 4 < 5)]
    simp [envelope, hx, show ¬ (5:ℝ) < x by linarith]

theorem mass_bound : (∫ x, mass x) ≤ 21 / 50 := by
  have h2 := mass_integrable.comp_add_right 2
  have h4 := mass_integrable.comp_add_right 4
  have hh : (∫ x, mass x + mass (x + 2) + mass (x + 4)) ≤ ∫ x, envelope x := by
    apply integral_mono_ae ((mass_integrable.add h2).add h4) envelope_bound.1
    have hne : ∀ᵐ x : ℝ, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    exact translated x hx
  have hadd : Integrable (fun x => mass x + mass (x + 2)) := mass_integrable.add h2
  rw [integral_add hadd h4, integral_add mass_integrable h2,
    integral_add_right_eq_self mass 2, integral_add_right_eq_self mass 4] at hh
  linarith [envelope_bound.2]

private theorem tiny_symbol (d : ℕ) (hd : 0 < d) (t : ℝ) :
    ‖1 / (d:ℂ) - (d:ℂ) ^ (-criticalPoint t)‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hd,
    Complex.neg_re, MellinFrequency.criticalPoint_re]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h := Real.rpow_le_one_of_one_le_of_nonpos hd' (by norm_num : -(1 / 2:ℝ) ≤ 0)
  linarith [(div_le_one (by positivity : 0 < (d:ℝ))).mpr hd']

theorem two_lower (t : ℝ) : 1 / 6 ≤ ‖twoSymbol t‖ := by
  have hw : ‖(2 : ℂ) ^ (-criticalPoint t)‖ ^ 2 = 1 / 2 := by
    rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ (by norm_num)]
    have h : ‖((↑(2 : ℕ) : ℂ) ^ (-criticalPoint t + -criticalPoint t))‖ =
        (↑(2 : ℕ) : ℝ) ^ (-criticalPoint t + -criticalPoint t).re :=
      Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2) _
    norm_num [MellinFrequency.criticalPoint_re, Real.rpow_neg_one, one_div] at h
    exact h
  have he := norm_sub_norm_le ((2:ℂ) ^ (-criticalPoint t)) (1 / 2)
  rw [norm_sub_rev, norm_div, norm_one] at he
  norm_num at he
  unfold twoSymbol
  nlinarith [norm_nonneg ((2:ℂ) ^ (-criticalPoint t))]

theorem residual_transfer (t : ℝ) : ‖1 / criticalPoint t‖ ≤ 21 / 50 + 36 * amp t := by
  have hs : 0 < (criticalPoint t).re := by simp
  have h1 := criticalPoint_ne_one t
  have hd (d : ℕ) (h : 0 < d) (k : ℕ) :
      |hilbertSequence (normalizedResidueHilbert d h) k| ≤ 1 := by
    rw [normalizedResidueHilbert_sequence, ArithmeticCumulative.residueFraction,
      abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity : 0 < (d:ℝ))).mpr
      (by exact_mod_cast (Nat.mod_lt k h).le)
  have hadd {f g : ThresholdHilbert} {C D : ℝ}
      (hf : ∀ k, |hilbertSequence f k| ≤ C) (hg : ∀ k, |hilbertSequence g k| ≤ D) (k : ℕ) :
      |hilbertSequence (f + g) k| ≤ C + D := by
    rw [hilbertSequence_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hf k) (hg k))
  have h2 := hd 2 (by decide)
  have h3 := hd 3 (by decide)
  have h6 := hd 6 (by decide)
  have hx : 1 / criticalPoint t =
      paretoMellin residual (criticalPoint t) + paretoMellin atoms (criticalPoint t) := by
    rw [residual, atoms, paretoMellin_sub_of_bounded _ _ hilbertOne_sequence_bound
      (hadd h2 (hadd h3 h6)) _ hs, paretoMellin_one_of_pos _ hs, sub_add_cancel]
  rw [hx]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [paretoMellin_eq_step_integral]
    apply (norm_integral_le_integral_norm _).trans
    have h := mass_bound
    rw [mass_identity t, integral_indicator measurableSet_Ioi] at h
    exact h
  · rw [atoms, paretoMellin_add_of_bounded _ _ h2 (hadd h3 h6) _ hs,
      paretoMellin_add_of_bounded _ _ h3 h6 _ hs, amp_eq]
    have step_bound (d : ℕ) (h : 0 < d) :
        ‖paretoMellin (normalizedResidueHilbert d h) (criticalPoint t)‖ ≤
        ‖actualMellinZetaQuotient (criticalPoint t)‖ * 2 := by
      rw [paretoMellin_normalizedResidue_zeta _ _ _ hs h1, norm_mul]
      exact mul_le_mul_of_nonneg_left (tiny_symbol _ h t) (norm_nonneg _)
    apply (norm_add_le _ _).trans
    apply (add_le_add (step_bound 2 (by decide)) ((norm_add_le _ _).trans
      (add_le_add (step_bound 3 (by decide)) (step_bound 6 (by decide))))).trans
    linarith only [mul_le_mul_of_nonneg_right (two_lower t)
      (norm_nonneg (actualMellinZetaQuotient (criticalPoint t)))]

theorem amplitude {t : ℝ} (ht : |t| ≤ 23 / 10) : 1 / 12000 < amp t := by
  have hh : ‖criticalPoint t‖ ^ 2 = (1 / 2:ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [criticalPoint, sq]
  have hq := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at hq
  have hs : ‖criticalPoint t‖ ≤ 59 / 25 := by nlinarith
  have h := residual_transfer t
  rw [norm_div, norm_one] at h
  have hu := one_div_le_one_div_of_le
    (norm_pos_iff.mpr (MellinFrequency.criticalPoint_ne_zero t)) hs
  linarith

/-- No estimates of zero ordinates, RH or simplicity are required. -/
theorem explicit_pass {n : ℕ} (hn : 32 ≤ n) : Pass (23 / 10) n := by
  intro k hk
  have h0 : 0 < n := by omega
  have hs : step n ≤ 1 / 32 := by
    rw [step, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h3 := pow_le_pow_left₀ (step_pos h0).le hs 3
  have h4 := pow_le_pow_left₀ (step_pos h0).le hs 4
  have he := (abs_le.mp (approx_error h0 (grid n k))).2
  have ha : 0 ≤ approx n (grid n k + step n ^ 2) := norm_nonneg _
  linarith [amplitude hk]

end RiemannResearch.RH.Pareto.ModuloSix
