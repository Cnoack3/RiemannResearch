import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Gaussian prime readings and horizontal displacement

The zero-side test below is unconditional. The transfer to a finite list
of prime inequalities requires the uniform comparison in the accompanying
heat-kernel note. That contour calculation is a paper input. The eventual
one-sided prime inequality is an open arithmetic problem.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate DiskPowerDetection MontgomeryFormFactor

/-- The heat scale is n/k² = m k² at the center n = m k⁴. -/
def primeReading (k m : ℕ) : ℝ :=
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  let P := ∑ p ∈ (Finset.Icc 2 ⌊Real.exp (2*n)⌋₊).filter Nat.Prime,
    Real.log p * Real.exp (-((Real.log p - n)^2) / a)
  (Real.exp (n + a / 4) - P / Real.sqrt (Real.pi * a)) / Real.exp (n / 2 + a / 16)

def heatAtom (k : ℕ) (ρ : ℂ) : ℂ :=
  Complex.exp ((k:ℂ)^4 * (ρ - 1 / 2) + (k:ℂ)^2 / 4 * (ρ^2 - 1 / 4))

def trace (k m : ℕ) : ℝ :=
  ∑ c : Copies (2*(k:ℝ)), (heatAtom k c.1.1 ^ m).re

/-- The exact signed remainder includes the prime squares and the upper
zero tail. No assertion about it is built into the trace. -/
def residual (k m : ℕ) : ℝ := primeReading k m - 2 * trace k m

def UniformComparison : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → |residual k m| ≤ 3 / 4

theorem heatAtom_norm (k : ℕ) (ρ : ℂ) :
    ‖heatAtom k ρ‖ = Real.exp ((k:ℝ)^4 * (ρ.re - 1 / 2) +
      (k:ℝ)^2 / 4 * (ρ.re^2 - ρ.im^2 - 1 / 4)) := by
  rw [heatAtom, Complex.norm_exp]
  congr 1
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    sq, mul_zero, zero_mul]
  ring

theorem short_count :
    ∀ᶠ k : ℕ in atTop, 8 * Ncount 0 (2*(k:ℝ)) ≤ k^2 := by
  obtain ⟨C,_,hbound⟩ := exists_count_le_height_log
  have hT : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.comp hT)).const_mul (32*C)
  simp only [Function.comp_def, mul_zero, pow_one] at hlim
  filter_upwards [hT.eventually_ge_atTop 9, hlim.eventually_lt_const zero_lt_one] with k hk he
  have hpos : 0 < 2*(k:ℝ) := by linarith
  rw [Real.exp_neg, Real.exp_log hpos, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hpos] at he
  have hn : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by
    linarith only [hbound _ hk, mul_lt_mul_of_pos_right he hpos]
  exact_mod_cast hn

theorem trace_small_of_RH (h : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → |trace k m| ≤ 1 / 8 := by
  have hline :=
    (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mpr h
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)^2 / 4) atTop atTop from
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0:ℝ) < 4))).const_mul 4
  simp only [Function.comp_def, mul_zero, pow_one] at hs
  filter_upwards [short_count, hs.eventually_lt_const zero_lt_one] with k hn hk
  intro m hm
  let b := Real.exp (-((k:ℝ)^2 / 4))
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ha (c : Copies (2*(k:ℝ))) : |(heatAtom k c.1.1 ^ m).re| ≤ b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    have hz := c.1.2
    have hi := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
    have hu : ‖heatAtom k c.1.1‖ ≤ b := by
      rw [heatAtom_norm, hline _ _ hz]
      unfold b
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ c.1.1.im^2 by nlinarith)
        (sq_nonneg (k:ℝ))]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hu.trans hb))).trans hu
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
  have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  unfold b
  linarith only [mul_le_mul_of_nonneg_right hnr (Real.exp_pos (-((k:ℝ)^2 / 4))).le, hk]

/-- A boundary point of the heat cloud forces a large real trace in a
finite list, regardless of the signs of all the other phases. -/
theorem large_real_power {ι : Type*} [Fintype ι] (z : ι → ℂ) (i : ι) (hi : 8 < ‖z i‖) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 8 * Fintype.card ι ∧ 2 < ∑ j, (z j ^ m).re := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    (show (Finset.univ : Finset ι).Nonempty from ⟨i,Finset.mem_univ _⟩)
  let R := ‖z a‖
  have hg : 8 < R := hi.trans_le (ha i (Finset.mem_univ i))
  have hp : 0 < R := by linarith
  let w := fun j => z j / (R : ℂ)
  have hw (j : ι) : ‖w j‖ ≤ 1 := by
    rw [show w j = z j / (R:ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp]
    exact (div_le_one hp).mpr (ha j (Finset.mem_univ j))
  have he : ‖w a‖ = 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact div_self hp.ne'
  obtain ⟨m,hm,hL,hb⟩ := one_sided_peak w hw a he
  have hr : 8 < R^m := hg.trans_le (le_self_pow₀ (by linarith : 1 ≤ R) hm.ne')
  have hs : (∑ j, (z j ^ m).re) = R^m * ∑ j, (w j ^ m).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hid : z j = (R:ℂ) * w j := by
      dsimp only [w]
      field_simp [show (R:ℂ) ≠ 0 by exact_mod_cast hp.ne']
    conv_lhs => rw [hid, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨m,hm,hL,?_⟩
  rw [hs]
  linarith only [hr, mul_lt_mul_of_pos_left hb (pow_pos hp m)]

theorem trace_large_of_right_zero {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) (hρ : 1 / 2 < ρ.re) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧ 2 < trace k m := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [short_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 8, hh.eventually_ge_atTop 1] with k hn hk hk' hu
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  have hl : 8 < ‖heatAtom k ρ‖ := by
    rw [heatAtom_norm]
    dsimp only [c] at hu
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  obtain ⟨m,hp,hL,hb⟩ := large_real_power (fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1) a hl
  rw [card_copies] at hL
  exact ⟨m,hp,hL.trans hn,hb⟩

theorem cofinal_upper_iff_RH {P : ℕ → ℕ → ℝ}
    (hs : ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → |P k m - 2 * trace k m| ≤ 3 / 4) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → P k m ≤ 1) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro T z hz
    have hb (w : ℂ) (hw : w ∈ cutoff T) : w.re ≤ 1 / 2 := by
      by_contra! hd
      obtain ⟨k,hk,he,m,hm,hM,hl⟩ := (h.and_eventually
        (hs.and (trace_large_of_right_zero hw hd))).exists
      linarith only [hl,hk m hm hM,(abs_le.mp (he m hm hM)).1]
    have hr := hb _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hr
    linarith only [hr,hb z hz]
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [hs,trace_small_of_RH h] with k h1 h2 m hm hM
    linarith only [(abs_le.mp (h1 m hm hM)).2,(abs_le.mp (h2 m hm)).2]

theorem cofinal_heat_trace_iff_RH :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → 2 * trace k m ≤ 1) ↔
      RiemannHypothesis := by
  apply cofinal_upper_iff_RH (P := fun k m => 2 * trace k m)
  exact Filter.Eventually.of_forall (fun _ _ _ _ => by norm_num)

/-- Conditional on the explicit Gaussian comparison. -/
theorem cofinal_prime_reading_iff_RH (h : UniformComparison) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → primeReading k m ≤ 1) ↔
      RiemannHypothesis :=
  cofinal_upper_iff_RH h

#print axioms cofinal_heat_trace_iff_RH
#print axioms cofinal_prime_reading_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
