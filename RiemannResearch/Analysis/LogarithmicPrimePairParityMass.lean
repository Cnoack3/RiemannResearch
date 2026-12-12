import RiemannResearch.Analysis.LogarithmicPrimePairParity
import RiemannResearch.Analysis.LogarithmicPrimePairIntervalMass
import RiemannResearch.Analysis.PeriodicCenteringSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preservation of fixed unfolded interval masses under parity centering

Source: the user's alternating-geometric-sum and diagonal-energy argument,
following commit e3be3d734679a4c1a89fc2c47457144adbe200e4.
The comparison is unconditional. Existence of the limiting prime-pair
interval mass remains an arithmetic hypothesis, in either centering.
-/

noncomputable section
open Finset Filter MeasureTheory Set AddCircle
open scoped Topology BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.LogarithmicPrimePairs
open FractionalFejer

/-- The same unfolded observable with an arbitrary arithmetic baseline. -/
def spectralIntervalMassWith (A B X r : ℝ) (g : ℕ → ℝ) : ℝ :=
  (∫ x in -(r / Real.log X)..r / Real.log X,
    ‖polynomial (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - g n)
      (x : Circle₁)‖^2) / X

def paritySpectralIntervalMass (A B X r : ℝ) : ℝ :=
  spectralIntervalMassWith A B X r parityCentering

theorem parity_alternating (n : ℕ) :
    (1 - parityCentering n : ℝ) = (-1 : ℝ)^n := by
  induction n with
  | zero => norm_num [parityCentering]
  | succ n ih =>
      rw [pow_succ, ← ih]
      unfold parityCentering
      split_ifs <;> first | omega | ring

/-- The change from constant to parity centering is exactly an alternating sum. -/
theorem parity_correction_polynomial (a b : ℕ) (t : Circle₁) :
    polynomial (Finset.Ioc a b) (fun n => 1 - parityCentering n) t =
      ∑ n ∈ Finset.Ioc a b, (-(fourier 1 t))^n := by
  unfold polynomial
  apply Finset.sum_congr rfl
  intro n _
  change ((1 - parityCentering n : ℝ) : ℂ) * fourier (n : ℤ) t = _
  rw [parity_alternating, Complex.ofReal_pow, fourier_nat_pow, ← mul_pow]
  simp

/-- The correction is bounded by two throughout the central quarter-period. -/
theorem parity_correction_bound (a b : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    ‖polynomial (Finset.Ioc a b) (fun n => 1 - parityCentering n) (x : Circle₁)‖ ≤ 2 := by
  let z := fourier 1 (x : Circle₁)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hc : 0 ≤ Real.cos (2 * Real.pi * x) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [(abs_le.mp hx).1, Real.pi_pos,
        mul_le_mul_of_nonneg_left (abs_le.mp hx).1 Real.pi_pos.le]
    · nlinarith [Real.pi_pos,
        mul_le_mul_of_nonneg_left (abs_le.mp hx).2 Real.pi_pos.le]
  have hre : (1 : ℝ) ≤ (1 + z).re := by
    change (1 : ℝ) ≤ (1 + fourier 1 (x : Circle₁)).re
    rw [Complex.add_re, Complex.one_re, fourier_coe_re]
    norm_num only [Int.cast_one, mul_one]
    linarith
  have hden : (1 : ℝ) ≤ ‖1 + z‖ := hre.trans (Complex.re_le_norm _)
  rw [parity_correction_polynomial]
  change ‖∑ n ∈ Finset.Ioc a b, (-z)^n‖ ≤ 2
  simpa only [div_one] using
    alternating_geometric_bound a b z hz (by norm_num : (0 : ℝ) < 1) hden

/-- Finite comparison with the old observable, including the exact diagonal cost. -/
theorem spectralIntervalMass_change_bound {A B X r K ε : ℝ} (g : ℕ → ℝ)
    (hX : 1 < X) (hr : 0 ≤ r) (hr' : r / Real.log X ≤ 1 / 2)
    (hε : 0 < ε) (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (-(r / Real.log X)) (r / Real.log X),
      ‖polynomial (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => 1 - g n)
        (x : Circle₁)‖ ≤ K) :
    |spectralIntervalMassWith A B X r g - spectralIntervalMass A B X r| ≤
      (ε * (∑ n ∈ Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊, (Λ n - 1)^2) +
        (1 + 1 / ε) * (2 * (r / Real.log X)) * K^2) / X := by
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  have h := interval_power_change_bound
    (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - 1) (fun n => 1 - g n)
    (div_nonneg hr hl.le) hr' hε hK hg
  have he : (fun n => (Λ n - 1) + (1 - g n)) = (fun n => Λ n - g n) := by
    funext n
    ring
  rw [he] at h
  unfold spectralIntervalMassWith spectralIntervalMass centeredSpectrum
  rw [← sub_div, abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right h hx.le

/-- Any uniformly bounded Fourier correction preserves the fixed local mass.
The baseline may depend on X; its actual correction must satisfy the bound. -/
theorem bounded_centering_mass_difference_tendsto {A B r K : ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (g : ℝ → ℕ → ℝ)
    (hg : ∀ᶠ X : ℝ in atTop, ∀ x ∈ Icc (-(r / Real.log X)) (r / Real.log X),
      ‖polynomial (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => 1 - g X n)
        (x : Circle₁)‖ ≤ K) :
    Tendsto (fun X : ℝ => spectralIntervalMassWith A B X r (g X) -
      spectralIntervalMass A B X r) atTop (𝓝 0) := by
  have hdiag := (annular_centered_diagonal_limit hA hAB).div_atTop Real.tendsto_log_atTop
  have hlog : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1 : ℝ) 1 (by norm_num)
  have hone : Tendsto (fun X : ℝ => 1 / (X * Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have hlim := hdiag.add ((hone.add hlog).const_mul (2 * r * K^2))
  simp only [zero_add, mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hg, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * r)] with X hg hX hL
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  have h := spectralIntervalMass_change_bound (g X) hX hr
    ((div_le_iff₀ hl).mpr (by linarith))
    (by positivity : 0 < 1 / Real.log X^2) hK hg
  rw [Real.norm_eq_abs]
  convert h using 1 <;> field_simp [hx.ne', hl.ne'] <;> ring

/-- Parity recentering changes every fixed unfolded interval mass by o(1). -/
theorem parity_intervalMass_difference_tendsto {A B r : ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : 0 ≤ r) :
    Tendsto (fun X : ℝ => paritySpectralIntervalMass A B X r -
      spectralIntervalMass A B X r) atTop (𝓝 0) := by
  apply bounded_centering_mass_difference_tendsto hA hAB hr (by norm_num : (0 : ℝ) ≤ 2)
    (fun _ => parityCentering)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * r)] with X hX hL
  intro x hx
  apply parity_correction_bound
  apply (abs_le.mpr hx).trans
  exact (div_le_iff₀ (Real.log_pos hX)).mpr (by linarith)

/-- All finite fixed-radius limits are equivalent under the two centerings. -/
theorem parity_intervalMass_limit_iff {A B r y : ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : 0 ≤ r) :
    Tendsto (fun X => paritySpectralIntervalMass A B X r) atTop (𝓝 y) ↔
      Tendsto (fun X => spectralIntervalMass A B X r) atTop (𝓝 y) := by
  have hd := parity_intervalMass_difference_tendsto hA hAB hr
  constructor
  · intro h
    have ht := h.sub hd
    rw [sub_zero] at ht
    convert ht using 1
    ext X
    ring
  · intro h
    have ht := hd.add h
    simpa only [sub_add_cancel, zero_add] using ht

def RationalParitySpectralIntervalMass (A B : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun X => paritySpectralIntervalMass A B X q)
    atTop (𝓝 (2 * (B - A) * (q : ℝ)))

/-- The repository's arithmetic fixed-rational criterion is unchanged. -/
theorem rationalParitySpectralIntervalMass_iff {A B : ℝ}
    (hA : 0 < A) (hAB : A < B) :
    RationalParitySpectralIntervalMass A B ↔ RationalSpectralIntervalMass A B := by
  constructor <;> intro h q hq
  · exact (parity_intervalMass_limit_iff hA hAB (by exact_mod_cast hq.le)).mp (h q hq)
  · exact (parity_intervalMass_limit_iff hA hAB (by exact_mod_cast hq.le)).mpr (h q hq)

/-- The improved centering feeds the existing sharp prime-pair transfer.
The interval-mass hypothesis itself remains open. -/
theorem sharpPairAverage_of_parity_intervalMass {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (h : RationalParitySpectralIntervalMass A B) (hd : 0 < d) :
    Tendsto (sharpPairAverage A B d) atTop (𝓝 ((B - A) * d)) :=
  sharpPairAverage_of_intervalMass hA hAB ((rationalParitySpectralIntervalMass_iff hA hAB).mp h) hd

end RiemannResearch.Analysis.LogarithmicPrimePairs
