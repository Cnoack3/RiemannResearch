/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinThetaChen
import RiemannResearch.Analysis.TwinThetaGram
import RiemannResearch.Analysis.TwinRoughArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Quadrature of the centered Chen spectrum

We prove the Fourier energy, variation and sampling estimates needed in
Section 5 of TwinThetaChen.md. The low-denominator arithmetic estimate
and the lower bound of Lewulis remain separate analytic inputs. The
one-sided sign on the sampled band is an open hypothesis.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Real
namespace RiemannResearch.Analysis.TwinThetaFarey
open TwinThetaChen TwinThetaGram

def freq (i : ℕ) : ℝ := ((i + 2 : ℕ) : ℝ) * (2 * π)

def csum (s : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) :=
  ∑ i ∈ s, a i * Real.cos (freq i * u)

def ssum (s : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) :=
  ∑ i ∈ s, a i * Real.sin (freq i * u)

def pairing (s r : Finset ℕ) (a b : ℕ → ℝ) (u : ℝ) :=
  csum s a u * csum r b u + ssum s a u * ssum r b u

theorem expand (s r : Finset ℕ) (a b : ℕ → ℝ) (u : ℝ) :
    pairing s r a b u = ∑ i ∈ s, ∑ j ∈ r,
      (a i * b j) * TwinRoughLiouville.wave i (j + 2) u := by
  unfold pairing csum ssum
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold TwinRoughLiouville.wave freq
  rw [sub_mul, sub_mul, Real.cos_sub]
  ring

theorem energy (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ u in (0 : ℝ)..1, pairing s s a a u) = ∑ i ∈ s, (a i) ^ 2 := by
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (by
    intro i _
    apply Continuous.intervalIntegrable
    unfold TwinRoughLiouville.wave
    fun_prop)]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (by
    intro j _
    apply Continuous.intervalIntegrable
    unfold TwinRoughLiouville.wave
    fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, TwinRoughLiouville.wave_integral]
  simp [mul_ite, hi, eq_comm (a := i), sq]

def scaled (a : ℕ → ℝ) (M : ℝ) (i : ℕ) := a i * freq i / M

theorem dc (s : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) {M : ℝ} (hm : 0 < M) :
    HasDerivAt (csum s a) (-M * ssum s (scaled a M) u) u := by
  unfold csum ssum
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' u).const_mul (freq i)).cos).const_mul (a i)
  convert h using 1 <;> first | rfl | (unfold scaled; field_simp)

theorem ds (s : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) {M : ℝ} (hm : 0 < M) :
    HasDerivAt (ssum s a) (M * csum s (scaled a M) u) u := by
  unfold ssum csum
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' u).const_mul (freq i)).sin).const_mul (a i)
  convert h using 1 <;> first | rfl | (unfold scaled; field_simp)

def slope (s r : Finset ℕ) (a b : ℕ → ℝ) (M u : ℝ) : ℝ :=
  -M * ssum s (scaled a M) u * csum r b u + csum s a u * (-M * ssum r (scaled b M) u) +
  (M * csum s (scaled a M) u * ssum r b u + ssum s a u * (M * csum r (scaled b M) u))

theorem d_pair (s r : Finset ℕ) (a b : ℕ → ℝ) (u : ℝ) {M : ℝ} (hm : 0 < M) :
    HasDerivAt (pairing s r a b) (slope s r a b M u) u :=
  ((dc s a u hm).mul (dc r b u hm)).add ((ds s a u hm).mul (ds r b u hm))

theorem slope_bound (s r : Finset ℕ) (a b : ℕ → ℝ) (u : ℝ) {M : ℝ} (hm : 0 < M) :
    |slope s r a b M u| ≤ M / 2 * (pairing s s a a u + pairing r r b b u +
      pairing s s (scaled a M) (scaled a M) u + pairing r r (scaled b M) (scaled b M) u) := by
  have alg (x y z w A B C D : ℝ) :
      |-M * B * z + x * (-M * D) + (M * A * w + y * (M * C))| ≤
        M / 2 * (x * x + y * y + (z * z + w * w) + (A * A + B * B) + (C * C + D * D)) := by
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg hm.le (sq_nonneg (B - z)), mul_nonneg hm.le (sq_nonneg (x - D)),
        mul_nonneg hm.le (sq_nonneg (A + w)), mul_nonneg hm.le (sq_nonneg (y + C))]
    · linarith only [mul_nonneg hm.le (sq_nonneg (B + z)), mul_nonneg hm.le (sq_nonneg (x + D)),
        mul_nonneg hm.le (sq_nonneg (A - w)), mul_nonneg hm.le (sq_nonneg (y - C))]
  exact alg _ _ _ _ _ _ _ _

theorem energy_scaled (s : Finset ℕ) (a : ℕ → ℝ) {M : ℝ} (hm : 0 < M)
    (hf : ∀ i ∈ s, freq i ≤ M) :
    (∑ i ∈ s, (scaled a M i) ^ 2) ≤ ∑ i ∈ s, a i ^ 2 := by
  apply sum_le_sum
  intro i hi
  have hh := pow_le_pow_left₀ (show 0 ≤ freq i by unfold freq; positivity) (hf i hi) 2
  rw [scaled, div_pow, mul_pow, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem continuous_pair (s r : Finset ℕ) (a b : ℕ → ℝ) :
    Continuous (pairing s r a b) := by
  unfold pairing csum ssum
  fun_prop

theorem continuous_slope (s r : Finset ℕ) (a b : ℕ → ℝ) (M : ℝ) :
    Continuous (slope s r a b M) := by
  unfold slope csum ssum
  fun_prop

theorem variation (s r : Finset ℕ) (a b : ℕ → ℝ) {M : ℝ} (hm : 0 < M)
    (hs : ∀ i ∈ s, freq i ≤ M) (hr : ∀ i ∈ r, freq i ≤ M) :
    (∫ u in (0 : ℝ)..1, |slope s r a b M u|) ≤
      M * ((∑ i ∈ s, a i ^ 2) + ∑ i ∈ r, b i ^ 2) := by
  have hint (q : Finset ℕ) (f : ℕ → ℝ) :=
    (continuous_pair q q f f).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hab := (hint s a).add (hint r b)
  have h1 := hab.add (hint s (scaled a M))
  have h2 := h1.add (hint r (scaled b M))
  refine (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_slope s r a b M).abs.intervalIntegrable 0 1)
    (h2.const_mul (M / 2)) (fun u _ => slope_bound s r a b u hm)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 (hint r (scaled b M)),
    intervalIntegral.integral_add hab (hint s (scaled a M)),
    intervalIntegral.integral_add (hint s a) (hint r b)]
  simp only [energy]
  linarith [mul_le_mul_of_nonneg_left (energy_scaled s a hm hs) hm.le,
    mul_le_mul_of_nonneg_left (energy_scaled r b hm hr) hm.le]

/-- Error on one cell with a tag anywhere between its endpoints. -/
theorem cell_error {f g : ℝ → ℝ} (hc : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |(b - a) * f t - (∫ u in a..b, f u)| ≤
      (b - a) * (∫ u in a..b, |g u|) := by
  have hab := ha.trans hb
  have aux (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      |f y - f x| ≤ (∫ u in a..b, |g u|) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hd z) (hg.intervalIntegrable x y)]
    apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
    exact intervalIntegral.integral_mono_interval hax hxy hyb
      (Eventually.of_forall (fun z => abs_nonneg (g z))) (hg.abs.intervalIntegrable a b)
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc a b) :
      |f t - f u| ≤ (∫ v in a..b, |g v|) := by
    rcases le_total u t with h | h
    · exact aux u t hu.1 h hb
    · rw [abs_sub_comm]
      exact aux t u ha h hu.2
  have hcomp := intervalIntegral.integral_mono_on hab
    ((continuous_const.sub hc).abs.intervalIntegrable (μ := volume) a b)
    (continuous_const.intervalIntegrable a b) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcomp
  have he := (intervalIntegral.abs_integral_le_integral_abs
    (f := fun u => f t - f u) (μ := volume) hab).trans hcomp
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    (hc.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul] at he
  exact he

/-- The order of the cells includes the two halves at the periodic cut.
Only retained cells need the Farey half-width estimate. -/
structure Mesh (N R : ℕ) where
  n : ℕ
  edge : ℕ → ℝ
  tag : ℕ → ℝ
  den : ℕ → ℕ
  first : edge 0 = 0
  last : edge n = 1
  inside : ∀ i < n, edge i ≤ tag i ∧ tag i ≤ edge (i + 1)
  width : ∀ i < n, N < den i → edge (i + 1) - edge i ≤ 2 / ((N : ℝ) * R)

variable {N R : ℕ}

def band (m : Mesh N R) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range m.n, if N < m.den i then
    (m.edge (i + 1) - m.edge i) * f (m.tag i) else 0

def low (m : Mesh N R) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range m.n, if N < m.den i then 0 else
    (∫ u in m.edge i..m.edge (i + 1), f u)

theorem sample (m : Mesh N R) {f g : ℝ → ℝ} (hc : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    |band m f + low m f - (∫ u in (0 : ℝ)..1, f u)| ≤
      2 / ((N : ℝ) * R) * (∫ u in (0 : ℝ)..1, |g u|) := by
  have hp (h : ℝ → ℝ) (hh : Continuous h) :
      (∫ u in (0 : ℝ)..1, h u) =
        ∑ i ∈ range m.n, ∫ u in m.edge i..m.edge (i + 1), h u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ => hh.intervalIntegrable _ _), m.first, m.last]
  unfold band low
  rw [hp f hc, hp (fun u => |g u|) hg.abs, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range.mp hi
  obtain ⟨ha,hb⟩ := m.inside i hi'
  have hg' : 0 ≤ (∫ u in m.edge i..m.edge (i + 1), |g u|) :=
    intervalIntegral.integral_nonneg (ha.trans hb) (fun _ _ => abs_nonneg _)
  by_cases h : N < m.den i
  · simp only [if_pos h, add_zero]
    exact (cell_error hc hg hd ha hb).trans (mul_le_mul_of_nonneg_right (m.width i hi' h) hg')
  · simp only [if_neg h, zero_add, sub_self, abs_zero]
    exact mul_nonneg (by positivity) hg'

variable (d : ℕ) [Fact d.Prime]

def primes (X : ℕ) := (Ioc X (2 * X)).filter Nat.Prime

def weight (b : ℝ) (j : ℕ) := centeredRow d b (j + 2)

theorem factor (X : ℕ) (b : ℝ) :
    TwinThetaChen.spectrum d X b = pairing (primes X) (Ioc X (2 * X)) 1 (weight d b) := by
  funext u
  rw [expand]
  unfold TwinThetaChen.spectrum primes
  refine sum_congr rfl fun i _ => ?_
  symm
  refine sum_bij' (fun j _ => j + 2) (fun k _ => k - 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  · intro j _
    omega
  · intro k hk
    rw [mem_Ioc] at hk
    omega
  · intro j _
    simp [weight]

theorem weight_sq (j : ℕ) (b : ℝ) : weight d b j ^ 2 ≤ 1 + b ^ 2 := by
  classical
  unfold weight centeredRow
  split_ifs with h
  · rcases h.2.2.1 with h | h <;> norm_num [contrast, parity, h] <;> nlinarith [sq_nonneg b]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

def budget (X : ℕ) (b : ℝ) :=
  freq (2 * X) * ((X : ℝ) * (2 + b ^ 2))

theorem farey_error (m : Mesh N R) (X : ℕ) (b : ℝ) :
    |band m (TwinThetaChen.spectrum d X b) + low m (TwinThetaChen.spectrum d X b) -
      (((starts d X).card : ℝ) - (1 + b) * cross (Ioc X (2 * X)) leftRow (rightRow d))| ≤
      2 / ((N : ℝ) * R) * budget X b := by
  rw [← fourier_exact, factor]
  have hm : 0 < freq (2 * X) := by unfold freq; positivity
  have hf (i : ℕ) (hi : i ∈ Ioc X (2 * X)) : freq i ≤ freq (2 * X) := by
    unfold freq
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.add_le_add_right (mem_Ioc.mp hi).2 2
  have hs (i : ℕ) (hi : i ∈ primes X) : freq i ≤ freq (2 * X) :=
    hf i (mem_filter.mp hi).1
  let s := primes X
  let r := Ioc X (2 * X)
  have hq := sample m (continuous_pair s r 1 (weight d b))
    (continuous_slope s r 1 (weight d b) (freq (2 * X)))
    (fun u => d_pair s r 1 (weight d b) u hm)
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (variation s r 1 (weight d b) hm hs hf).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
  have hc : (s.card : ℝ) ≤ X := by
    have h : s.card ≤ X := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast h
  have hw := sum_le_sum (s := r) (fun j _ => weight_sq d j b)
  have hr : r.card = X := by unfold r; rw [Nat.card_Ioc]; omega
  simp only [sum_const, nsmul_eq_mul, hr] at hw
  simp only [Pi.one_apply, one_pow, sum_const, nsmul_eq_mul, mul_one]
  linarith

#print axioms farey_error

/-- The contribution of a possible one-sided error is retained.
The hypotheses allow the positive reference mass to oscillate. -/
theorem ratio_criterion {D A r : ℕ → ℝ} {c l u : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hu : 0 < u) (ha : ∀ᶠ n in atTop, l ≤ A n ∧ A n ≤ u)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ 1)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |D n - A n * (1 - c * r n)| ≤ ε) :
    liminf D atTop ≤ 0 ↔ 1 / c ≤ limsup r atTop := by
  have hb : ∀ᶠ n in atTop, -u * c - 1 ≤ D n ∧ D n ≤ u + 1 := by
    filter_upwards [ha, hr, he 1 one_pos] with n h k e
    obtain ⟨e₁,e₂⟩ := abs_le.mp e
    have hp := hl.le.trans h.1
    have hp' := mul_nonneg hc.le k.1
    have ht := mul_le_mul h.2 (mul_le_of_le_one_right hc.le k.2) hp' hu.le
    constructor <;> linarith [mul_nonneg hp hp']
  have hD₁ := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)
  have hD₂ : IsBoundedUnder (· ≥ ·) atTop D := ⟨-u * c - 1, hb.mono fun _ h => h.1⟩
  have hr₁ := isBoundedUnder_of_eventually_le (hr.mono fun _ h => h.2)
  have hr₂ : IsBoundedUnder (· ≥ ·) atTop r := ⟨0, hr.mono fun _ h => h.1⟩
  constructor
  · intro h
    by_contra! ht
    obtain ⟨z,hz,hz'⟩ := exists_between ht
    have hp : 0 < 1 - c * z := sub_pos.mpr (by
      rw [mul_comm]
      exact (lt_div_iff₀ hc).mp hz')
    let ε := l * (1 - c * z) / 2
    have hε : 0 < ε := by unfold ε; positivity
    have hf := frequently_lt_of_liminf_lt hD₁.isCoboundedUnder_ge (h.trans_lt hε)
    apply hz.not_ge
    refine le_limsup_of_frequently_le ?_ hr₁
    apply (hf.and_eventually (ha.and (he ε hε))).mono
    rintro n ⟨hn,han,hen⟩
    by_contra! hlt
    have hmn := mul_le_mul han.1 (sub_le_sub_left (mul_le_mul_of_nonneg_left hlt.le hc.le) 1)
      hp.le (hl.le.trans han.1)
    have hed := (abs_le.mp hen).1
    unfold ε at hn hed
    linarith
  · intro h
    by_contra! ht
    let ε := liminf D atTop / 3
    have hε : 0 < ε := by unfold ε; positivity
    let z := (1 - ε / u) / c
    have hz : z < limsup r atTop := by
      apply lt_of_lt_of_le _ h
      exact div_lt_div_of_pos_right (sub_lt_self _ (div_pos hε hu)) hc
    have hf := frequently_lt_of_lt_limsup hr₂.isCoboundedUnder_le hz
    have hs : liminf D atTop ≤ ε + ε := by
      refine liminf_le_of_frequently_le ?_ hD₂
      apply (hf.and_eventually (ha.and (he ε hε))).mono
      rintro n ⟨hn,han,hen⟩
      have h1 : 1 - c * r n ≤ ε / u := by
        have hh := (div_lt_iff₀ hc).mp hn
        linarith
      have hmn := mul_le_mul_of_nonneg_left h1 (hl.le.trans han.1)
      have hem := mul_le_mul_of_nonneg_right han.2 (div_pos hε hu).le
      rw [mul_div_cancel₀ _ hu.ne'] at hem
      linarith [(abs_le.mp hen).2]
    unfold ε at hs
    linarith

#print axioms ratio_criterion

def cut (X : ℕ) : ℕ := ⌊Real.sqrt X⌋₊
def order (X : ℕ) : ℕ := ⌊Real.sqrt X * Real.log X ^ 60⌋₊
def normalizer (X : ℕ) : ℝ := Real.log X ^ 2 / X

theorem floor_product {X : ℕ} (hx : 4 ≤ (X : ℝ)) (hl : 1 ≤ Real.log X) :
    (X : ℝ) * Real.log X ^ 60 ≤ 4 * ((cut X : ℝ) * order X) := by
  have hsq : 2 ≤ Real.sqrt X := by
    have hn := Real.sqrt_nonneg (X : ℝ)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]
  have hh (y : ℝ) (hy : 2 ≤ y) : y ≤ 2 * (⌊y⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one y]
  have ht : 2 ≤ Real.sqrt X * Real.log X ^ 60 :=
    le_trans hsq (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hp := mul_le_mul (hh _ hsq) (hh _ ht) (by linarith) (by positivity)
  rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)] at hp
  unfold cut order
  linarith

theorem sampling_small (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, normalizer X *
      (2 / ((cut X : ℝ) * order X) * budget X b) ≤ ε := by
  have hlim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ), hlim.eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop (64 * π * (2 + b ^ 2) / ε))] with X hX hl he
  have hx : 4 ≤ (X : ℝ) := by exact_mod_cast hX
  have hxp : (0 : ℝ) < X := by linarith
  have hll : 0 < Real.log X := by linarith
  have hprod := floor_product hx hl
  have hden : 0 < (cut X : ℝ) * order X := by
    linarith [show 0 < (X : ℝ) * Real.log X ^ 60 by positivity]
  have ht : 64 * π * (2 + b ^ 2) ≤ ε * Real.log X ^ 58 := by
    have hp : Real.log X ≤ Real.log X ^ 58 := by
      simpa using (pow_le_pow_right₀ hl (by decide : 1 ≤ (58 : ℕ)))
    linarith [(div_le_iff₀ hε).mp he, mul_le_mul_of_nonneg_left hp hε.le]
  have hf : freq (2 * X) ≤ (4 * (X : ℝ)) * (2 * π) := by
    unfold freq
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  have h1 := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 2 * Real.log X ^ 2 * (2 + b ^ 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (X : ℝ) * Real.log X ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hprod hε.le
  unfold normalizer budget
  rw [show Real.log X ^ 2 / (X : ℝ) * (2 / ((cut X : ℝ) * order X) *
      (freq (2 * X) * ((X : ℝ) * (2 + b ^ 2)))) =
      (2 * Real.log X ^ 2 * (2 + b ^ 2) * freq (2 * X)) / ((cut X : ℝ) * order X)
        by field_simp, div_le_iff₀ hden]
  linarith only [h1, h2, h3]

#print axioms sampling_small

abbrev Schedule := (X : ℕ) → Mesh (cut X) (order X)

def reference (X : ℕ) := normalizer X * ((starts d X).card : ℝ)

def fraction (X : ℕ) : ℝ :=
  cross (Ioc X (2 * X)) leftRow (rightRow d) / (starts d X).card

def sampled (m : Schedule) (X : ℕ) : ℝ :=
  normalizer X * band (m X) (TwinThetaChen.spectrum d X (Real.log 7))

/-- The remaining analytic estimate for the low cell integrals. -/
def LowEstimate (m : Schedule) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |normalizer X * low (m X) (TwinThetaChen.spectrum d X (Real.log 7))| ≤ ε

theorem fraction_bounds (X : ℕ) : 0 ≤ fraction d X ∧ fraction d X ≤ 1 := by
  classical
  unfold fraction
  rw [mixed_count]
  have hs : (Ioc X (2 * X)).filter (hit d) ⊆ starts d X := by
    intro p hp
    obtain ⟨h, hp₁, hp₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h, hp₁⟩,
      ((prime_layer d (p + 2) (by omega)).mpr hp₂).1⟩
  have hb : (((Ioc X (2 * X)).filter (hit d)).card : ℝ) ≤ (starts d X).card :=
    by exact_mod_cast card_le_card hs
  exact ⟨by positivity, div_le_one_of_le₀ hb (by positivity)⟩

theorem normalized_error (m : Schedule) (hlo : LowEstimate d m) {l : ℝ} (hl : 0 < l)
    (ha : ∀ᶠ X in atTop, l ≤ reference d X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, |sampled d m X -
      reference d X * (1 - (1 + Real.log 7) * fraction d X)| ≤ ε := by
  filter_upwards [ha, hlo (ε / 2) (by positivity),
    sampling_small (Real.log 7) (ε := ε / 2) (by positivity)] with X hx h1 h2
  have hn : 0 ≤ normalizer X := by unfold normalizer; positivity
  have hne : ((starts d X).card : ℝ) ≠ 0 := by
    intro h
    unfold reference at hx
    rw [h, mul_zero] at hx
    exact hl.not_ge hx
  have he := mul_le_mul_of_nonneg_left (farey_error d (m X) X (Real.log 7)) hn
  have h3 := he.trans h2
  rw [← abs_of_nonneg hn, ← abs_mul] at h3
  replace h3 := abs_le.mp h3
  have h4 := abs_le.mp h1
  have hh : reference d X * (1 - (1 + Real.log 7) * fraction d X) =
      normalizer X * (((starts d X).card : ℝ) -
        (1 + Real.log 7) * cross (Ioc X (2 * X)) leftRow (rightRow d)) := by
    unfold reference fraction
    field_simp
  rw [hh]
  unfold sampled
  rw [abs_le]
  constructor <;> linarith

theorem sign_iff (m : Schedule) (hlo : LowEstimate d m) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (ha : ∀ᶠ X in atTop, l ≤ reference d X ∧ reference d X ≤ u) :
    liminf (sampled d m) atTop ≤ 0 ↔ 1 / (1 + Real.log 7) ≤ limsup (fraction d) atTop := by
  have hc : 0 < 1 + Real.log 7 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7)]
  exact ratio_criterion hc hl hu ha (Eventually.of_forall (fraction_bounds d))
    (normalized_error d m hlo hl (ha.mono fun _ h => h.1))

theorem twins_of_liminf (m : Schedule) (hlo : LowEstimate d m) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (ha : ∀ᶠ X in atTop, l ≤ reference d X ∧ reference d X ≤ u)
    (h : liminf (sampled d m) atTop ≤ 0) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  classical
  have hf := (sign_iff d m hlo hl hu ha).mp h
  have hc : 0 < 1 + Real.log 7 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7)]
  have hb : IsBoundedUnder (· ≥ ·) atTop (fraction d) :=
    ⟨0, show ∀ᶠ X : ℕ in atTop, 0 ≤ fraction d X from
      Eventually.of_forall fun X => (fraction_bounds d X).1⟩
  have hpos := frequently_lt_of_lt_limsup hb.isCoboundedUnder_le
    (lt_of_lt_of_le (one_div_pos.mpr hc) hf)
  apply twins_of_gap d
  intro N
  obtain ⟨X,hX,hfX⟩ := frequently_atTop.mp hpos N
  refine ⟨X,hX,?_⟩
  rw [strict_iff, ← filter_nonempty_iff, ← card_pos]
  by_contra! hn
  unfold fraction at hfX
  rw [mixed_count, Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_div] at hfX
  exact lt_irrefl _ hfX

#print axioms sign_iff
#print axioms twins_of_liminf

def twinMass (X : ℕ) : ℝ :=
  normalizer X * cross (Ioc X (2 * X)) leftRow (rightRow d)

theorem density_of_liminf (m : Schedule) (hlo : LowEstimate d m) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (ha : ∀ᶠ X in atTop, l ≤ reference d X ∧ reference d X ≤ u)
    (h : liminf (sampled d m) atTop ≤ 0) :
    l / (1 + Real.log 7) ≤ limsup (twinMass d) atTop := by
  have hf := (sign_iff d m hlo hl hu ha).mp h
  have hb : IsBoundedUnder (· ≥ ·) atTop (fraction d) :=
    ⟨0, show ∀ᶠ X : ℕ in atTop, 0 ≤ fraction d X from
      Eventually.of_forall fun X => (fraction_bounds d X).1⟩
  have hw : ∀ᶠ X in atTop, twinMass d X = reference d X * fraction d X := by
    filter_upwards [ha] with X hx
    have hn : ((starts d X).card : ℝ) ≠ 0 := by
      have hp := hl.trans_le hx.1
      intro hz
      simp [reference, hz] at hp
    unfold twinMass reference fraction
    field_simp
  have ht : ∀ᶠ X in atTop, twinMass d X ≤ u := by
    filter_upwards [hw, ha] with X he hx
    rw [he]
    exact (mul_le_of_le_one_right (hl.le.trans hx.1) (fraction_bounds d X).2).trans hx.2
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := exists_between hn
  have he : z / l < limsup (fraction d) atTop := by
    refine lt_of_lt_of_le ((div_lt_iff₀ hl).mpr ?_) hf
    rw [one_div, inv_mul_eq_div]
    exact hz'
  have hp := frequently_lt_of_lt_limsup hb.isCoboundedUnder_le he
  apply hz.not_ge
  refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of_eventually_le ht)
  apply (hp.and_eventually (hw.and ha)).mono
  rintro X ⟨hX,hE,hA⟩
  rw [hE]
  exact ((div_lt_iff₀ hl).mp hX).le.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hA.1 (fraction_bounds d X).1)

#print axioms density_of_liminf

/-- A Farey tag a/q and its two adjacent fractions b/r, c/s.
The determinant and denominator tests suffice for the width condition. -/
theorem mediant_width {a b c q r s N R : ℝ} (hn : 0 < N) (hr : 0 < R)
    (hq : N < q) (hl : R < q + r) (hu : R < q + s)
    (hd : a * r - b * q = 1) (he : c * q - a * s = 1) :
    (a + b) / (q + r) ≤ a / q ∧ a / q ≤ (a + c) / (q + s) ∧
    (a + c) / (q + s) - (a + b) / (q + r) ≤ 2 / (N * R) := by
  have hq' := hn.trans hq
  have hl' := hr.trans hl
  have hu' := hr.trans hu
  have h₁ : a / q - (a + b) / (q + r) = 1 / (q * (q + r)) := by
    field_simp
    linarith
  have h₂ : (a + c) / (q + s) - a / q = 1 / (q * (q + s)) := by
    field_simp
    linarith
  have h₃ := one_div_le_one_div_of_le (mul_pos hn hr)
    (mul_le_mul hq.le hl.le hr.le hq'.le)
  have h₄ := one_div_le_one_div_of_le (mul_pos hn hr)
    (mul_le_mul hq.le hu.le hr.le hq'.le)
  refine ⟨sub_nonneg.mp (h₁.symm ▸ (one_div_pos.mpr (mul_pos hq' hl')).le),
    sub_nonneg.mp (h₂.symm ▸ (one_div_pos.mpr (mul_pos hq' hu')).le), ?_⟩
  rw [show (2 : ℝ) / (N * R) = 1 / (N * R) + 1 / (N * R) by ring]
  linarith

/-- A positive deficit from the eventual lower bound suffices.
No sign assumption on the samples is required for this inequality. -/
theorem density_from_deficit (m : Schedule) (hlo : LowEstimate d m) {l u : ℝ}
    (hl : 0 < l) (ha : ∀ᶠ X in atTop, l ≤ reference d X ∧ reference d X ≤ u) :
    (l - liminf (sampled d m) atTop) / (1 + Real.log 7) ≤ limsup (twinMass d) atTop := by
  have hc : 0 < 1 + Real.log 7 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7)]
  have hw : ∀ᶠ X in atTop, 0 ≤ twinMass d X ∧ twinMass d X ≤ u ∧
      twinMass d X = reference d X * fraction d X := by
    filter_upwards [ha] with X hx
    have hn : ((starts d X).card : ℝ) ≠ 0 := by
      have hp := hl.trans_le hx.1
      intro hz
      simp [reference, hz] at hp
    have he : twinMass d X = reference d X * fraction d X := by
      unfold twinMass reference fraction
      field_simp
    rw [he]
    exact ⟨mul_nonneg (hl.le.trans hx.1) (fraction_bounds d X).1,
      (mul_le_of_le_one_right (hl.le.trans hx.1) (fraction_bounds d X).2).trans hx.2, rfl⟩
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X in atTop,
      l - ε ≤ sampled d m X + (1 + Real.log 7) * twinMass d X ∧
      sampled d m X ≤ u + ε := by
    filter_upwards [ha,hw,normalized_error d m hlo hl (ha.mono fun _ h => h.1) ε hε]
      with X hx ht he
    obtain ⟨h1,h2⟩ := abs_le.mp he
    have h3 := mul_nonneg hc.le ht.1
    rw [ht.2.2] at h3 ⊢
    constructor <;> linarith [hx.1,hx.2]
  have hd := isBoundedUnder_of_eventually_le ((he 1 one_pos).mono fun _ h => h.2)
  have ht := isBoundedUnder_of_eventually_le (hw.mono fun _ h => h.2.1)
  apply (div_le_iff₀ hc).mpr
  by_contra! hn
  let ε := (l - liminf (sampled d m) atTop - limsup (twinMass d) atTop * (1 + Real.log 7)) / 3
  have hp : 0 < ε := by unfold ε; linarith
  have hf := frequently_lt_of_liminf_lt hd.isCoboundedUnder_ge
    (lt_add_of_pos_right (liminf (sampled d m) atTop) hp)
  have hb := eventually_lt_of_limsup_lt
    (lt_add_of_pos_right (limsup (twinMass d) atTop) (div_pos hp hc)) ht
  obtain ⟨X,hX,hX',hX''⟩ := (hf.and_eventually (hb.and (he ε hp))).exists
  have hz := mul_lt_mul_of_pos_right hX' hc
  rw [add_mul, div_mul_cancel₀ _ hc.ne'] at hz
  have hz' := hX''.1
  unfold ε at hz hz' hX hp
  linarith

theorem twins_of_deficit (m : Schedule) (hlo : LowEstimate d m) {l u : ℝ}
    (hl : 0 < l) (ha : ∀ᶠ X in atTop, l ≤ reference d X ∧ reference d X ≤ u)
    (h : liminf (sampled d m) atTop < l) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  classical
  have hc : 0 < 1 + Real.log 7 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7)]
  have hm : 0 < limsup (twinMass d) atTop :=
    (div_pos (sub_pos.mpr h) hc).trans_le (density_from_deficit d m hlo hl ha)
  have hb : IsBoundedUnder (· ≥ ·) atTop (twinMass d) := by
    refine ⟨0, show ∀ᶠ X : ℕ in atTop, 0 ≤ twinMass d X from ?_⟩
    refine Eventually.of_forall fun X => ?_
    unfold twinMass normalizer
    rw [mixed_count]
    positivity
  have hf := frequently_lt_of_lt_limsup hb.isCoboundedUnder_le hm
  apply twins_of_gap d
  intro N
  obtain ⟨X,hX,hfX⟩ := frequently_atTop.mp hf N
  refine ⟨X,hX,?_⟩
  rw [strict_iff, ← filter_nonempty_iff, ← card_pos]
  by_contra! hn
  unfold twinMass at hfX
  rw [mixed_count, Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at hfX
  exact lt_irrefl _ hfX

#print axioms mediant_width
#print axioms density_from_deficit
#print axioms twins_of_deficit

end RiemannResearch.Analysis.TwinThetaFarey
