/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa
import RiemannResearch.Analysis.ClassicalPrimeDiskMargin

/-!
# Joint use of ordinate and logarithmic strip bounds for ordinary prime coefficients

The squared distance uses both coordinates of each nontrivial zero. Applying
the classical zero-free strip at the zero's own height leaves an elementary
optimization of x + D / log x with x the squared ordinate. An exact identity
keeps the two nonnegative remainders. The resulting second-order bound applies
at every derivative order for the finite ordinary-prime cutoff 9^k.

The input is the project's `ClassicalPrimeDiskMargin.margin_strip`. For explicit
regions of this classical form, see Mossinghoff, Trudgian and Yang,
[*Explicit zero-free regions*](https://doi.org/10.1007/s40993-023-00498-y).
-/

noncomputable section
open Zeta23 Metric Filter
open scoped NNReal ENNReal Topology
namespace RiemannResearch.Analysis.LogarithmicPrimeRadius

open ClassicalPrimeDiskMargin PrimeDiskSquareSaving
open IntegerPrimeDisks IntegerPrimeMomentCriterion NineFinitePrimeLogarithmicMargin
open ActualZeroReciprocalConstant ActualZeroHorizontalEnergy

/-- The two tangent lines in the variable log x have opposite slopes. -/
def gain (D L : ℝ) : ℝ := 2 * D / L + (D / L ^ 2) * (1 - Real.log (D / L ^ 2))

/-- The difference from the lower bound is an entropy remainder and a square. -/
theorem gain_identity {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (hx : 1 < x) :
    x + D / Real.log x = gain D L +
      (D / L ^ 2) * (x / (D / L ^ 2) - 1 - Real.log (x / (D / L ^ 2))) +
      D * (Real.log x - L) ^ 2 / (Real.log x * L ^ 2) := by
  have ha : 0 < D / L ^ 2 := div_pos hD (sq_pos_of_pos hL)
  have hxp : 0 < x := by linarith
  have hu := Real.log_pos hx
  rw [Real.log_div hxp.ne' ha.ne']
  unfold gain
  field_simp [hL.ne', hD.ne', hu.ne']
  ring

theorem gain_le {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (hx : 1 < x) :
    gain D L ≤ x + D / Real.log x := by
  rw [gain_identity hD hL hx]
  have ha : 0 < D / L ^ 2 := div_pos hD (sq_pos_of_pos hL)
  have hy : 0 < x / (D / L ^ 2) := div_pos (by linarith) ha
  have hlog := Real.log_le_sub_one_of_pos hy
  have h₁ := mul_nonneg ha.le (sub_nonneg.mpr hlog)
  have h₂ := div_nonneg (mul_nonneg hD.le (sq_nonneg (Real.log x - L)))
    (mul_nonneg (Real.log_pos hx).le (sq_nonneg L))
  linarith only [h₁, h₂]

/-- At L = log D the explicit lower bound contains a positive log-log correction
once log D is at least one. -/
theorem gain_log {D : ℝ} (hD : 1 < D) :
    gain D (Real.log D) = D / Real.log D +
      (D / (Real.log D) ^ 2) * (1 + 2 * Real.log (Real.log D)) := by
  have hp : 0 < D := by linarith
  have hL := Real.log_pos hD
  unfold gain
  rw [Real.log_div hp.ne' (pow_ne_zero 2 hL.ne'), Real.log_pow]
  push_cast
  field_simp [hL.ne']
  ring

/-- Squared-distance bound for a genuine zeta zero, using the ordinate itself
to evaluate the classical zero-free region. -/
theorem squareDistance_gain {s L : ℝ} (hs : 1 < s) (hL : 0 < L)
    {z : ℂ} (hz : IsNontrivialZero z) :
    (s - 1) ^ 2 + gain (4 * marginConstant * (s - 1)) L ≤ squareDistance s z := by
  have hgt : 20 < z.im ^ 2 := twenty_lt_ordinate_sq (⟨z, hz⟩ : ActualZero)
  have ht : 2 ≤ |z.im| := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) h.le 2
    rw [sq_abs] at hsq
    nlinarith only [hgt, hsq]
  have hp : 0 < Real.log |z.im| := Real.log_pos (by linarith only [ht])
  have hstrip := margin_strip ht hz le_rfl
  have hlin := mul_le_mul_of_nonneg_left
    (show marginConstant / Real.log |z.im| ≤ 1 - z.re by linarith only [hstrip])
    (show 0 ≤ 2 * (s - 1) by linarith only [hs])
  have hl : Real.log (z.im ^ 2) = 2 * Real.log |z.im| := by
    rw [← sq_abs z.im, Real.log_pow]
    norm_num
  have hdiv : (4 * marginConstant * (s - 1)) / Real.log (z.im ^ 2) =
      2 * (s - 1) * (marginConstant / Real.log |z.im|) := by
    rw [hl]
    field_simp [hp.ne']
    ring
  have hD : 0 < 4 * marginConstant * (s - 1) :=
    mul_pos (mul_pos (by norm_num) margin_pos) (sub_pos.mpr hs)
  have h := gain_le (L := L) (x := z.im ^ 2) hD hL (by linarith only [hgt])
  rw [hdiv] at h
  unfold squareDistance
  nlinarith only [h, hlin, sq_nonneg (1 - z.re)]

/-- Every interior rational radius satisfying the explicit squared bound controls
the signed finite ordinary-prime coefficient uniformly over all orders. -/
theorem ordinary_prime_bounds (n : ℕ) (r : ℝ≥0) (hr : (r : ℝ) ≤ radius n)
    {L : ℝ} (hL : 0 < L)
    (hsq : (r : ℝ) ^ 2 ≤ (center n - 1) ^ 2 + gain (4 * marginConstant * (center n - 1)) L)
    (q : ℚ) (hq : 0 < (q : ℝ)) (hqr : (q : ℝ) < (r : ℝ)) :
    ∃ B : ℕ, ∀ k : ℕ, |PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| *
      (q : ℝ) ^ k ≤ (B : ℝ) := by
  have hc : 1 < center n := by
    unfold center
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hrc : (r : ℝ) ≤ center n := by
    unfold radius at hr
    linarith only [hr]
  have hfree : ∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (r : ℝ) := by
    intro z hz hb
    have h := hsq.trans (squareDistance_gain hc hL hz)
    rw [squareDistance_eq_dist] at h
    exact (not_lt_of_ge ((sq_le_sq₀ r.2 dist_nonneg).mp h)) (mem_ball.mp hb)
  have hg : FactorialPrimeMoments.rootGrowth (center n : ℂ) ≤ (r : ℝ≥0∞)⁻¹ := by
    rw [FactorialPrimeMoments.rootGrowth_eq, ENNReal.inv_le_inv]
    exact (disk_zero_free_iff_prime_radius n r hrc).mp hfree
  have hcfs := (prime_log_bounds_iff_actual n r hr).2 hg q hq hqr
  simpa only [PurePrimeFactorialHeads.pureCoefficient_eq_prime_logs] using hcfs

/-- The explicit radial improvement has leading correction
4 E log(log s) / (log s)^2 beyond the former width 2 E / log s. -/
def width (s : ℝ) : ℝ :=
  2 * marginConstant * (1 + (2 * Real.log (Real.log s) - Real.log (4 * marginConstant)) /
    Real.log s) / Real.log s

private theorem width_certificate {s : ℝ} (hs : 1 + 16 * marginConstant ≤ s)
    (hL : 16 * marginConstant < Real.log s)
    (hm : 0 < 2 * Real.log (Real.log s) - Real.log (4 * marginConstant))
    (hm' : 2 * Real.log (Real.log s) - Real.log (4 * marginConstant) ≤ 3 * Real.log s) :
    2 * marginConstant / Real.log s < width s ∧ width s < 1 / 2 ∧
    (s - 1 + width s) ^ 2 ≤
      (s - 1) ^ 2 + gain (4 * marginConstant * (s - 1)) (Real.log s) ∧
      width s ≤ 8 * marginConstant / Real.log s := by
  let E := marginConstant
  let L := Real.log s
  let m := 2 * Real.log L - Real.log (4 * E)
  let D := 4 * E * (s - 1)
  let B := 2 * E * (1 + m / L)
  have hp : 0 < E := margin_pos
  have hs₁ : 1 < s := by linarith only [hs, margin_pos]
  have hsp : 0 < s := by linarith only [hs₁]
  have hl : 0 < L := Real.log_pos hs₁
  have hd : 0 < D := mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hs₁)
  have hw : width s = B / L := rfl
  have hmpos : 0 < m / L := div_pos hm hl
  have hmle : m / L ≤ 3 := (div_le_iff₀ hl).2 hm'
  have hB : 2 * E < B := by
    dsimp [B]
    nlinarith only [mul_pos hp hmpos]
  have hB' : B ≤ 8 * E := by
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left hmle hp.le]
  have hB0 : 0 ≤ B := by linarith only [hp, hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact (div_lt_div_iff_of_pos_right hl).2 hB
  · rw [hw]
    apply (div_lt_iff₀ hl).2
    change 16 * E < L at hL
    linarith only [hB', hL]
  · have hsquare : B ^ 2 ≤ D := by
      have hb := pow_le_pow_left₀ hB0 hB' 2
      have h := mul_le_mul_of_nonneg_left (show 16 * E ≤ s - 1 by linarith only [hs]) hp.le
      dsimp [D]
      nlinarith only [hb, h]
    have hlog : Real.log (D / L ^ 2) ≤ L + Real.log (4 * E) - 2 * Real.log L := by
      have hprod : 0 < 4 * E := mul_pos (by norm_num) hp
      have hD' : D ≤ 4 * E * s :=
        mul_le_mul_of_nonneg_left (by linarith : s - 1 ≤ s) hprod.le
      have h := Real.log_le_log hd hD'
      rw [Real.log_mul hprod.ne' hsp.ne'] at h
      rw [Real.log_div hd.ne' (pow_ne_zero 2 hl.ne'), Real.log_pow]
      change Real.log D - (2 : ℝ) * Real.log L ≤ L + Real.log (4 * E) - 2 * Real.log L
      linarith only [h]
    have hg : D * L + D * (1 + m) ≤ gain D L * L ^ 2 := by
      have hid : gain D L * L ^ 2 = 2 * D * L + D * (1 - Real.log (D / L ^ 2)) := by
        unfold gain
        field_simp [hl.ne']
      rw [hid]
      have he : Real.log (D / L ^ 2) ≤ L - m := by
        dsimp [m]
        linarith only [hlog]
      nlinarith only [mul_le_mul_of_nonneg_left he hd.le]
    have hsum : 2 * (s - 1) * B * L = D * L + D * m := by
      dsimp only [B, D]
      field_simp [hl.ne']
      ring
    have hid : ((s - 1 + B / L) ^ 2 - (s - 1) ^ 2) * L ^ 2 =
        2 * (s - 1) * B * L + B ^ 2 := by
      field_simp [hl.ne']
      ring
    have hscaled : ((s - 1 + B / L) ^ 2 - (s - 1) ^ 2) * L ^ 2 ≤ gain D L * L ^ 2 := by
      rw [hid, hsum]
      linarith only [hsquare, hg]
    rw [hw]
    have hraw : (s - 1 + B / L) ^ 2 - (s - 1) ^ 2 ≤ gain D L := by
      by_contra! h
      exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h (sq_pos_of_pos hl))
    change (s - 1 + B / L) ^ 2 ≤ (s - 1) ^ 2 + gain D L
    linarith only [hraw]
  · rw [hw]
    exact (div_le_div_iff_of_pos_right hl).2 hB'

/-- Beyond a fixed center, the new width is strictly larger than the previous
logarithmic width, stays below the critical threshold, and has a proved disk bound. -/
theorem eventually_width_certificate :
    ∀ᶠ s : ℝ in atTop, 2 * marginConstant / Real.log s < width s ∧ width s < 1 / 2 ∧
      (s - 1 + width s) ^ 2 ≤
        (s - 1) ^ 2 + gain (4 * marginConstant * (s - 1)) (Real.log s) ∧
      width s ≤ 8 * marginConstant / Real.log s := by
  have hlog := Real.tendsto_log_atTop
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 + 16 * marginConstant),
    hlog.eventually (eventually_gt_atTop (16 * marginConstant)),
    hlog.eventually (eventually_gt_atTop |Real.log (4 * marginConstant)|),
    hloglog.eventually (eventually_gt_atTop (|Real.log (4 * marginConstant)| + 1))]
    with s hs hl ha hb
  have hp : 0 < Real.log s := by linarith only [hl, margin_pos]
  have h₂ := Real.log_le_sub_one_of_pos hp
  change |Real.log (4 * marginConstant)| + 1 < Real.log (Real.log s) at hb
  apply width_certificate hs hl
  · linarith only [hb, le_abs_self (Real.log (4 * marginConstant)),
      abs_nonneg (Real.log (4 * marginConstant))]
  · linarith only [h₂, ha, neg_abs_le (Real.log (4 * marginConstant))]

/-- The improved signed ordinary-prime bound holds at every sufficiently large
integer center simultaneously for all derivative orders at each interior radius. -/
theorem eventually_improved_ordinary_prime_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℚ, 0 < (q : ℝ) →
      (q : ℝ) < center n - 1 + width (center n) →
      ∃ B : ℕ, ∀ k : ℕ, |PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| *
        (q : ℝ) ^ k ≤ (B : ℝ) := by
  have hc : Tendsto center atTop atTop := by
    unfold center
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually eventually_width_certificate,
    hc.eventually (eventually_gt_atTop (1 : ℝ))] with n h hn
  have hlog := Real.log_pos hn
  have hw := (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) margin_pos) hlog).trans h.1
  let r : ℝ≥0 := ⟨center n - 1 + width (center n), by linarith only [hn, hw]⟩
  have hr : (r : ℝ) ≤ radius n := by
    change center n - 1 + width (center n) ≤ center n - 1 / 2
    linarith only [h.2.1]
  exact ordinary_prime_bounds n r hr hlog h.2.2.1

theorem tendsto_width_zero : Tendsto width atTop (𝓝 0) := by
  have hlow : ∀ᶠ s : ℝ in atTop, 0 ≤ width s := by
    filter_upwards [eventually_width_certificate, eventually_gt_atTop (1 : ℝ)] with s h hs
    have hp := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) margin_pos) (Real.log_pos hs)
    exact hp.le.trans h.1.le
  have hhigh : ∀ᶠ s : ℝ in atTop, width s ≤ 8 * marginConstant / Real.log s :=
    eventually_width_certificate.mono fun _ h => h.2.2.2
  have ht : Tendsto (fun s : ℝ => 8 * marginConstant / Real.log s) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (8 * marginConstant)
  exact squeeze_zero' hlow hhigh ht

/-- The remaining gap to the RH-equivalent single radius still tends to one half. -/
theorem tendsto_diagonal_radius_gap :
    Tendsto (fun n : ℕ => OrdinaryPrimeZeroAbscissa.diagonalRadius n -
      (center n - 1 + width (center n))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc : Tendsto center atTop atTop := by
    unfold center
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => 1 / 2 - (center n)⁻¹ - width (center n))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_apply, sub_zero] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).sub
        (tendsto_inv_atTop_zero.comp hc)).sub (tendsto_width_zero.comp hc))
  apply h.congr'
  filter_upwards with n
  unfold OrdinaryPrimeZeroAbscissa.diagonalRadius
  simp only [one_div]
  ring

/-- A point consistent with the logarithmic strip can be chosen above any
certified finite window. Its inclusion in the late disks exhibits the limit
of the strip argument alone. -/
theorem classical_strip_model_inside (H : ℝ) :
    ∃ t : ℝ, H < t ∧ 2 ≤ t ∧ 3 / 4 ≤ 1 - marginConstant / Real.log t ∧
      ∀ s : ℝ, 4 * t ^ 2 + 8 ≤ s →
        dist (⟨3 / 4, t⟩ : ℂ) (s : ℂ) < s - 1 / 2 - 1 / s := by
  let t := max (max (H + 1) 2) (Real.exp (4 * marginConstant))
  have hH : H + 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht : 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have he : Real.exp (4 * marginConstant) ≤ t := le_max_right _ _
  have hl : 4 * marginConstant ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  have hlog : 0 < Real.log t := Real.log_pos (by linarith only [ht])
  have hd : marginConstant / Real.log t ≤ 1 / 4 :=
    (div_le_iff₀ hlog).2 (by linarith only [hl])
  refine ⟨t, by linarith only [hH], ht, by linarith only [hd], ?_⟩
  intro s hs
  have hs8 : 8 ≤ s := by nlinarith only [hs, sq_nonneg t]
  have hp : 0 < s := by linarith only [hs8]
  have hrec : 1 / s ≤ (1 / 8 : ℝ) :=
    (div_le_iff₀ hp).2 (by linarith only [hs8])
  have hshort : dist (⟨3 / 4, t⟩ : ℂ) (s : ℂ) < s - 5 / 8 := by
    apply (sq_lt_sq₀ dist_nonneg (by linarith only [hs8] : 0 ≤ s - 5 / 8)).1
    rw [← squareDistance_eq_dist]
    change (s - 3 / 4) ^ 2 + t ^ 2 < (s - 5 / 8) ^ 2
    nlinarith only [hs]
  linarith only [hshort, hrec]

/--
info: 'RiemannResearch.Analysis.LogarithmicPrimeRadius.gain_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gain_identity

/--
info: 'RiemannResearch.Analysis.LogarithmicPrimeRadius.eventually_improved_ordinary_prime_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_improved_ordinary_prime_bounds

/--
info: 'RiemannResearch.Analysis.LogarithmicPrimeRadius.tendsto_diagonal_radius_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_radius_gap

/--
info: 'RiemannResearch.Analysis.LogarithmicPrimeRadius.classical_strip_model_inside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms classical_strip_model_inside

end RiemannResearch.Analysis.LogarithmicPrimeRadius
