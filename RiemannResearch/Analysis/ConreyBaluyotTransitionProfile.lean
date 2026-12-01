import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import RiemannResearch.NumberTheory.GcdWindowMoments
import Mathlib.Analysis.Complex.Basic

/-! # The actual mollifier and the compact transition profile

The positive series for the weight in Baluyot, *On the zeros of Riemann's
zeta-function*, (1.2.7), compares the two coefficient families on the head
and gains a factor of the distance from the half-line in the damped tail.
The squared sums here concern the coefficients before multiplication by zeta.
The signed center-average hypothesis in ConreyBaluyotEndpointGridBudget
remains open.
-/

noncomputable section
open Complex
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- Explicit lower bounds on the logarithmic length and transition product
of every positive integer strike at the four-sevenths mollifier length. -/
theorem fourSevenths_grid_log_bounds {U : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hU : Real.exp 50 ≤ U) :
    24 ≤ Real.log ((U / 2) ^ (4 / 7 : ℝ)) ∧
    1 ≤ (2 * (k : ℝ) / Real.log U) * Real.log ((U / 2) ^ (4 / 7 : ℝ)) := by
  have hpos : 0 < U := (Real.exp_pos _).trans_le hU
  have hL : 50 ≤ Real.log U := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 50) hU
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ)<2 by norm_num)]
  have hlog : Real.log ((U / 2) ^ (4 / 7 : ℝ)) =
      (4 / 7 : ℝ) * (Real.log U - Real.log 2) := by
    rw [Real.log_rpow (by positivity), Real.log_div (ne_of_gt hpos) (by norm_num)]
  rw [hlog]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < Real.log U)]
    have hm := mul_le_mul_of_nonneg_right hkr
      (show 0 ≤ 4 / 7 * (Real.log U - Real.log 2) by linarith)
    nlinarith

/-- Every strike in the endpoint logarithmic transition band has
δ ≤ 1/2 as soon as log U ≥ 7056. -/
theorem fourSevenths_grid_delta_le_half {U : ℝ} {k : ℕ}
    (hL : 7056 ≤ Real.log U)
    (ht : (4 / 3 - 2 * (4 / 7 : ℝ)) * (k : ℝ) < 2 * Real.log (Real.log U)) :
    2 * (k : ℝ) / Real.log U ≤ 1 / 2 := by
  let L := Real.log U
  have h : 7056 ≤ L := hL
  have hLp : 0 < L := by linarith
  have hs : 84 ≤ Real.sqrt L := by
    calc
      (84 : ℝ) = Real.sqrt 7056 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLp)
  rw [Real.log_sqrt hLp.le] at hlog
  have hmul := mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg L)
  have hsq := Real.sq_sqrt hLp.le
  change (4 / 3 - 2 * (4 / 7 : ℝ)) * (k : ℝ) < 2 * Real.log L at ht
  change 2 * (k : ℝ) / L ≤ 1 / 2
  apply (div_le_iff₀ hLp).mpr
  nlinarith only [ht, hlog, hmul, hsq]

/-- A lower bound for the actual normalization at *every* positive grid
strike, including strikes outside the thin band. -/
theorem weight_re_lower_fourSevenths_grid {U : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hU : Real.exp 50 ≤ U) :
    1 / 3 ≤ (weight (1 / 2 + (k : ℝ) / Real.log U) ((U / 2) ^ (4 / 7 : ℝ))).re := by
  let y := (U / 2) ^ (4 / 7 : ℝ)
  let L := Real.log U
  have hp : 0 < U := (Real.exp_pos _).trans_le hU
  have hL : 50 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 50) hU
  have hLp : 0 < L := by linarith
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hly : 24 ≤ Real.log y := (fourSevenths_grid_log_bounds k hk hU).1
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hy2 : 2 ≤ y := (Real.log_le_log_iff (by norm_num) hy).mp (by linarith)
  let N := ⌈y / 2⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNear : y / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNmax : (N : ℝ) ≤ y / 2 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y / 2)).le
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) / L := div_pos (by linarith) hLp
  have hlog : Real.log (y / 2) = (4 / 7 : ℝ) * (L - Real.log 2) - Real.log 2 := by
    rw [Real.log_div hy.ne' (by norm_num)]
    dsimp only [y, L]
    rw [Real.log_rpow (by positivity), Real.log_div hp.ne' (by norm_num)]
  have hbase : L ≤ 2 * Real.log (y / 2) := by rw [hlog]; linarith
  have hlp : 0 ≤ Real.log (y / 2) := by linarith
  have hlogN := Real.log_le_log (by positivity : 0 < y / 2) hNear
  have hu : 1 ≤ (2 * (1 / 2 + (k : ℝ) / L) - 1) * Real.log N := by
    rw [show 2 * (1 / 2 + (k : ℝ) / L) - 1 = 2 * (k : ℝ) / L by ring,
        div_mul_eq_mul_div, le_div_iff₀ hLp, one_mul]
    nlinarith only [hbase, mul_le_mul_of_nonneg_right hkR hlp,
      mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg (α := ℝ) k)]
  have hw := weight_re_lower_of_coupled_strike (σ := 1 / 2 + (k : ℝ) / L)
    (x := y) (u := 1) (by linarith) hN (by linarith only [hNmax, hy2]) hu
  have hE : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hfrac : (1 - Real.exp (-1)) / (Real.exp 1 - 1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', sub_ne_zero.mpr hE.ne']
  exact (show 1 / 3 ≤ 1 / Real.exp 1 from one_div_le_one_div_of_le (Real.exp_pos _)
    (by linarith [Real.exp_one_lt_d9])).trans (hfrac ▸ hw)

/-- Conventional power profile, extended by zero beyond its real cutoff. -/
def compactMollifierCoefficient (δ y : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ y then (ArithmeticFunction.moebius n : ℂ) *
    (((1 - ((n : ℝ) / y) ^ δ) / (1 - y ^ (-δ)) : ℝ) : ℂ) else 0

private theorem transitionRatio_error {v w b s E : ℝ}
    (hE : 0 ≤ E) (hb : 0 ≤ b) (hbs : b ≤ s) (hs : s ≤ 1)
    (hb1 : b < 1) (hw : 1 / 4 ≤ w)
    (hv : |v - (1 - s)| ≤ E * s) (hy : |w - (1 - b)| ≤ E * b) :
    |v / w - (1 - s) / (1 - b)| ≤ 8 * E * s := by
  let q := (1 - s) / (1 - b)
  have hb' : 0 < 1 - b := sub_pos.mpr hb1
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs) hb'.le
  have hq1 : q ≤ 1 := (div_le_one hb').mpr (by linarith)
  have hw' : 0 < w := by linarith
  have heq : (1 - s) = q * (1 - b) := (div_mul_cancel₀ _ hb'.ne').symm
  have hnum : |v - q * w| ≤ 2 * E * s := calc
    _ = |(v - (1 - s)) - q * (w - (1 - b))| := by congr 1; linarith only [heq]
    _ ≤ |v - (1 - s)| + |q * (w - (1 - b))| := abs_sub _ _
    _ ≤ E * s + E * b := by
      rw [abs_mul, abs_of_nonneg hq]
      exact add_le_add hv ((mul_le_mul_of_nonneg_left hy hq).trans
        ((mul_le_mul_of_nonneg_right hq1 (mul_nonneg hE hb)).trans_eq (one_mul _)))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbs hE]
  change |v / w - q| ≤ _
  rw [show v / w - q = (v - q * w) / w by field_simp, abs_div, abs_of_pos hw']
  apply (div_le_iff₀ hw').mpr
  have hs0 := hb.trans hbs
  have hn : 0 ≤ 8 * E * s := by positivity
  linarith only [hnum, mul_le_mul_of_nonneg_left hw hn]

private theorem coefficient_error_of_weight_approx {σ y δ : ℝ} {n : ℕ}
    (hd : 0 < δ) (hn : 0 < n) (hny : (n : ℝ) ≤ y)
    (hb1 : y ^ (-δ) < 1) (hw : 1 / 4 ≤ (weight σ y).re)
    (ha : ∀ x : ℝ, 1 ≤ x →
      |(weight σ x).re - (1 - x ^ (-δ))| ≤ 6 * δ * x ^ (-δ)) :
    ‖mollifierCoefficient σ y n - compactMollifierCoefficient δ y n‖ ≤
      48 * δ * ((n : ℝ) / y) ^ δ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hy := hn'.trans_le hny
  have hy1 := hn1.trans hny
  have hscale := div_pos hy hn'
  have hscale1 := (one_le_div hn').mpr hny
  let s := ((n : ℝ) / y) ^ δ
  let b := y ^ (-δ)
  have hpow : (y / (n : ℝ)) ^ (-δ) = s := by
    rw [Real.rpow_neg hscale.le, ← Real.inv_rpow hscale.le, inv_div]
  have hbs : b ≤ s := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hscale
      ((div_le_iff₀ hn').mpr (by nlinarith only [mul_le_mul_of_nonneg_left hn1 hy.le])) (neg_nonpos.mpr hd.le)
  have hs : s ≤ 1 := Real.rpow_le_one (div_nonneg hn'.le hy.le) ((div_le_one hy).mpr hny) hd.le
  have hv := ha _ hscale1
  rw [hpow] at hv
  have hratio := transitionRatio_error (E := 6 * δ) (by positivity)
    (Real.rpow_nonneg hy.le _) hbs hs hb1 hw hv (ha _ hy1)
  have hreal (x : ℝ) (hx : 0 < x) : weight σ x = ((weight σ x).re : ℂ) := by
    apply Complex.ext <;> simp [weight_im_eq_zero (σ := σ) hx]
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  rw [compactMollifierCoefficient, if_pos hny, mollifierCoefficient,
    hreal _ hscale, hreal _ hy, ← Complex.ofReal_div, ← mul_sub, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
    ((one_mul _).le.trans (hratio.trans_eq (by ring)))

private theorem transition_lambert_tail_sum {σ t : ℝ} (hσ : 1 / 2 < σ) (ht : 1 ≤ t) :
    (∑' m : ℕ, weightLambertRow σ (1 / t) m) ≤ 4 * Real.exp (-t) := by
  have ht' : 0 < t := by linarith
  let q := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 / 2 := by
    dsimp [q]
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [Real.add_one_le_exp t])
  have hg := (hasSum_geometric_of_lt_one hq0.le (by linarith : q < 1)).mul_left (2 * q)
  have hr (j : ℕ) : weightLambertRow σ (1 / t) (j + 1) ≤ (2 * q) * q ^ j := by
    let v := ((j : ℝ) + 1) * t
    have hvt : t ≤ v := by dsimp [v]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ht'.le]
    have hv : 0 < v := ht'.trans_le hvt
    have hev : 2 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hp : 1 ≤ ((j : ℝ) + 1) ^ (2 * σ - 1) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    have hpinv : (((j : ℝ) + 1) ^ (2 * σ - 1))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hp
    have hab : 1 / (Real.exp v - 1) ≤ 2 * Real.exp (-v) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by linarith) (Real.exp_pos _)).mpr
      linarith
    have hqv : Real.exp (-v) = q * q ^ j := by
      dsimp [q, v]
      rw [show - (((j : ℝ) + 1) * t) = -t + (j : ℝ) * (-t) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [weightLambertRow, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [show ((j : ℝ) + 1) / (1 / t) = v by dsimp [v]; field_simp]
    change _ / (Real.exp v - 1) ≤ _
    calc
      _ ≤ 1 / (Real.exp v - 1) := div_le_div_of_nonneg_right hpinv (by linarith)
      _ ≤ 2 * Real.exp (-v) := hab
      _ = _ := by rw [hqv]; ring
  have hsum := summable_weightLambertRow σ (one_div_pos.mpr ht')
  have hs := ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum hr hg.summable
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, show weightLambertRow σ (1 / t) 0 = 0 by simp [weightLambertRow],
    zero_add] at hsplit
  rw [← hsplit]
  apply hs.trans
  rw [hg.tsum_eq, ← div_eq_mul_inv]
  change 2 * q / (1 - q) ≤ 4 * q
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr hq1)]

/-- An inverse-zeta gain accompanies the exponential damping beyond the cutoff. -/
theorem weight_re_tail_inverse_zeta {σ t : ℝ} (hσ : 1 / 2 < σ) (ht : 1 ≤ t) :
    (weight σ (1 / t)).re * (riemannZeta ((2 * σ : ℝ) : ℂ)).re ≤ 4 * Real.exp (-(t / 2)) := by
  have ht' : 0 < t := by linarith
  have hz : riemannZeta ((2 * σ : ℝ) : ℂ) = ((riemannZeta ((2 * σ : ℝ) : ℂ)).re : ℂ) := by
    rw [riemannZeta_real_eq_tsum_norm (by linarith)]; simp
  have h := congrArg Complex.re (weight_mul_scale_zeta_eq_lambert hσ (one_div_pos.mpr ht'))
  rw [hz] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, mul_zero, add_zero, sub_zero] at h
  have hb := transition_lambert_tail_sum hσ ht
  rw [← h] at hb
  have hc := mul_le_mul_of_nonneg_left hb ht'.le
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t / 2 - 1)) (Real.exp_pos 1).le
  rw [← Real.exp_add, sub_add_cancel] at he
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hte : t ≤ Real.exp (t / 2) := by
    nlinarith only [he, mul_nonneg ht'.le (sub_nonneg.mpr h2)]
  have hte' := mul_le_mul_of_nonneg_right hte (Real.exp_pos (-t)).le
  rw [← Real.exp_add, show t / 2 + -t = -(t / 2) by ring] at hte'
  calc
    _ = t * ((weight σ (1 / t)).re * (1 / t * (riemannZeta ((2 * σ : ℝ) : ℂ)).re)) := by field_simp
    _ ≤ t * (4 * Real.exp (-t)) := hc
    _ ≤ _ := by linarith only [hte']

/-- Tail comparison with the zero extension of the compact profile. -/
theorem norm_mollifierCoefficient_transition_tail {σ y : ℝ} (hσ : 1 / 2 < σ)
    (hy : 0 < y) (hw : 1 / 4 ≤ (weight σ y).re)
    {n : ℕ} (hn : y ≤ (n : ℝ)) :
    ‖mollifierCoefficient σ y n‖ ≤ 16 * (2 * σ - 1) * Real.exp (-((n : ℝ) / y / 2)) := by
  have hn' := hy.trans_le hn
  have hny := div_pos hy hn'
  have hd : 0 < 2 * σ - 1 := by linarith
  have h := weight_re_tail_inverse_zeta hσ ((one_le_div hy).mpr hn)
  rw [show 1 / ((n : ℝ) / y) = y / n by field_simp] at h
  have hW := weight_re_pos_of_pos hσ hny
  have hm := mul_le_mul_of_nonneg_left (weightZeta_power_bounds hσ).1 hW.le
  have htop := mul_le_mul_of_nonneg_right (hm.trans h) hd.le
  have hd' : (weight σ (y / n)).re * (1 / (2 * σ - 1)) * (2 * σ - 1) =
    (weight σ (y / n)).re := by field_simp
  rw [hd'] at htop
  have e (x : ℝ) (hx : 0 < x) : weight σ x = ((weight σ x).re : ℂ) := by
    apply Complex.ext <;> simp [weight_im_eq_zero (σ := σ) hx]
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  rw [mollifierCoefficient, norm_mul, norm_div, e _ hny, e _ hy,
    Complex.norm_of_nonneg hW.le, Complex.norm_of_nonneg (weight_re_pos_of_pos hσ hy).le]
  calc
    _ ≤ 1 * ((weight σ (y / n)).re / (weight σ y).re) :=
      mul_le_mul_of_nonneg_right hμ (div_nonneg hW.le (weight_re_pos_of_pos hσ hy).le)
    _ ≤ _ := by
      rw [one_mul]
      apply (div_le_iff₀ (weight_re_pos_of_pos hσ hy)).mpr
      have hpos : 0 ≤ 16 * (2 * σ - 1) * Real.exp (-((n : ℝ) / y / 2)) := by positivity
      linarith only [htop, mul_le_mul_of_nonneg_left hw hpos]

/-- A coefficient error with the Lambert taper has small squared Dirichlet mass
on every positive-integer section ending at or below the mollifier length. -/
theorem taperedCoefficient_head_energy {N : ℕ} {y δ D : ℝ} (err : ℕ → ℂ)
    (hN : 0 < N) (hNy : (N : ℝ) ≤ y) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (he : ∀ n ∈ Finset.Icc 1 N, ‖err n‖ ≤ D * δ * ((n : ℝ) / y) ^ δ) :
    (∑ n ∈ Finset.Icc 1 N, ‖err n‖ ^ 2 * (n : ℝ) ^ (-(1 + δ))) ≤
      D ^ 2 * δ * y ^ (-δ) := by
  have hy : 0 < y := (Nat.cast_pos.mpr hN).trans_le hNy
  have hyD := Real.rpow_pos_of_pos hy δ
  let C := (D * δ / y ^ δ) ^ 2
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖err n‖ ^ 2 * (n : ℝ) ^ (-(1 + δ)) ≤ C * (n : ℝ) ^ (δ - 1) := by
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hs := pow_le_pow_left₀ (norm_nonneg (err n)) (he n hn) 2
    have hpow : ((n : ℝ) ^ δ) ^ 2 * (n : ℝ) ^ (-(1 + δ)) = (n : ℝ) ^ (δ - 1) := by
      rw [pow_two, ← Real.rpow_add hnp, ← Real.rpow_add hnp]
      congr 1
      ring
    calc
      _ ≤ (D * δ * ((n : ℝ) / y) ^ δ) ^ 2 * (n : ℝ) ^ (-(1 + δ)) :=
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hnp.le _)
      _ = C * (((n : ℝ) ^ δ) ^ 2 * (n : ℝ) ^ (-(1 + δ))) := by
        dsimp [C]
        rw [Real.div_rpow hnp.le hy.le]
        ring
      _ = _ := by rw [hpow]
  have hsum := RiemannResearch.NumberTheory.sum_Icc_rpow_sub_two_le N hN (1 + δ)
    (by linarith only [hd]) (by linarith only [hd₁])
  rw [show 1 + δ - 2 = δ - 1 by ring, show 1 + δ - 1 = δ by ring] at hsum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, C * (n : ℝ) ^ (δ - 1) := Finset.sum_le_sum hterm
    _ = C * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (δ - 1) := by rw [Finset.mul_sum]
    _ ≤ C * ((N : ℝ) ^ δ / δ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ C * (y ^ δ / δ) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg N) hNy hd.le) hd.le)
      (sq_nonneg _)
    _ = _ := by
      dsimp [C]
      rw [Real.rpow_neg hy.le]
      field_simp [hd.ne', hyD.ne'] <;> ring

/-- Dirichlet mass of any finite tail of an exponentially damped sequence. -/
theorem taperedCoefficient_tail_energy {δ D y : ℝ} (hy : 0 < y) (hd : 0 ≤ δ)
    (err : ℕ → ℂ) (S : Finset ℕ) (hs : ∀ n ∈ S, y ≤ (n : ℝ))
    (he : ∀ n ∈ S, ‖err n‖ ≤ D * δ * Real.exp (-((n : ℝ) / y / 2))) :
    (∑ n ∈ S, ‖err n‖^2 * (n : ℝ) ^ (-(1 + δ))) ≤ D ^ 2 * δ ^ 2 * y ^ (-δ) := by
  let t := 1 / y
  let q := Real.exp (-t)
  have ht : 0 < t := one_div_pos.mpr hy
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hsum := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hq).mul_left q
  have hp (n : ℕ) : Real.exp (-((n : ℝ) / y / 2)) ^ 2 = q ^ n := by
    dsimp only [q]
    rw [pow_two, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    ring
  let C := (D * δ) ^ 2 * y ^ (-(1 + δ))
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy.le _)
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖err n‖^2 * (n : ℝ) ^ (-(1 + δ)) ≤ C * q ^ n := by
    have hnp := hy.trans_le (hs n hn)
    have hb := pow_le_pow_left₀ (norm_nonneg _) (he n hn) 2
    have hc' := Real.rpow_le_rpow_of_nonpos hy (hs n hn) (show - (1 + δ) ≤ 0 by linarith)
    have hm := mul_le_mul hb hc' (Real.rpow_nonneg hnp.le _) (sq_nonneg _)
    dsimp [C]
    rw [mul_pow, hp n] at hm
    linarith only [hm]
  have hge : (∑ n ∈ S, q ^ n) ≤ y := by
    let T := S.image (fun n : ℕ => n - 1)
    have htSum : (∑ n ∈ S, q ^ n) = ∑ j ∈ T, q * q ^ j := by
      dsimp only [T]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro n hn
        have hn' : 0 < n := Nat.cast_pos.mp (hy.trans_le (hs n hn))
        rw [← pow_succ', Nat.sub_add_cancel hn']
      · intro a ha b hb hab
        have ha' : 0 < a := Nat.cast_pos.mp (hy.trans_le (hs a ha))
        have hb' : 0 < b := Nat.cast_pos.mp (hy.trans_le (hs b hb))
        change a - 1 = b - 1 at hab
        omega
    rw [htSum]
    apply (hsum.summable.sum_le_tsum T fun j _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le j)).trans
    rw [hsum.tsum_eq, ← div_eq_mul_inv]
    apply (div_le_iff₀ (sub_pos.mpr hq)).mpr
    dsimp [q]
    rw [Real.exp_neg]
    have h := Real.add_one_le_exp t
    have h' := mul_le_mul_of_nonneg_left h hy.le
    have hyt : y * t = 1 := by dsimp [t]; field_simp
    have h'' : 1 + y ≤ y * Real.exp t := by linarith only [h', hyt]
    apply (mul_le_mul_iff_left₀ (Real.exp_pos t)).mp
    calc
      _ = 1 := by field_simp
      _ ≤ y * Real.exp t - y := by linarith only [h'']
      _ = _ := by field_simp <;> ring
  calc
    _ ≤ ∑ n ∈ S, C * q ^ n := Finset.sum_le_sum hterm
    _ = C * (∑ n ∈ S, q ^ n) := by rw [Finset.mul_sum]
    _ ≤ C * y := mul_le_mul_of_nonneg_left hge hc
    _ = _ := by
      dsimp [C]
      rw [show - (1 + δ) = -δ - 1 by ring, Real.rpow_sub_one hy.ne']
      field_simp <;> ring

/-- On the head, the normalized error retains the power taper. -/
theorem mollifierCoefficient_transition_error {σ y : ℝ} {n : ℕ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 1 < y)
    (hw : 1 / 4 ≤ (weight σ y).re) (hn : 0 < n) (hny : (n : ℝ) ≤ y) :
    ‖mollifierCoefficient σ y n - compactMollifierCoefficient (2 * σ - 1) y n‖ ≤
      48 * (2 * σ - 1) * ((n : ℝ) / y) ^ (2 * σ - 1) := by
  have hd0 : 0 < 2 * σ - 1 := by linarith
  have hb : y ^ (-(2 * σ - 1)) < 1 := by
    rw [Real.rpow_neg (by linarith : 0 ≤ y)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr (Real.one_lt_rpow hy hd0)
  exact coefficient_error_of_weight_approx hd0 hn hny hb hw
    (fun x hx => weight_re_transition_approx hσ hd hx)

/-- At the integer endpoint strikes the only restrictions are the height,
the logarithmic transition band, and the coefficient's head cutoff. -/
theorem mollifierCoefficient_fourSevenths_grid_error {U : ℝ} {k n : ℕ}
    (hU : Real.exp 7056 ≤ U) (hk : 1 ≤ k)
    (hband : (4 / 3 - 2 * (4 / 7 : ℝ)) * (k : ℝ) < 2 * Real.log (Real.log U))
    (hn : 0 < n) (hny : (n : ℝ) ≤ (U / 2) ^ (4 / 7 : ℝ)) :
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    let y := (U / 2) ^ (4 / 7 : ℝ)
    let δ := 2 * (k : ℝ) / Real.log U
    ‖mollifierCoefficient σ y n - compactMollifierCoefficient δ y n‖ ≤
      48 * δ * ((n : ℝ) / y) ^ δ := by
  dsimp only
  have hL : 7056 ≤ Real.log U := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hU
  have hLp : 0 < Real.log U := by linarith
  have hU50 := (Real.exp_le_exp.mpr (by norm_num : (50 : ℝ) ≤ 7056)).trans hU
  have hylog := (fourSevenths_grid_log_bounds k hk hU50).1
  have hypos : 0 < (U / 2) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos
    (div_pos ((Real.exp_pos _).trans_le hU) (by norm_num)) _
  have hy : 1 < (U / 2) ^ (4 / 7 : ℝ) := (Real.log_pos_iff hypos.le).mp (by linarith)
  have hw := weight_re_lower_fourSevenths_grid k hk hU50
  have hd := fourSevenths_grid_delta_le_half hL hband
  have hkp : 0 < (k : ℝ) / Real.log U := div_pos (Nat.cast_pos.mpr hk) hLp
  have he : 2 * (1 / 2 + (k : ℝ) / Real.log U) - 1 = 2 * (k : ℝ) / Real.log U := by ring
  rw [← he]
  exact mollifierCoefficient_transition_error (by linarith only [hkp]) (he.trans_le hd)
    hy (by linarith only [hw]) hn hny

/-- The squared Dirichlet mass of the head replacement, before multiplication
by zeta. -/
theorem mollifierCoefficient_transition_head_energy {σ y : ℝ} {N : ℕ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 1 < y)
    (hw : 1 / 4 ≤ (weight σ y).re) (hN : 0 < N) (hNy : (N : ℝ) ≤ y) :
    (∑ n ∈ Finset.Icc 1 N,
      ‖mollifierCoefficient σ y n - compactMollifierCoefficient (2 * σ - 1) y n‖^2 *
      (n : ℝ) ^ (-(1 + (2 * σ - 1)))) ≤ 2304 * (2 * σ - 1) * y ^ (-(2 * σ - 1)) := by
  have h := taperedCoefficient_head_energy (δ := 2 * σ - 1) (D := 48)
    (fun n => mollifierCoefficient σ y n - compactMollifierCoefficient (2 * σ - 1) y n)
    hN hNy (by linarith only [hσ]) (by linarith only [hd])
    (fun n hn => mollifierCoefficient_transition_error hσ hd hy hw
      (Finset.mem_Icc.mp hn).1 ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hNy))
  simpa only [show (48 : ℝ) ^ 2 = 2304 by norm_num] using h

/-- Every finite selection beyond the real cutoff obeys the squared tail bound. -/
theorem mollifierCoefficient_transition_tail_energy {σ y : ℝ}
    (hσ : 1 / 2 < σ) (hy : 0 < y) (hw : 1 / 4 ≤ (weight σ y).re)
    (S : Finset ℕ) (hs : ∀ n ∈ S, y ≤ (n : ℝ)) :
    (∑ n ∈ S, ‖mollifierCoefficient σ y n‖^2 * (n : ℝ) ^ (-(1 + (2 * σ - 1)))) ≤
      256 * (2 * σ - 1) ^ 2 * y ^ (-(2 * σ - 1)) := by
  have h := taperedCoefficient_tail_energy (D := 16) (δ := 2 * σ - 1) hy (by linarith only [hσ])
    (mollifierCoefficient σ y) S hs
    (fun n hn => norm_mollifierCoefficient_transition_tail hσ hy hw (hs n hn))
  simpa only [show (16 : ℝ) ^ 2 = 256 by norm_num] using h

#print axioms mollifierCoefficient_fourSevenths_grid_error
#print axioms mollifierCoefficient_transition_head_energy
#print axioms mollifierCoefficient_transition_tail_energy
end RiemannResearch.Analysis.ConreyBaluyot
