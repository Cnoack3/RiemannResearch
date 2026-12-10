import RiemannResearch.Analysis.FMZRealLandauBand
import RiemannResearch.Analysis.ActualFixedFrequencyLandau

/-!
# A uniform right vertical side for real FMZ frequencies

The two integers bracketing exp u are retained with the length bound for the
phase integral. Every other positive integer has a quantitatively separated
logarithm. This uniform bound suffices for the moderate-frequency strip.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ArithmeticFunction
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

private theorem bracketing_log_gap {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 0 < k)
    (h0 : k ≠ ⌊x⌋₊) (h1 : k ≠ ⌊x⌋₊ + 1) :
    1 / (2 * x) ≤ |Real.log x - Real.log k| := by
  have hx0 := zero_lt_one.trans_le hx
  have hk0 : (0 : ℝ)<k := by exact_mod_cast hk
  have hlo := Nat.floor_le hx0.le
  have hhi := Nat.lt_floor_add_one x
  by_cases h : k < ⌊x⌋₊
  · have ha : (k : ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast (show k + 1 ≤ ⌊x⌋₊ by omega)
    have hxk : (k : ℝ) + 1 ≤ x := ha.trans hlo
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hx0)
    rw [Real.log_div hk0.ne' hx0.ne'] at hlog
    have hh := (mul_le_mul_of_nonneg_right hlog hx0.le)
    simp only [sub_mul, div_mul_cancel₀ _ hx0.ne', one_mul] at hh
    refine le_trans ((div_le_iff₀ (by positivity : 0<2 * x)).2 ?_)
      (le_abs_self (Real.log x - Real.log k))
    nlinarith only [hh, hxk]
  · have ha : ⌊x⌋₊ + 2 ≤ k := by omega
    have ha' : (⌊x⌋₊ : ℝ) + 2 ≤ k := by exact_mod_cast ha
    have hxk : x + 1 ≤ k := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hk0)
    rw [Real.log_div hx0.ne' hk0.ne'] at hlog
    have hh := (mul_le_mul_of_nonneg_right hlog hk0.le)
    simp only [sub_mul, div_mul_cancel₀ _ hk0.ne', one_mul] at hh
    have hgap : 1 / (2 * x) ≤ ((k : ℝ) - x) / k := by
      apply (div_le_div_iff₀ (by positivity) hk0).2
      have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxk)
      nlinarith only [h1, mul_nonneg hx0.le (sub_nonneg.mpr hxk), hxk, hx]
    have hfrac : ((k : ℝ) - x) / k ≤ Real.log k - Real.log x :=
      (div_le_iff₀ hk0).2 (by linarith only [hh])
    exact (hgap.trans hfrac).trans (by rw [abs_sub_comm]; exact le_abs_self _)

def rightNearConstant := 2 * Real.exp (3 * Real.log 2 / 2)

private theorem bracket_coefficient (u : ℝ) {k : ℕ} (hk : 0 < k) (hx : Real.exp u ≤ 2 * k) :
    Real.exp (3 * u / 2) * mangoldtSquareCoeff k ≤ rightNearConstant := by
  have hk0 : (0 : ℝ)<k := by exact_mod_cast hk
  have hl := Real.log_le_log (Real.exp_pos u) hx
  rw [Real.log_exp, Real.log_mul (by norm_num) hk0.ne'] at hl
  have hm : (Λ k : ℝ) ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
  have hlog : Real.log k ≤ 2 * Real.exp (Real.log k / 2) := by
    linarith only [Real.add_one_le_exp (Real.log k / 2)]
  calc
    _ ≤ Real.exp (3 * u / 2) * ((2 * Real.exp (Real.log k / 2)) / (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hm.trans hlog) (sq_nonneg _))
        (Real.exp_nonneg _)
    _ = 2 * Real.exp (3 * (u - Real.log k) / 2) := by
      rw [show (k : ℝ) ^ 2 = Real.exp (2 * Real.log k) by
        rw [two_mul, Real.exp_add, Real.exp_log hk0, sq]]
      rw [show 3 * (u - Real.log k) / 2 = (3 * u / 2 + Real.log k / 2) - 2 * Real.log k by ring,
        Real.exp_sub, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private theorem finitePhaseKernel_length {A B : ℝ} (hAB : A ≤ B) (t : ℝ) :
    ‖finitePhaseKernel A B t‖ ≤ B - A := by
  rw [← integral_phase_eq_finitePhaseKernel]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := 1)
    (f := fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)))
    (fun x _ => by rw [Complex.norm_exp]; simp)
  simpa [abs_of_nonneg (sub_nonneg.mpr hAB)] using h

/-- Uniform in the real frequency and both endpoints. No rationality or
Diophantine separation is assumed. -/
theorem norm_rightLandauLine_real_band {A B u : ℝ} (hAB : A ≤ B) (hu : 0 ≤ u) :
    ‖rightLandauLine A B u‖ ≤
      4 * Real.exp (5 * u / 2) * (∑' k : ℕ, mangoldtSquareCoeff k) + (2 * rightNearConstant) * (B - A) := by
  classical
  let x := Real.exp u
  let n := ⌊x⌋₊
  let e := Real.exp (3 * u / 2)
  let c := e / (2 * Real.pi)
  let W := B - A
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr hu
  have hn : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hW : 0 ≤ W := sub_nonneg.mpr hAB
  have he : 0 ≤ e := Real.exp_nonneg _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hce : c ≤ e := div_le_self he (by linarith [Real.pi_gt_three])
  let ν := fun k : ℕ => mangoldtSquareCoeff k
  let f := fun k : ℕ => -((c : ℝ) : ℂ) * ((ν k : ℂ) * finitePhaseKernel A B (u - Real.log k))
  have heq : rightLandauLine A B u = ∑' k, f k := by
    rw [rightLandauLine_eq_kernel_tsum]; exact (tsum_mul_left ..).symm
  let b := fun k : ℕ => (4 * e * x) * ν k +
    (if k=n then rightNearConstant * W else 0) + (if k=n + 1 then rightNearConstant * W else 0)
  have hb : HasSum b ((4 * e * x) * (∑' k, ν k) + rightNearConstant * W + rightNearConstant * W) := by
    exact ((summable_mangoldtSquareCoeff.hasSum.mul_left (4 * e * x)).add
      (hasSum_ite_eq n _)).add (hasSum_ite_eq (n + 1) _)
  have hclose {k : ℕ} (hk : k=n ∨ k=n + 1) : e * ν k ≤ rightNearConstant := by
    have hkn : n ≤ k := by omega
    have hkr : (n : ℝ) ≤ k := by exact_mod_cast hkn
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hn.trans hkn
    have hx' := Nat.lt_floor_add_one x
    change x < (n : ℝ) + 1 at hx'
    exact bracket_coefficient u (by omega) (by change x ≤ 2 * k; linarith)
  have hmaj (k : ℕ) : ‖f k‖ ≤ b k := by
    have hν : 0 ≤ ν k := mangoldtSquareCoeff_nonneg k
    have hv : 0 ≤ 4 * e * x * ν k := by positivity
    have ha : ‖f k‖ = (c * ν k) * ‖finitePhaseKernel A B (u - Real.log k)‖ := by
      simp [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hν, mul_assoc]
    rw [ha]
    by_cases hk : k=n ∨ k=n + 1
    · have hh := mul_le_mul ((mul_le_mul_of_nonneg_right hce hν).trans (hclose hk))
        (finitePhaseKernel_length hAB (u - Real.log k)) (norm_nonneg _) (by dsimp [rightNearConstant]; positivity)
      change _ ≤ rightNearConstant * W at hh
      rcases hk with hk | hk
      · have h1 : k ≠ n + 1 := by omega
        simp only [b, if_pos hk, if_neg h1, add_zero]
        exact hh.trans (le_add_of_nonneg_left hv)
      · have h0 : k ≠ n := by omega
        simp only [b, if_neg h0, if_pos hk, add_zero]
        exact hh.trans (le_add_of_nonneg_left hv)
    · have h0 : k ≠ n := fun h => hk (Or.inl h)
      have h1 : k ≠ n + 1 := fun h => hk (Or.inr h)
      simp only [b, if_neg h0, if_neg h1, add_zero]
      by_cases hk0 : k=0
      · subst k; simp [ν, mangoldtSquareCoeff]
      have hgap := bracketing_log_gap hx (Nat.pos_of_ne_zero hk0) h0 h1
      change 1 / (2 * x) ≤ |Real.log (Real.exp u) - Real.log (k : ℝ)| at hgap
      rw [Real.log_exp] at hgap
      have hg : 0 < |u - Real.log k| := (by positivity : 0 < 1 / (2 * x)).trans_le hgap
      have hh : ‖finitePhaseKernel A B (u - Real.log k)‖ ≤ 4 * x := by
        refine (norm_finitePhaseKernel_le (abs_pos.mp hg) A B).trans ((div_le_iff₀ hg).2 ?_)
        have h := (div_le_iff₀ (by positivity : 0 < 2 * x)).1 hgap
        linarith only [h]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hce hν) hh (norm_nonneg _)
        (mul_nonneg he hν)).trans_eq (by ring)
  rw [heq]
  refine (tsum_of_norm_bounded hb hmaj).trans_eq ?_
  have hh : e * x = Real.exp (5 * u / 2) := by
    dsimp only [e, x]; rw [← Real.exp_add]; congr 1; ring
  change (4 * e * x) * _ + rightNearConstant * W + rightNearConstant * W = _
  rw [show 4 * e * x = 4 * Real.exp (5 * u / 2) by rw [mul_assoc, hh]]
  dsimp only [ν, W]; ring

end RiemannResearch.Analysis.GeneralFrequencyFMZ
