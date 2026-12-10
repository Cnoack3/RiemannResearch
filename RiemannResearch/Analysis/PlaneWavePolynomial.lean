import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Taylor truncation on the imaginary axis
The real integral recurrence preserves the unit modulus of the phase.
The estimate has no exponential prefactor. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.PlaneWave

/-- Truncate the exponential after powers strictly below m. -/
def trunc (a : ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, (a * (s : ℂ)) ^ k / (k.factorial : ℂ)

private theorem trunc_succ (a : ℂ) (m : ℕ) (s : ℝ) :
    trunc a (m + 1) s = trunc a m s + (a * s) ^ m / (m.factorial : ℂ) := by
  simp [trunc, Finset.sum_range_succ]

private theorem trunc_deriv (a : ℂ) (m : ℕ) (s : ℝ) :
    HasDerivAt (trunc a (m + 1)) (a * trunc a m s) s := by
  induction m with
  | zero =>
    have eq : trunc a (0 + 1) = (fun _ : ℝ => (1 : ℂ)) := by
      funext t
      simp [trunc]
    rw [eq]
    simpa [trunc] using (hasDerivAt_const s (1 : ℂ))
  | succ m ih =>
    have hz : HasDerivAt (fun r : ℝ => a * (r : ℂ)) a s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
    have h := ih.add ((hz.pow (m + 1)).div_const (((m + 1).factorial : ℂ)))
    rw [show trunc a ((m + 1) + 1) = (fun t : ℝ =>
      trunc a (m + 1) t + (a * (t : ℂ)) ^ (m + 1) / ((m + 1).factorial : ℂ)) from
      funext (trunc_succ a (m + 1))]
    apply h.congr_deriv
    rw [trunc_succ a m s, Nat.factorial_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [show (m.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero m,
      show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m]
    <;> ring

/-- The imaginary-axis error at nonnegative time, including the empty sum. -/
theorem norm_sub_trunc (v : ℝ) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (((v : ℂ) * Complex.I) * s) - trunc ((v : ℂ) * Complex.I) m s‖ ≤
      |v| ^ m * s ^ m / (m.factorial : ℝ) := by
  let a : ℂ := (v : ℂ) * Complex.I
  change ‖Complex.exp (a * s) - trunc a m s‖ ≤ _
  have ha : ‖a‖ = |v| := by simp [a]
  induction m generalizing s with
  | zero => simp [trunc, a, Complex.norm_exp, Complex.mul_re]
  | succ m ih =>
    let f := fun t : ℝ => Complex.exp (a * t) - trunc a (m + 1) t
    let g := fun t : ℝ => a * (Complex.exp (a * t) - trunc a m t)
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      have h : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      dsimp only [g, f]
      apply (h.cexp.sub (trunc_deriv a m t)).congr_deriv
      ring
    have hc : Continuous g := by unfold g trunc; fun_prop
    have hz : f 0 = 0 := by
      simp [f, trunc, Finset.sum_range_succ', zero_pow]
    have hi : (∫ t in 0..s, g t) = f s := by
      simpa only [hz, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hd t) (hc.intervalIntegrable 0 s)
    change ‖f s‖ ≤ _
    rw [← hi]
    have hb : ‖∫ t in 0..s, g t‖ ≤
        ∫ t in 0..s, (|v| ^ (m + 1) / (m.factorial : ℝ)) * t ^ m := by
      apply intervalIntegral.norm_integral_le_of_norm_le hs
      · exact Filter.Eventually.of_forall fun t ht => by
          dsimp [g]
          rw [norm_mul, ha]
          calc
            _ ≤ |v| * (|v| ^ m * t ^ m / (m.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih ht.1.le) (abs_nonneg _)
            _ = _ := by rw [pow_succ]; ring
      · exact (by fun_prop : Continuous
            (fun t : ℝ => (|v| ^ (m + 1) / (m.factorial : ℝ)) * t ^ m)).intervalIntegrable _ _
    refine hb.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    field_simp [show (m.factorial : ℝ) ≠ 0 by positivity,
      show (m : ℝ) + 1 ≠ 0 by positivity] <;> ring

/-- Pointwise estimate for the frequency rows used by the residue chart. -/
theorem band_wave_error (m : ℕ) {x R t : ℝ} (hx : |x| ≤ R) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Complex.exp ((((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * t) -
        trunc (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) m t‖ ≤
      (2 * Real.pi * R) ^ m / (m.factorial : ℝ) * t ^ m := by
  refine (norm_sub_trunc (2 * Real.pi * x) m ht.1).trans ?_
  have h : |2 * Real.pi * x| ≤ 2 * Real.pi * R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    gcongr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h m) (pow_nonneg ht.1 m))
    (Nat.cast_nonneg _)

/-- A logarithmic test for the integer degree. Writing b = 2πR and
L = -log e, the test is 2m(log m - 1 - log b) ≥ L. -/
theorem factorial_budget_of_log_test {m : ℕ} (hm : m ≠ 0) {b e : ℝ}
    (hb : 0 < b) (he : 0 < e)
    (h : -Real.log e ≤ 2 * (m : ℝ) * (Real.log m - 1 - Real.log b)) :
    (b ^ m / (m.factorial : ℝ)) ^ 2 ≤ e := by
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hf : (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
    have hh := Stirling.le_log_factorial_stirling hm
    linarith
  apply (Real.log_le_log_iff (by positivity : 0 < (b ^ m / (m.factorial : ℝ)) ^ 2) he).mp
  rw [Real.log_pow, Real.log_div (pow_ne_zero _ hb.ne') (by positivity), Real.log_pow]
  push_cast
  linarith only [h, hf]

/-- Every coefficient strictly above one half gives an eventual integer cutoff.
The quantifier in L also covers error budgets on arbitrary cofinal schedules. -/
theorem eventually_ceil_factorial_budget {a b : ℝ} (ha : 1 / 2 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in Filter.atTop,
      let m := ⌈a * L / Real.log L⌉₊
      0 < m ∧ (b ^ m / (m.factorial : ℝ)) ^ 2 ≤ Real.exp (-L) := by
  let u := 1 / (2 * a)
  let d := (1 - u) / 2
  have hap : 0 < a := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : u < 1 := by
    dsimp [u]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hd : 0 < d := by dsimp [d]; linarith
  have little := Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound hd)
  have large := Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop ((1 + Real.log b - Real.log a) / d))
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), little, large] with L hL hl hc
  let m := ⌈a * L / Real.log L⌉₊
  have hLp : 0 < L := zero_lt_one.trans hL
  have hlp : 0 < Real.log L := Real.log_pos hL
  have hm : a * L / Real.log L ≤ (m : ℝ) := Nat.le_ceil _
  have hpos := div_pos (mul_pos hap hLp) hlp
  have hn : (0 : ℝ) < m := hpos.trans_le hm
  have hn' : 0 < m := Nat.cast_pos.mp hn
  have ht : Real.log (Real.log L) ≤ d * Real.log L := by
    apply (le_abs_self _).trans
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hlp] using hl
  have hc' := (div_le_iff₀ hd).mp hc
  have hm' := Real.log_le_log hpos hm
  rw [Real.log_div (mul_ne_zero hap.ne' hLp.ne') hlp.ne', Real.log_mul hap.ne' hLp.ne'] at hm'
  have hcoef : u * Real.log L ≤ Real.log m - 1 - Real.log b := by
    dsimp only [d] at ht hc'
    linarith only [ht, hc', hm']
  refine ⟨hn', factorial_budget_of_log_test (Nat.ne_of_gt hn') hb (Real.exp_pos _) ?_⟩
  rw [Real.log_exp, neg_neg]
  calc
    L = 2 * (a * L / Real.log L) * (u * Real.log L) := by
      dsimp only [u]
      field_simp [hap.ne', hlp.ne'] <;> ring
    _ ≤ 2 * (m : ℝ) * (Real.log m - 1 - Real.log b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hcoef
        (mul_nonneg hu.le hlp.le) (by positivity)

/-- Coefficients strictly below one half cannot meet the unweighted Taylor
budget. This lower bound concerns the degree rule, not the operator error. -/
theorem eventually_small_degree_exceeds_budget {a b : ℝ}
    (ha : 0 < a) (ha' : a < 1 / 2) (hb : 0 < b) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ a * L / Real.log L →
      Real.exp (-L) < (b ^ m / (m.factorial : ℝ)) ^ 2 := by
  let d := 1 / (2 * a) - 1
  have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * a)).2 (by linarith))
  have hc := Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (-Real.log b / d))
  have hlarge := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop a)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hc, hlarge] with L hL hconst hlarge'
  intro m hm hcut
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLp : 0 < L := zero_lt_one.trans hL
  have hlp : 0 < Real.log L := Real.log_pos hL
  have hmL : (m : ℝ) ≤ L := hcut.trans ((div_le_iff₀ hlp).2
    ((mul_le_mul_of_nonneg_right hlarge' hLp.le).trans_eq (mul_comm _ _)))
  have hf : Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := calc
    _ ≤ Real.log ((m : ℝ) ^ m) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow m)
    _ = _ := Real.log_pow _ _
  have hx : Real.log m - Real.log b < (1 + d) * Real.log L := by
    linarith only [Real.log_le_log hp hmL, (div_lt_iff₀ hd).mp hconst]
  have hprod : (m : ℝ) * (Real.log m - Real.log b) < L / 2 := calc
    _ < (m : ℝ) * ((1 + d) * Real.log L) := mul_lt_mul_of_pos_left hx hp
    _ ≤ (a * L / Real.log L) * ((1 + d) * Real.log L) :=
      mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by dsimp only [d]; field_simp [ha.ne', hlp.ne'] <;> ring
  apply (Real.log_lt_log_iff (Real.exp_pos _)
    (by positivity : 0 < (b ^ m / (m.factorial : ℝ)) ^ 2)).mp
  rw [Real.log_exp, Real.log_pow, Real.log_div (pow_ne_zero _ hb.ne') (by positivity), Real.log_pow]
  push_cast
  linarith only [hf, hprod]

end RiemannResearch.Analysis.PlaneWave
