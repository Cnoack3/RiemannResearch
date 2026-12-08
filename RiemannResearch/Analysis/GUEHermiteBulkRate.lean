import RiemannResearch.Analysis.GUEHermitePalmGap
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic

/-!
# A rate for the centered Hermite bulk kernel

The normalization and target come from GUEHermitePalmGap. The ladder proof is the probabilists'
Hermite recurrence (DLMF 12.7.2, 18.9), with the confluent Christoffel–Darboux
identity (DLMF 18.2.12–13). The phase comparison gives an explicit constant
for the compact-window limit in Kemp, Random Matrix Theory, Proposition 17.5.
-/

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology ComplexConjugate

namespace RiemannResearch.Analysis.GUEHermite.PalmGap

open RiemannResearch.Analysis.OrdinateLagPhase

private def H (k : ℕ) : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)
private def gauss (x : ℝ) := Real.exp (-(1/4 : ℝ) * x^2)
private def massRoot (k : ℕ) := Real.sqrt ((k.factorial : ℝ) * Real.sqrt (Real.pi / (1/2)))
private def micro (n : ℕ) := Real.pi / Real.sqrt n
private def perturb (n : ℕ) := (micro n)^2 / 2

private theorem mode_formula (k : ℕ) (x : ℝ) :
    mode k x = (H k).eval x * gauss x / massRoot k := rfl

private theorem massRoot_pos (k : ℕ) : 0 < massRoot k := by
  unfold massRoot
  positivity

private theorem massRoot_succ (k : ℕ) :
    massRoot (k+1) = Real.sqrt (k+1 : ℕ) * massRoot k := by
  unfold massRoot
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]

private theorem H_succ (k : ℕ) : H (k+1) = X * H k - (H k).derivative := by
  simp [H, Polynomial.hermite_succ, Polynomial.derivative_map]

private theorem H_succ_deriv (k : ℕ) :
    (H (k+1)).derivative = C ((k+1 : ℕ) : ℝ) * H k := by
  induction k with
  | zero => simp [H, Polynomial.hermite_one]
  | succ k ih =>
    calc
      _ = H (k+1) + X * (H (k+1)).derivative - ((H (k+1)).derivative).derivative := by
        rw [H_succ (k+1)]
        simp [Polynomial.derivative_mul, add_comm]
      _ = H (k+1) + C ((k+1 : ℕ) : ℝ) * (X * H k - (H k).derivative) := by
        rw [ih]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          add_zero]
        ring
      _ = _ := by
        rw [← H_succ k]
        simp only [Nat.cast_succ, map_add, map_one]
        ring

private theorem gauss_deriv (x : ℝ) : HasDerivAt gauss (-(x/2) * gauss x) x := by
  convert! (((hasDerivAt_id x).pow 2).const_mul (-(1/4 : ℝ))).exp using 1 <;>
    dsimp [gauss] <;> ring

private theorem raw_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (mode k)
      (((H k).derivative.eval x * gauss x + (H k).eval x * (-(x/2) * gauss x)) /
        massRoot k) x := by
  exact (((H k).hasDerivAt x).mul (gauss_deriv x)).div_const (massRoot k)

private theorem ladder_up (k : ℕ) (x : ℝ) :
    HasDerivAt (mode k) (x/2 * mode k x - Real.sqrt (k+1 : ℕ) * mode (k+1) x) x := by
  convert raw_deriv k x using 1
  rw [mode_formula, mode_formula, massRoot_succ, H_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  field_simp [(massRoot_pos k).ne', show Real.sqrt (k+1 : ℕ) ≠ 0 by positivity] <;> ring

private theorem ladder_down (k : ℕ) (x : ℝ) :
    HasDerivAt (mode (k+1))
      (Real.sqrt (k+1 : ℕ) * mode k x - x/2 * mode (k+1) x) x := by
  convert raw_deriv (k+1) x using 1
  simp only [mode_formula, H_succ_deriv, Polynomial.eval_mul, Polynomial.eval_C, massRoot_succ]
  have hcoef : ((k+1 : ℕ) : ℝ) * (H k).eval x =
      Real.sqrt (k+1 : ℕ)^2 * (H k).eval x := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hcoef]
  field_simp [(massRoot_pos k).ne', show Real.sqrt (k+1 : ℕ) ≠ 0 by positivity] <;> ring

/-- The oscillator equation follows by one more differentiation of the ladder. -/
theorem mode_second_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (mode k)) (-((k : ℝ) + 1/2 - x^2/4) * mode k x) x := by
  have he : deriv (mode k) = fun t => t/2 * mode k t - Real.sqrt (k+1 : ℕ) * mode (k+1) t :=
    funext fun t => (ladder_up k t).deriv
  rw [he]
  convert! (((hasDerivAt_id x).div_const 2).mul (ladder_up k x)).sub
    ((ladder_down k x).const_mul (Real.sqrt (k+1 : ℕ))) using 1
  dsimp
  have hb := Real.sq_sqrt (Nat.cast_nonneg (k+1))
  push_cast at hb ⊢
  nlinarith only [congrArg (fun q : ℝ => q * mode k x) hb]

private theorem mode_rec (k : ℕ) (x : ℝ) :
    x * mode (k+1) x = Real.sqrt (k+2 : ℕ) * mode (k+2) x +
      Real.sqrt (k+1 : ℕ) * mode k x := by
  have h := (ladder_up (k+1) x).unique (ladder_down k x)
  linarith

private theorem mode_one (x : ℝ) : mode 1 x = x * mode 0 x := by
  simp [mode_formula, H, Polynomial.hermite_one, massRoot] <;> ring

private theorem unscaled_cd (k : ℕ) (x y : ℝ) :
    (x-y) * (∑ j ∈ Finset.range (k+1), mode j x * mode j y) =
      Real.sqrt (k+1 : ℕ) * (mode (k+1) x * mode k y - mode k x * mode (k+1) y) := by
  induction k with
  | zero => simp [mode_one] <;> ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    linear_combination mode (k+1) y * (mode_rec k x) - mode (k+1) x * (mode_rec k y)

private theorem micro_pos {n : ℕ} (hn : 0 < n) : 0 < micro n := by
  unfold micro
  positivity

private theorem micro_frequency {n : ℕ} (hn : 0 < n) :
    micro n * Real.sqrt n = Real.pi := by
  unfold micro
  exact div_mul_cancel₀ _ (by positivity)

private theorem perturb_mass {n : ℕ} (hn : 0 < n) :
    perturb n * n = Real.pi^2/2 := by
  unfold perturb micro
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [show (n : ℝ) ≠ 0 by positivity]

private theorem perturb_nonneg (n : ℕ) : 0 ≤ perturb n := by
  unfold perturb
  positivity

private def pair (n : ℕ) (x : ℝ) : ℂ :=
  (mode n (micro n * x) : ℂ) + Complex.I * (mode (n-1) (micro n * x) : ℂ)

private theorem pair_deriv {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (pair n)
      (-(Complex.I * (Real.pi : ℂ)) * pair n x - (perturb n * x : ℝ) * conj (pair n x)) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := micro (k+1)
  have ha := (hasDerivAt_id x).const_mul a
  have h := ((ladder_down k (a*x)).comp x ha).ofReal_comp.add
    (((ladder_up k (a*x)).comp x ha).ofReal_comp.const_mul Complex.I)
  have hp : a * Real.sqrt (k+1 : ℕ) = Real.pi := micro_frequency (Nat.succ_pos k)
  convert! h using 1
  apply Complex.ext <;>
    simp only [pair, perturb, ← hp, a, Nat.succ_sub_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, mul_one, one_mul, mul_zero, zero_mul, sub_zero,
      zero_add, add_zero] <;> ring

private theorem bulk_scale (n : ℕ) (hn : 0 < n) (u v : ℝ) :
    bulkKernel n u v =
      micro n * ∑ j ∈ Finset.range n, mode j (micro n*u) * mode j (micro n*v) := by
  rw [bulkKernel_eq_hermiteKernel]
  change (∑ j ∈ Finset.range n, scaledMode (micro n) j u * scaledMode (micro n) j v) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledMode
  linear_combination mode j (micro n*u) * mode j (micro n*v) * Real.sq_sqrt (micro_pos hn).le

private theorem bulk_cd {n : ℕ} (hn : 0 < n) (u v : ℝ) :
    (u-v) * bulkKernel n u v = -Real.sqrt n * (pair n u * conj (pair n v)).im := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [bulk_scale _ (Nat.succ_pos k)]
  simp only [pair, Nat.succ_sub_one, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination unscaled_cd k (micro (k+1)*u) (micro (k+1)*v)

private theorem bulk_diff (n : ℕ) (u v : ℝ) :
    DifferentiableAt ℝ (fun t => bulkKernel n t v) u := by
  simp only [bulkKernel, feature, scaledMode, mode_formula, gauss]
  fun_prop

private theorem bulk_confluent {n : ℕ} (hn : 0 < n) (v : ℝ) :
    bulkKernel n v v = Real.pi * Real.sqrt n * ‖pair n v‖^2 +
      Real.sqrt n * perturb n * v * ((conj (pair n v))^2).im := by
  let z := pair n v
  have hL := ((hasDerivAt_id v).sub_const v).mul (bulk_diff n v v).hasDerivAt
  have hZ := (pair_deriv hn v).mul_const (conj z)
  have hR := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v hZ).const_mul (-Real.sqrt n)
  have hfun : (fun t => (t-v)*bulkKernel n t v) =
      fun t => -Real.sqrt n * (pair n t * conj z).im := funext fun t => bulk_cd hn t v
  change HasDerivAt (fun t => (t-v)*bulkKernel n t v) _ v at hL
  rw [hfun] at hL
  have he := hL.unique hR
  have hmul : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change bulkKernel n v v = Real.pi * Real.sqrt n * ‖z‖^2 +
    Real.sqrt n * perturb n * v * ((conj z)^2).im
  have hex : (-(Complex.I * (Real.pi : ℂ)) * z - (perturb n*v : ℝ) * conj z) * conj z =
      -Complex.I * (Real.pi : ℂ) * ((‖z‖^2 : ℝ) : ℂ) - (perturb n*v : ℝ) * (conj z)^2 := by
    rw [← hmul]
    ring
  change 1 * bulkKernel n v v + (v-v) * _ =
    -Real.sqrt n * ((-(Complex.I * (Real.pi : ℂ)) * z -
      (perturb n*v : ℝ) * conj z) * conj z).im at he
  rw [hex] at he
  simp only [sub_self, zero_mul, one_mul, add_zero, Complex.sub_im, Complex.mul_im,
    Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_zero] at he
  linear_combination he

private def originFactor (n : ℕ) := Real.pi * Real.sqrt n * ‖pair n 0‖^2
private def evenMass (m : ℕ) := Real.sqrt (Real.pi / (1/2)) * mode (2*m) 0 ^ 2

private theorem mode_odd_zero (m : ℕ) : mode (2*m+1) 0 = 0 := by
  have ho := Polynomial.coeff_hermite_of_odd_add (n := 2*m+1) (k := 0) ⟨m, by omega⟩
  rw [mode_formula, ← Polynomial.coeff_zero_eq_eval_zero, H, Polynomial.coeff_map, ho]
  simp

/-- Signed even initial value and both oscillator initial derivatives. -/
theorem hermite_origin_data (m : ℕ) :
    mode (2*m) 0 = (-1:ℝ)^m * (Nat.doubleFactorial (2*m-1) : ℝ) /
        Real.sqrt (((2*m).factorial : ℝ) * Real.sqrt (Real.pi / (1/2))) ∧
    mode (2*m+1) 0 = 0 ∧ deriv (mode (2*m)) 0 = 0 ∧
    deriv (mode (2*m+1)) 0 = Real.sqrt (2*m+1 : ℕ) * mode (2*m) 0 := by
  have h0 : (Polynomial.hermite (2*m)).coeff 0 =
      (-1:ℤ)^m * (Nat.doubleFactorial (2*m-1) : ℤ) := by
    simpa using Polynomial.coeff_hermite_explicit m 0
  refine ⟨?_, mode_odd_zero m, ?_, ?_⟩
  · rw [mode_formula, ← Polynomial.coeff_zero_eq_eval_zero, H, Polynomial.coeff_map, h0]
    simp [gauss, massRoot]
  · rw [(ladder_up (2*m) 0).deriv, mode_odd_zero]
    ring
  · rw [(ladder_down (2*m) 0).deriv]
    ring

private theorem evenMass_zero : evenMass 0 = 1 := by
  let d := Real.sqrt (Real.pi / (1/2))
  have hd : 0 < d := by dsimp [d]; positivity
  change d * (mode 0 0)^2 = 1
  have hm : mode 0 0 = 1/Real.sqrt d := by simp [mode_formula, H, massRoot, gauss, d]
  rw [hm, div_pow, Real.sq_sqrt hd.le]
  field_simp [hd.ne']

private theorem evenMass_succ (m : ℕ) :
    evenMass (m+1) = evenMass m * ((2*(m:ℝ)+1)/(2*m+2)) := by
  have h := mode_rec (2*m) 0
  rw [zero_mul] at h
  have he : Real.sqrt (2*m+2 : ℕ) * mode (2*m+2) 0 =
      -(Real.sqrt (2*m+1 : ℕ) * mode (2*m) 0) := by linarith
  have hsq := congrArg (fun r : ℝ => r^2) he
  simp only [neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  push_cast at hsq
  have hfrac : mode (2*m+2) 0 ^ 2 =
      mode (2*m) 0 ^ 2 * ((2*(m:ℝ)+1)/(2*m+2)) := by
    rw [← mul_div_assoc, eq_div_iff (show 2*(m:ℝ)+2 ≠ 0 by positivity)]
    linear_combination hsq
  unfold evenMass
  rw [show 2*(m+1) = 2*m+2 by ring, hfrac]
  ring

private theorem wallis_mass (m : ℕ) :
    (evenMass m)^2 * ((2*(m:ℝ)+1) * Real.Wallis.W m) = 1 := by
  induction m with
  | zero => simp [evenMass_zero, Real.Wallis.W]
  | succ m ih =>
    rw [evenMass_succ, Real.Wallis.W_succ]
    push_cast
    calc
      _ = (evenMass m)^2 * ((2*(m:ℝ)+1) * Real.Wallis.W m) := by
        field_simp [show 2*(m:ℝ)+1 ≠ 0 by positivity, show 2*(m:ℝ)+2 ≠ 0 by positivity,
          show 2*(m:ℝ)+3 ≠ 0 by positivity]
        ring
      _ = 1 := ih

private theorem center_mass {n : ℕ} (hn : 0 < n) :
    Real.sqrt (Real.pi / (1/2)) * ‖pair n 0‖^2 = evenMass (n/2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pair, mul_zero, Nat.succ_sub_one, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, add_zero, zero_add, sub_zero]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show (2*m+1)/2 = m by omega]
    simp [evenMass, mode_odd_zero, pow_two]
  · rw [show (2*m+1+1)/2 = m+1 by omega]
    simp [evenMass, mode_odd_zero, show 2*(m+1) = 2*m+1+1 by omega, pow_two]

private theorem origin_factor_error {n : ℕ} (hn : 0 < n) : |originFactor n - 1| ≤ 1/(n:ℝ) := by
  let m := n/2
  let d : ℝ := 2*(m:ℝ)+1
  let r := originFactor n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hnd : (n:ℝ) ≤ d := by
    dsimp [d, m]
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hdn : d ≤ (n:ℝ)+1 := by
    dsimp [d, m]
    exact_mod_cast (show 2*(n/2)+1 ≤ n+1 by omega)
  have hr : 0 ≤ r := by dsimp [r, originFactor]; positivity
  have hw : r^2 * (d * Real.Wallis.W m) = (n:ℝ) * (Real.pi/2) := by
    let b := Real.sqrt (Real.pi / (1/2))
    have hb : b^2 = 2*Real.pi := by
      dsimp [b]; rw [Real.sq_sqrt (by positivity)]; ring
    calc
      _ = ((n:ℝ)*(Real.pi/2)) * ((b*‖pair n 0‖^2)^2 * (d * Real.Wallis.W m)) := by
        dsimp [r, originFactor]
        rw [mul_pow b, hb]
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      _ = _ := by rw [show b*‖pair n 0‖^2 = evenMass m from center_mass hn, wallis_mass, mul_one]
  have lower : (n:ℝ) ≤ r^2*d := by
    apply (mul_le_mul_iff_left₀ Real.pi_div_two_pos).mp
    calc
      _ = r^2 * (d * Real.Wallis.W m) := hw.symm
      _ ≤ r^2 * (d * (Real.pi/2)) := by
        gcongr
        exact Real.Wallis.W_le m
      _ = _ := by ring
  have upper : r^2*d^2 ≤ (n:ℝ)*(d+1) := by
    have hb : d*(Real.pi/2) ≤ Real.Wallis.W m * (d+1) := by
      have h : d/(d+1)*(Real.pi/2) ≤ Real.Wallis.W m := by
        rw [show d+1 = 2*(m:ℝ)+2 by dsimp [d]; ring]
        exact Real.Wallis.le_W m
      calc
        _ = (d/(d+1)*(Real.pi/2))*(d+1) := by field_simp [show d+1 ≠ 0 by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    apply (mul_le_mul_iff_left₀ Real.pi_div_two_pos).mp
    calc
      _ = (r^2*d)*(d*(Real.pi/2)) := by ring
      _ ≤ (r^2*d)*(Real.Wallis.W m*(d+1)) := by gcongr
      _ = (r^2*(d*Real.Wallis.W m))*(d+1) := by ring
      _ = _ := by rw [hw]; ring
  have lo' : (n:ℝ) ≤ r^2*((n:ℝ)+1) := lower.trans (by gcongr)
  have hi' : r^2*d ≤ d+1 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    calc
      _ = r^2*d^2 := by ring
      _ ≤ (n:ℝ)*(d+1) := upper
      _ ≤ d*(d+1) := mul_le_mul_of_nonneg_right hnd (by positivity)
      _ = _ := mul_comm _ _
  have hsq : |r^2-1| ≤ 1/(n:ℝ) := by
    rw [le_div_iff₀ hn']
    rcases le_total (r^2) 1 with h | h
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hnd (sub_nonneg.mpr h)]
  change |r-1| ≤ _
  calc
    _ ≤ |r-1| * |r+1| := le_mul_of_one_le_right (abs_nonneg _) (by
      rw [abs_of_nonneg (by linarith : 0 ≤ r+1)]
      linarith)
    _ = |r^2-1| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := hsq

private def rotating (n : ℕ) (t : ℝ) : ℂ := phase Real.pi t * pair n t

private theorem phase_deriv (b x : ℝ) :
    HasDerivAt (phase b) ((Complex.I * (b : ℂ)) * phase b x) x := by
  convert! ((((hasDerivAt_id x).const_mul b).ofReal_comp.const_mul Complex.I).cexp) using 1
  dsimp [phase]
  push_cast
  ring

private theorem rotating_deriv {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (rotating n)
      (-(perturb n*x : ℝ) * (phase Real.pi x * conj (pair n x))) x := by
  convert! (phase_deriv Real.pi x).mul (pair_deriv hn x) using 1
  push_cast
  ring

private theorem rotating_norm (n : ℕ) (t : ℝ) : ‖rotating n t‖ = ‖pair n t‖ := by
  simp [rotating]

private theorem phase_shift (x y : ℝ) :
    phase Real.pi x * phase (-Real.pi) (x-y) = phase Real.pi y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_im (b t : ℝ) : (phase b t).im = Real.sin (b*t) := by
  unfold phase
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]

private theorem wave_bounds {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hsize : perturb n * s ^ 2 ≤ 1 / 2) :
    (∀ v ∈ Icc 0 s, ‖pair n v‖ ≤ 2*‖pair n 0‖) ∧
    (∀ u ∈ Icc 0 s, ∀ v ∈ Icc 0 s,
      ‖pair n u - phase (-Real.pi) (u-v) * pair n v‖ ≤
        (2*perturb n*s*‖pair n 0‖)*|u-v|) ∧
    (∀ v ∈ Icc 0 s, |‖pair n v‖^2 - ‖pair n 0‖^2| ≤
      6*perturb n*s^2*‖pair n 0‖^2) := by
  let c := ‖pair n 0‖
  let p := perturb n
  have hp : 0 ≤ p := perturb_nonneg n
  have hc : 0 ≤ c := norm_nonneg _
  have hz : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hcont : Continuous (rotating n) := continuous_iff_continuousAt.mpr
    (fun t => (rotating_deriv hn t).continuousAt)
  obtain ⟨t, ht, hmax⟩ : ∃ t ∈ Icc 0 s, ∀ x ∈ Icc 0 s, ‖rotating n x‖ ≤ ‖rotating n t‖ :=
    isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ hcont.norm.continuousOn
  let M := ‖rotating n t‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound (u : ℝ) (hu : u ∈ Icc 0 s) (v : ℝ) (hv : v ∈ Icc 0 s) :
      ‖rotating n u - rotating n v‖ ≤ p*s*M*|u-v| := by
    rw [← Real.norm_eq_abs]
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (rotating_deriv hn x).hasDerivWithinAt) _ (convex_Icc 0 s) hv hu
    intro x hx
    simp only [norm_mul, norm_phase, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj, abs_of_nonneg (perturb_nonneg n), abs_of_nonneg hx.1]
    have hxM : ‖pair n x‖ ≤ M := by simpa only [rotating_norm, M] using hmax x hx
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hp) hxM (norm_nonneg _) (mul_nonneg hp hs)
  have ht0 := hbound t ht 0 hz
  rw [sub_zero, abs_of_nonneg ht.1] at ht0
  have ht1 : M ≤ p*s*M*s+c := calc
    M ≤ ‖rotating n t - rotating n 0‖ + ‖rotating n 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (ht0.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
      (rotating_norm n 0).le
  have hM2 : M ≤ 2*c := by
    have h := mul_le_mul_of_nonneg_right hsize hM
    dsimp only [p] at ht1
    nlinarith only [h, ht1]
  have hnorm (x : ℝ) (hx : x ∈ Icc 0 s) : ‖pair n x‖ ≤ 2*c := by
    rw [← rotating_norm]
    exact (hmax x hx).trans hM2
  have hlip (u : ℝ) (hu : u ∈ Icc 0 s) (v : ℝ) (hv : v ∈ Icc 0 s) :
      ‖rotating n u - rotating n v‖ ≤ 2*p*s*c*|u-v| := calc
    _ ≤ _ := hbound u hu v hv
    _ ≤ (p*s*(2*c))*|u-v| := by gcongr
    _ = _ := by ring
  refine ⟨hnorm, ?_, ?_⟩
  · intro u hu v hv
    have he : phase Real.pi u * (pair n u - phase (-Real.pi) (u-v) * pair n v) =
        rotating n u - rotating n v := by
      unfold rotating
      rw [mul_sub, ← mul_assoc (phase Real.pi u) (phase (-Real.pi) (u-v)), phase_shift]
    have hnrm := congrArg norm he
    simp only [norm_mul, norm_phase, one_mul] at hnrm
    rw [hnrm]
    exact hlip u hu v hv
  · intro v hv
    have hb := hlip v hv 0 hz
    simp only [sub_zero, abs_of_nonneg hv.1] at hb
    have hdist : |‖pair n v‖-c| ≤ 2*p*s^2*c := calc
      _ ≤ ‖rotating n v-rotating n 0‖ := by
        simpa only [c, rotating_norm] using abs_norm_sub_norm_le (rotating n v) (rotating n 0)
      _ ≤ 2*p*s*c*v := hb
      _ ≤ 2*p*s*c*s := mul_le_mul_of_nonneg_left hv.2 (by positivity)
      _ = _ := by ring
    have hsum : |‖pair n v‖+c| ≤ 3*c := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) hc)]
      linarith [hnorm v hv]
    change |‖pair n v‖^2-c^2| ≤ 6*p*s^2*c^2
    rw [show ‖pair n v‖^2-c^2 = (‖pair n v‖-c)*(‖pair n v‖+c) by ring, abs_mul]
    exact (mul_le_mul hdist hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem sinc_times (x : ℝ) :
    Real.pi*x * Real.sinc (Real.pi*x) = Real.sin (Real.pi*x) := by
  by_cases h : Real.pi*x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h, mul_comm (Real.pi*x), div_mul_cancel₀ _ h]

private theorem local_amplitude_error {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hsize : perturb n * s ^ 2 ≤ 1 / 2) {u v : ℝ} (hu : u ∈ Icc 0 s) (hv : v ∈ Icc 0 s) :
    |bulkKernel n u v - Real.pi * Real.sqrt n * ‖pair n v‖^2 *
        Real.sinc (Real.pi*(u-v))| ≤ 4 * Real.sqrt n * perturb n*s*‖pair n 0‖^2 := by
  obtain ⟨hnorm, hlip, _⟩ := wave_bounds hn hs hsize
  let c := ‖pair n 0‖
  let t := u-v
  let z := pair n v
  let p := perturb n
  have hp : 0 ≤ p := perturb_nonneg n
  have hc : 0 ≤ c := norm_nonneg _
  have hzn : ‖z‖ ≤ 2*c := hnorm v hv
  by_cases huv : u = v
  · subst u
    rw [bulk_confluent hn v]
    simp only [sub_self, mul_zero, Real.sinc_zero, mul_one, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp) hv.1)]
    calc
      _ ≤ (Real.sqrt n*perturb n*v) * ‖(conj (pair n v))^2‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp) hv.1)
      _ = (Real.sqrt n*p*v) * ‖z‖^2 := by simp [p, z, norm_pow]
      _ ≤ (Real.sqrt n*p*s)*(2*c)^2 := by
        gcongr
        exact hv.2
      _ = _ := by ring
  · have ht : t ≠ 0 := sub_ne_zero.mpr huv
    let e := pair n u - phase (-Real.pi) t * z
    have hE : ‖e‖ ≤ (2*p*s*c)*|t| := hlip u hu v hv
    have he : e * conj z = pair n u * conj z - phase (-Real.pi) t * ((‖z‖^2 : ℝ) : ℂ) := by
      dsimp only [e]
      rw [sub_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hei : (e * conj z).im = (pair n u * conj z).im + Real.sin (Real.pi*t)*‖z‖^2 := by
      have hi : (phase (-Real.pi) t * ((‖z‖^2 : ℝ) : ℂ)).im =
          -Real.sin (Real.pi*t) * ‖z‖^2 := by
        rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, phase_im, neg_mul, Real.sin_neg]
        ring
      rw [he, Complex.sub_im, hi]
      ring
    have hcd := bulk_cd hn u v
    change t*bulkKernel n u v = -Real.sqrt n*(pair n u*conj z).im at hcd
    have hdiff : t*(bulkKernel n u v - Real.pi*Real.sqrt n*‖z‖^2*Real.sinc (Real.pi*t)) =
        -Real.sqrt n * (e * conj z).im := by
      rw [hei]
      linear_combination hcd - Real.sqrt n * ‖z‖^2 * sinc_times t
    change |bulkKernel n u v - Real.pi*Real.sqrt n*‖z‖^2*Real.sinc (Real.pi*t)| ≤
      4*Real.sqrt n*p*s*c^2
    apply (mul_le_mul_iff_right₀ (abs_pos.mpr ht)).mp
    calc
      _ = |t * (bulkKernel n u v - Real.pi * Real.sqrt n * ‖z‖ ^ 2 * Real.sinc (Real.pi*t))| :=
        (abs_mul _ _).symm
      _ = Real.sqrt n * |(e * conj z).im| := by
        rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt n * ‖e*conj z‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Real.sqrt_nonneg _)
      _ = Real.sqrt n * (‖e‖ * ‖z‖) := by simp
      _ ≤ Real.sqrt n *((2*p*s*c*|t|)*(2*c)) := by gcongr
      _ = _ := by ring

/-- Explicit compact-window constant in the normalization of bulkKernel. -/
def bulkRateConstant (s : ℝ) : ℝ := 1 + 3*Real.pi*s + (9/2 : ℝ)*Real.pi^2*s^2

theorem bulkKernel_error_le {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hns : Real.pi ^ 2 * s ^ 2 ≤ (n : ℝ)) {u v : ℝ} (hu : u ∈ Icc 0 s) (hv : v ∈ Icc 0 s) :
    |bulkKernel n u v - Real.sinc (Real.pi*(u-v))| ≤ bulkRateConstant s / (n:ℝ) := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pp := perturb_mass hn0
  have hsize : perturb n*s^2 ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ hn').mp
    nlinarith only [congrArg (fun x : ℝ => x*s^2) pp, hns]
  let S := Real.sinc (Real.pi*(u-v))
  let r := originFactor n
  let b := Real.sqrt n * ‖pair n 0‖^2
  let p := perturb n
  have hr : r = Real.pi*b := by dsimp [r, originFactor, b]; ring
  have hp : 0 ≤ p := perturb_nonneg n
  have h1 : |r-1| ≤ 1/(n:ℝ) := origin_factor_error hn0
  have hr15 : r ≤ 3/2 := by
    have : 1/(n:ℝ) ≤ 1/2 := (div_le_div_iff₀ hn' (by norm_num : (0:ℝ)<2)).2 (by linarith)
    linarith [(abs_le.mp h1).2]
  have hmain := local_amplitude_error hn0 hs hsize hu hv
  have hamp := (wave_bounds hn0 hs hsize).2.2 v hv
  have hS : |S| ≤ 1 := Real.abs_sinc_le_one _
  have he : bulkKernel n u v - S =
      (bulkKernel n u v - Real.pi*Real.sqrt n*‖pair n v‖^2*S) +
      ((Real.pi*Real.sqrt n*(‖pair n v‖^2-‖pair n 0‖^2))*S + (r-1)*S) := by
    dsimp [r, originFactor]; ring
  change |bulkKernel n u v-S| ≤ _
  rw [he]
  calc
    _ ≤ |bulkKernel n u v - Real.pi*Real.sqrt n*‖pair n v‖^2*S| +
        (|(Real.pi*Real.sqrt n*(‖pair n v‖^2-‖pair n 0‖^2))*S| + |(r-1)*S|) := by
          exact (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))
    _ ≤ 4*Real.sqrt n*p*s*‖pair n 0‖^2 +
        ((Real.pi*Real.sqrt n*(6*p*s^2*‖pair n 0‖^2))*1 + (1/(n:ℝ))*1) := by
          simp only [abs_mul, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Real.sqrt_nonneg n)]
          gcongr
    _ = r * (4*s/Real.pi + 6*s^2) * p + 1/(n:ℝ) := by
          dsimp [r, originFactor]
          field_simp [Real.pi_ne_zero]
          ring
    _ ≤ (3/2 : ℝ) * (4*s/Real.pi + 6*s^2) * p + 1/(n:ℝ) := by gcongr
    _ = bulkRateConstant s/(n:ℝ) := by
          have hpp : p = (Real.pi^2/2)/(n:ℝ) := (eq_div_iff hn'.ne').2 pp
          rw [hpp]
          unfold bulkRateConstant
          field_simp [Real.pi_ne_zero, hn'.ne']
          ring

/-- The classical model-side premise, including both endpoints of the square. -/
theorem bulkLimitOn_hermite (s : ℝ) : BulkLimitOn s := by
  rw [BulkLimitOn, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => bulkRateConstant s/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.pi^2*s^2)),
    hlim.eventually (gt_mem_nhds hε)] with n hn hnR he
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have h := bulkKernel_error_le hn (hu.1.trans hu.2) hnR hu hv
  simpa only [Real.dist_eq, abs_sub_comm] using h.trans_lt he

theorem windowDet_tendsto_hermite {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (1-windowGram n s).det) atTop
      (𝓝 (PrimeCountingWindow.palmTwoGapVoid 0 s : ℂ)) :=
  windowDet_tendsto_sinePalm hs (bulkLimitOn_hermite s)

open MeasureTheory ThreePrimeFirstGap AriasRodgersSpacing SinePalmGapBlockSieve
open SinePalmFirstGapContour

theorem iterated_windowDetIntegral_hermite {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) (ξ : ℝ) :
    Tendsto (fun R : ℝ => limUnder atTop (fun n => windowDetIntegral n ξ R)) atTop
      (𝓝 (charFun (firstPalmLaw P : Measure ℝ) ξ)) :=
  iterated_windowDetIntegral hP (fun R _ => bulkLimitOn_hermite R) ξ

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.bulkKernel_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkKernel_error_le

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.bulkLimitOn_hermite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkLimitOn_hermite

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.windowDet_tendsto_hermite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowDet_tendsto_hermite

end RiemannResearch.Analysis.GUEHermite.PalmGap
