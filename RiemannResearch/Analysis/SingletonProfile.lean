import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A compact-frequency test above the unit triangular overlap

Use the even profile g(2u) on |u| ≤ 1/2 in the Fourier convention
exp(-2πiux). The physical test is the squared transform. The pointwise
certificate uses exact integration of a Taylor polynomial, followed by
two polynomial inequalities. No sample mesh enters the proof.

Source of the test framework: Montgomery's formula as recorded in
Carneiro, Chandee, Littmann and Milinovich, arXiv:1406.5462, equation (1.5).
The polynomial and the rational majorization certificate are local.
-/
noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.SingletonOverlap
set_option maxHeartbeats 1800000

def profile (t : ℝ) : ℝ :=
  1527130277/1050000000 + (-7/4)*t^2 + (7275463/10000000)*t^4 + (-1161/10000)*t^6

def amplitude (z : ℝ) : ℝ := ∫ t in (0:ℝ)..1, profile t * Real.cos (z*t)
def test (x : ℝ) : ℝ := amplitude (Real.pi * |x|) ^ 2

private theorem profile_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ profile t := by
  have h : 0 ≤ 1 - t^2 := sub_nonneg.mpr (by nlinarith [ht.1, ht.2])
  unfold profile
  nlinarith only [h, mul_nonneg (sq_nonneg t) h, mul_nonneg (by positivity : 0 ≤ t^4) h]

private theorem primitive_nonneg {f g : ℝ → ℝ} (hd : Differentiable ℝ f)
    (h0 : f 0 = 0) (hD : ∀ x, deriv f x = g x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
      (fun x hx => (hD x).symm ▸ hg x (interior_subset hx))
  intro x hx
  simpa only [h0] using hm (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx

private theorem lower3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3) := by
  intro x hx
  linarith only [Real.sin_ge_sub_cube hx]

private theorem lower4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4) - Real.cos x := by
  apply primitive_nonneg (g := fun x : ℝ => Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3))
    (by fun_prop) (by norm_num) _ lower3
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5) - Real.sin x := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4) - Real.cos x)
    (by fun_prop) (by norm_num) _ lower4
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6) := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5) - Real.sin x)
    (by fun_prop) (by norm_num) _ lower5
  intro x
  simp (disch := fun_prop)
  ring

theorem lower7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7) := by
  apply primitive_nonneg (g := fun x : ℝ => Real.cos x - ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6))
    (by fun_prop) (by norm_num) _ lower6
  intro x
  simp (disch := fun_prop)
  ring

theorem lower8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8) - Real.cos x := by
  apply primitive_nonneg (g := fun x : ℝ => Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7))
    (by fun_prop) (by norm_num) _ lower7
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9) - Real.sin x := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8) - Real.cos x)
    (by fun_prop) (by norm_num) _ lower8
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8 + (-1 / 3628800) * x^10) := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9) - Real.sin x)
    (by fun_prop) (by norm_num) _ lower9
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9 + (-1 / 39916800) * x^11) := by
  apply primitive_nonneg (g := fun x : ℝ => Real.cos x - ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8 + (-1 / 3628800) * x^10))
    (by fun_prop) (by norm_num) _ lower10
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8 + (-1 / 3628800) * x^10 + (1 / 479001600) * x^12) - Real.cos x := by
  apply primitive_nonneg (g := fun x : ℝ => Real.sin x - ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9 + (-1 / 39916800) * x^11))
    (by fun_prop) (by norm_num) _ lower11
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9 + (-1 / 39916800) * x^11 + (1 / 6227020800) * x^13) - Real.sin x := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8 + (-1 / 3628800) * x^10 + (1 / 479001600) * x^12) - Real.cos x)
    (by fun_prop) (by norm_num) _ lower12
  intro x
  simp (disch := fun_prop)
  ring

private theorem lower14 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - ((1 / 1) * x^0 + (-1 / 2) * x^2 + (1 / 24) * x^4 + (-1 / 720) * x^6 + (1 / 40320) * x^8 + (-1 / 3628800) * x^10 + (1 / 479001600) * x^12 + (-1 / 87178291200) * x^14) := by
  apply primitive_nonneg (g := fun x : ℝ => ((1 / 1) * x^1 + (-1 / 6) * x^3 + (1 / 120) * x^5 + (-1 / 5040) * x^7 + (1 / 362880) * x^9 + (-1 / 39916800) * x^11 + (1 / 6227020800) * x^13) - Real.sin x)
    (by fun_prop) (by norm_num) _ lower13
  intro x
  simp (disch := fun_prop)
  ring

def moment (k : ℕ) := ∫ t in (0:ℝ)..1, profile t * t^k

private theorem moment_formula (k : ℕ) :
    moment k = 1527130277/1050000000 / (k + 1 : ℝ) + (-7/4) / (k + 3 : ℝ) +
      (7275463/10000000) / (k + 5 : ℝ) + (-1161/10000) / (k + 7 : ℝ) := by
  unfold moment profile
  simp only [add_mul, mul_assoc, ← pow_add]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  push_cast
  ring

private def poly (z : ℝ) : ℝ :=
  (1) * z^0 +
    (-88923889/787500000) * z^2 +
    (1203718151/259875000000) * z^4 +
    (-27802185091/283783500000000) * z^6 +
    (164810381/130977000000000) * z^8 +
    (-12532178761/1157836680000000000) * z^10 +
    (8789606711/131993381520000000000) * z^12 +
    (-17031359537/55437220238400000000000) * z^14

private theorem poly_le (z : ℝ) (hz : 0 ≤ z) : poly z ≤ amplitude z := by
  let B (t : ℝ) := (1) * z^0 * (profile t * t^0) +
    (-1/2) * z^2 * (profile t * t^2) +
    (1/24) * z^4 * (profile t * t^4) +
    (-1/720) * z^6 * (profile t * t^6) +
    (1/40320) * z^8 * (profile t * t^8) +
    (-1/3628800) * z^10 * (profile t * t^10) +
    (1/479001600) * z^12 * (profile t * t^12) +
    (-1/87178291200) * z^14 * (profile t * t^14)
  have eq : poly z = ∫ t in (0:ℝ)..1, B t := by
    unfold B
    have h (k : ℕ) : (∫ t in (0:ℝ)..1, profile t * t^k) =
        1527130277/1050000000 / (k + 1 : ℝ) + (-7/4) / (k + 3 : ℝ) +
        (7275463/10000000) / (k + 5 : ℝ) + (-1161/10000) / (k + 7 : ℝ) := moment_formula k
    simp (disch := (try unfold profile); apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, h]
    unfold poly
    push_cast
    ring
  rw [eq]
  unfold amplitude
  apply intervalIntegral.integral_mono_on zero_le_one
    (by unfold B profile; apply Continuous.intervalIntegrable; fun_prop)
    (by unfold profile; apply Continuous.intervalIntegrable; fun_prop)
  intro t ht
  unfold B
  have h := mul_nonneg (profile_pos ht) (lower14 (z*t) (mul_nonneg hz ht.1))
  linarith only [h]

private def Q (v : ℝ) : ℝ :=
  (1) * v^0 +
    (-55723403571/50000000000) * v^1 +
    (11279758629/25000000000) * v^2 +
    (-1177337667/12500000000) * v^3 +
    (238791301/20000000000) * v^4 +
    (-50681331/50000000000) * v^5 +
    (246193/4000000000) * v^6 +
    (-280251/100000000000) * v^7

private theorem Q_le_poly (x : ℝ) : Q (x^2) ≤ poly (Real.pi*x) := by
  have hl : 3.1415926535897932 < Real.pi := by linarith only [Real.pi_gt_d20]
  have hu : Real.pi < 3.1415926535897933 := by linarith only [Real.pi_lt_d20]
  have h1 : (-55723403571/50000000000 : ℝ) ≤ (-88923889/787500000) * Real.pi^2 := by
    linarith only [pow_le_pow_left₀ Real.pi_pos.le hu.le 2]
  have h2 : (11279758629/25000000000 : ℝ) ≤ (1203718151/259875000000) * Real.pi^4 := by
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3.1415926535897932) hl.le 4]
  have h3 : (-1177337667/12500000000 : ℝ) ≤ (-27802185091/283783500000000) * Real.pi^6 := by
    linarith only [pow_le_pow_left₀ Real.pi_pos.le hu.le 6]
  have h4 : (238791301/20000000000 : ℝ) ≤ (164810381/130977000000000) * Real.pi^8 := by
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3.1415926535897932) hl.le 8]
  have h5 : (-50681331/50000000000 : ℝ) ≤ (-12532178761/1157836680000000000) * Real.pi^10 := by
    linarith only [pow_le_pow_left₀ Real.pi_pos.le hu.le 10]
  have h6 : (246193/4000000000 : ℝ) ≤ (8789606711/131993381520000000000) * Real.pi^12 := by
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3.1415926535897932) hl.le 12]
  have h7 : (-280251/100000000000 : ℝ) ≤ (-17031359537/55437220238400000000000) * Real.pi^14 := by
    linarith only [pow_le_pow_left₀ Real.pi_pos.le hu.le 14]
  unfold Q poly
  linear_combination (x^2)^1 * h1 +
    (x^2)^2 * h2 +
    (x^2)^3 * h3 +
    (x^2)^4 * h4 +
    (x^2)^5 * h5 +
    (x^2)^6 * h6 +
    (x^2)^7 * h7


private theorem Q_small {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    1 - (223/200)*v ≤ Q v := by
  unfold Q
  linarith only [hv, sq_nonneg v, pow_nonneg hv 4, pow_nonneg hv 6,
    pow_le_pow_of_le_one hv hu (show 2 ≤ 3 by decide),
    pow_le_pow_of_le_one hv hu (show 4 ≤ 5 by decide),
    pow_le_pow_of_le_one hv hu (show 6 ≤ 7 by decide)]

private theorem Q_large {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    1065610483/1211900000 - (3906250000000/5794455518841)*v ≤ Q v := by
  let y := v-14631/25000
  have hy : |y| ≤ 1 := by rw [abs_le]; unfold y; constructor <;> linarith
  have hc (i : ℕ) (hi : 2 ≤ i) : y^i ≤ y^2 := by
    calc
      _ ≤ |y^i| := le_abs_self _
      _ = |y|^i := abs_pow _ _
      _ ≤ |y|^2 := pow_le_pow_of_le_one (abs_nonneg _) hy hi
      _ = y^2 := sq_abs _
  have he : Q v - (1065610483/1211900000 - (3906250000000/5794455518841)*v) =
    (9594743556248303687654501814689151290340815233/1178884993253784179687500000000000000000000000000000000) * y^0 +
    (181582162568425221374884033881173779388221003/141466199190454101562500000000000000000000000000000) * y^1 +
    (301204116588425421864156058697079/976562500000000000000000000000000) * y^2 +
    (-542761420231770637800967197/7812500000000000000000000000) * y^3 +
    (2896887140901376719613/312500000000000000000000) * y^4 +
    (-51103814433164631/62500000000000000000) * y^5 +
    (125168158333/2500000000000000) * y^6 +
    (-280251/100000000000) * y^7 := by
    unfold Q y
    ring
  rw [← sub_nonneg, he]
  linarith only [hc 3 (by decide), hc 5 (by decide), hc 7 (by decide),
    sq_nonneg y, pow_nonneg (sq_nonneg y) 2, pow_nonneg (sq_nonneg y) 3,
    sq_nonneg (y + 1/300000)]

private theorem small_square {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    1-x ≤ (1 - (223/200)*x^2)^2 := by
  have he : 0 ≤ 1-2*(223/200)*x+(223/200)^2*x^3 := by
    linarith only [hu, mul_nonneg (sq_nonneg (x-1/2)) (by linarith : 0 ≤ x+1)]
  linarith only [mul_nonneg hx he]

private theorem large_square {x : ℝ} (hx : 1/2 ≤ x) :
    1-x ≤ (1065610483/1211900000 - (3906250000000/5794455518841)*x^2)^2 := by
  let d : ℝ := 478129839/625000000
  have hu : 0 ≤ (x+d)^2 - 8*(12119/25000)^2*d := by
    unfold d
    nlinarith only [hx]
  have hs := mul_nonneg (sq_nonneg (x-d)) hu
  unfold d at hs
  linear_combination (3906250000000/5794455518841)^2 * hs

theorem triangle_majorized (x : ℝ) : max (1 - |x|) 0 ≤ test x := by
  have hx := abs_nonneg x
  have hp : 0 ≤ test x := sq_nonneg _
  refine max_le ?_ hp
  rcases le_total |x| 1 with hs | hs
  · have hu : |x|^2 ≤ 1 := by nlinarith
    have ha := (Q_le_poly |x|).trans (poly_le _ (mul_nonneg Real.pi_pos.le hx))
    unfold test
    rcases le_total |x| (1/2) with h | h
    · refine (small_square hx h).trans (pow_le_pow_left₀ ?_ ((Q_small (sq_nonneg _) hu).trans ha) 2)
      nlinarith
    · refine (large_square h).trans (pow_le_pow_left₀ ?_ ((Q_large (sq_nonneg _) hu).trans ha) 2)
      linarith
  · exact (sub_nonpos.mpr hs).trans hp


/-- For the even extension to [-1/2,1/2], the Montgomery functional is
∫ g² + ∫ t g(t) (∫₀ᵗ g). This primitive has value one at the right end. -/
def cumulative (t : ℝ) : ℝ := 1527130277/1050000000*t - 7/12*t^3 +
    7275463/50000000*t^5 - 1161/70000*t^7

theorem cumulative_exact (x : ℝ) : (∫ t in (0:ℝ)..x, profile t) = cumulative x := by
  unfold profile cumulative
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num
  <;> ring

theorem unit_mass : (∫ t in (0:ℝ)..1, profile t) = 1 := by
  rw [cumulative_exact]
  norm_num [cumulative]

def cost : ℝ := ∫ t in (0:ℝ)..1, profile t * (profile t + t * cumulative t)

theorem cost_exact : cost = 6921749112611412923 / 4926796875000000000 := by
  let B (t : ℝ) := (1527130277/1050000000) * (profile t * t^0) +
    (-7/4 + 1527130277/1050000000) * (profile t * t^2) +
    (7275463/10000000 - 7/12) * (profile t * t^4) +
    (-1161/10000 + 7275463/50000000) * (profile t * t^6) +
    (-1161/70000) * (profile t * t^8)
  have he : cost = ∫ t in (0:ℝ)..1, B t := by
    apply intervalIntegral.integral_congr
    intro t _
    unfold B cumulative profile
    ring
  rw [he]
  have h (k : ℕ) : (∫ t in (0:ℝ)..1, profile t * t^k) =
      1527130277/1050000000 / (k + 1 : ℝ) + (-7/4) / (k + 3 : ℝ) +
      (7275463/10000000) / (k + 5 : ℝ) + (-1161/10000) / (k + 7 : ℝ) := moment_formula k
  unfold B
  simp (disch := (try unfold profile); apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, h]
  norm_num

end RiemannResearch.Analysis.SingletonOverlap
