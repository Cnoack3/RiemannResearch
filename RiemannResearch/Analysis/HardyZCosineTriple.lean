import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Three frequencies for the cosine window

A signed cubic identity gives a uniform obstruction to three orthogonal
translates. There is no division by the distance to a resonant frequency.
-/
noncomputable section
open Real
namespace RiemannResearch.Analysis.CriticalSignDetector

private def axial (u v x : ℝ) := u * x * cos (x/2) + v * sin (x/2)
def transverse (u v x : ℝ) := u * x * sin (x/2) - v * cos (x/2)

private lemma norm_identity (u v x : ℝ) :
    axial u v x ^ 2 + transverse u v x ^ 2 = u^2 * x^2 + v^2 := by
  unfold axial transverse
  linear_combination (u^2*x^2 + v^2) * Real.sin_sq_add_cos_sq (x/2)

private theorem cubic_identity (u v x y : ℝ) :
    let A := axial u v
    let B := transverse u v
    (B x * A y + A x * B y) * A (x+y) - (A x * A y - B x * B y) * B (x+y) =
      -v * (u^2 * (x^2 + x*y + y^2) + v^2) := by
  let A := axial u v
  let B := transverse u v
  have e₁ : B x * A y + A x * B y =
      (u^2*x*y-v^2)*sin ((x+y)/2) - u*v*(x+y)*cos ((x+y)/2) := by
    dsimp [A, B, axial, transverse]
    rw [add_div, sin_add, cos_add]
    ring
  have e₂ : A x * A y - B x * B y =
      (u^2*x*y-v^2)*cos ((x+y)/2) + u*v*(x+y)*sin ((x+y)/2) := by
    dsimp [A, B, axial, transverse]
    rw [add_div, sin_add, cos_add]
    ring
  dsimp only
  rw [e₁, e₂]
  unfold axial transverse
  linear_combination (-v * (u^2 * (x^2 + x*y + y^2) + v^2)) *
    Real.sin_sq_add_cos_sq ((x+y)/2)

private lemma triple_bound {b : ℝ} (hb : |b| < 1 / 6) (r s : ℝ) :
    |b * r * s| ≤ (r^2 + s^2)/12 := by
  rw [abs_mul, abs_mul, mul_assoc]
  have h := mul_le_mul_of_nonneg_right hb.le (mul_nonneg (abs_nonneg r) (abs_nonneg s))
  nlinarith [sq_nonneg (|r|-|s|), sq_abs r, sq_abs s]

/-- At least one of the three Fourier numerators stays away from zero.
The variables may have either sign, and may coincide. -/
theorem transverse_triple (u v x y : ℝ) (hv : 1 / 2 ≤ v) :
    1 / 6 ≤ |transverse u v x| ∨ 1 / 6 ≤ |transverse u v y| ∨
      1 / 6 ≤ |transverse u v (x+y)| := by
  by_contra! h
  let A := axial u v
  let B := transverse u v
  let z := x+y
  let Q := u^2 * (x^2+x*y+y^2) + v^2
  have hQ : 0 ≤ u^2 * (x^2+x*y+y^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (x+y)])
  have hQ' : 0 ≤ Q := add_nonneg hQ (sq_nonneg _)
  have e : (B x * A y + A x * B y) * A z - (A x * A y - B x * B y) * B z = -v * Q :=
    cubic_identity u v x y
  have en : A x^2 + B x^2 + (A y^2 + B y^2) + (A z^2 + B z^2) = 2*Q + v^2 := by
    dsimp only [A,B,z,Q]
    rw [norm_identity, norm_identity, norm_identity]
    ring
  have p := (abs_le.mp (triple_bound h.1 (A y) (A z))).1
  have q := (abs_le.mp (triple_bound h.2.1 (A x) (A z))).1
  have r := (abs_le.mp (triple_bound h.2.2 (A x) (A y))).2
  have s := (abs_le.mp (triple_bound h.2.2 (B x) (B y))).1
  change |B x| < _ ∧ |B y| < _ ∧ |B z| < _ at h
  have hq : 4*Q + 2*v^2 < 12*(v*Q) + B x^2 + B y^2 + 2*B z^2 := by
    have hqv : v^2 ≤ Q := le_add_of_nonneg_left hQ
    have hvq := mul_le_mul_of_nonneg_right hv hQ'
    have hvp : 0 < v := by linarith
    have hnz : 0 < B x^2 + B y^2 + 2*B z^2 := by
      by_contra! hd
      have hx : B x = 0 := by nlinarith
      have hy : B y = 0 := by nlinarith
      have hz : B z = 0 := by nlinarith
      rw [hx,hy,hz] at e
      have : 0 < v*Q := mul_pos hvp (lt_of_lt_of_le (by positivity) hqv)
      linarith
    linarith
  change -((A y ^ 2 + A z ^ 2) / 12) ≤ B x * A y * A z at p
  change -((A x ^ 2 + A z ^ 2) / 12) ≤ B y * A x * A z at q
  change B z * A x * A y ≤ _ at r
  change -((B x ^ 2 + B y ^ 2) / 12) ≤ B z * B x * B y at s
  linarith only [e, en, p, q, r, s, hq]

private lemma product_bound {b x : ℝ} (h : 660 * |b| ≤ x^2+2) (r s : ℝ) :
    1320 * |b * r * s| ≤ (x^2+2) * (r^2+s^2) := by
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * |r| * |s| by positivity)
  have h₂ : 2 * |r| * |s| ≤ r^2+s^2 := by nlinarith [sq_nonneg (|r|-|s|),sq_abs r,sq_abs s]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x^2+2 by positivity)]

private lemma radial_bound {x y : ℝ} (hx : |x| ≤ 24) (hy : |y| ≤ 24) (hz : |x + y| ≤ 24) :
    x^2+x*y+y^2 ≤ 576 := by
  have h (t : ℝ) (ht : |t| ≤ 24) : t^2 ≤ 576 := by
    nlinarith [sq_abs t, abs_nonneg t]
  rcases le_total 0 (x*y) with hp | hp
  · nlinarith [h (x+y) hz]
  · rcases le_total |x| |y| with hxy | hxy
    · have := mul_le_mul_of_nonneg_left hxy (abs_nonneg x)
      rw [← sq,sq_abs,← abs_mul,abs_of_nonpos hp] at this
      linarith [h y hy]
    · have := mul_le_mul_of_nonneg_right hxy (abs_nonneg y)
      rw [← sq,sq_abs,← abs_mul,abs_of_nonpos hp] at this
      linarith [h x hx]

private theorem cubic_cost {u v x y : ℝ} (hu : 1 / 2 ≤ u ^ 2) (hv : v ^ 2 ≤ 2)
    (h : x ^ 2 + x * y + y ^ 2 ≤ 576) :
    let n := fun t : ℝ => u^2*t^2+v^2
    (x^2+2)*(n y+n (x+y)) + (y^2+2)*(n x+n (x+y)) + ((x+y)^2+2)*(n x+n y) ≤
      1168*(u^2*(x^2+x*y+y^2)+v^2) := by
  let S := x^2+x*y+y^2
  let Q := u^2*S+v^2
  have hs : 0 ≤ S := by unfold S; nlinarith [sq_nonneg (x+y)]
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hvu : v^2 ≤ 4*u^2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (show S ≤ 576 from h) hQ
  have h₂ := mul_le_mul_of_nonneg_right hvu hs
  dsimp only [S,Q] at h₁ h₂
  dsimp only
  linarith only [h₁,h₂,sq_nonneg v]

/-- The quadratic weights retain the three separate frequency factors.
Bounding each independently by the maximal frequency loses a factor. -/
theorem transverse_weighted {u v x y : ℝ} (hu : 1 / 2 ≤ u ^ 2) (hv : 89 / 100 ≤ v)
    (hv' : v ^ 2 ≤ 2) (hx : |x| ≤ 24) (hy : |y| ≤ 24) (hz : |x + y| ≤ 24) :
    (x^2+2) < 660 * |transverse u v x| ∨ (y^2+2) < 660 * |transverse u v y| ∨
      ((x+y)^2+2) < 660 * |transverse u v (x+y)| := by
  by_contra! h
  let A := axial u v
  let B := transverse u v
  let z := x+y
  let Q := u^2 * (x^2+x*y+y^2) + v^2
  have hQ : 0 < Q := add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (x+y)]))
    (sq_pos_of_pos (by linarith))
  have e : (B x * A y + A x * B y) * A z - (A x * A y - B x * B y) * B z = -v * Q :=
    cubic_identity u v x y
  let n (t : ℝ) := A t ^ 2 + B t ^ 2
  have hn : (x^2+2)*(n y+n z) + (y^2+2)*(n x+n z) + (z^2+2)*(n x+n y) ≤ 1168*Q := by
    dsimp only [n,A,B]
    simp_rw [norm_identity]
    exact cubic_cost hu hv' (radial_bound hx hy hz)
  have pq {b t : ℝ} (hh : 660 * |b| ≤ t^2+2) (r s : ℝ) :
      -(t^2+2) * (n r + n s) ≤ 1320 * (b * A r * A s) := by
    have hl := product_bound hh (A r) (A s)
    have hk := neg_le_abs (b * A r * A s)
    unfold n
    linarith only [hl,hk,mul_nonneg (show 0 ≤ t^2+2 by positivity)
      (add_nonneg (sq_nonneg (B r)) (sq_nonneg (B s)))]
  have h₃ : 1320 * (B z * A x * A y - B z * B x * B y) ≤ (z^2+2) * (n x + n y) := by
    unfold n
    change 660 * |B x| ≤ _ ∧ 660 * |B y| ≤ _ ∧ 660 * |B z| ≤ z^2+2 at h
    linarith only [product_bound h.2.2 (A x) (A y),product_bound h.2.2 (B x) (B y),
      le_abs_self (B z * A x * A y),neg_le_abs (B z * B x * B y)]
  have hm := mul_le_mul_of_nonneg_right hv hQ.le
  linarith only [e,hn,h₃,hm,hQ,pq h.1 y z,pq h.2.1 x z]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.transverse_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transverse_triple

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.transverse_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transverse_weighted

end RiemannResearch.Analysis.CriticalSignDetector
