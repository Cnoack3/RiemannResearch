import RiemannResearch.Analysis.HardyZClusterSlopes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# Third-order costs on both sides of a possible triple zero

Keep the quadratic weights in the signed integral identity. The split
uses the same third derivative budget exactly once. The finite estimates
apply to complex amplitudes and to vector-valued regularizations.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f v w z : ℝ → E}

/-- Signed second-order Taylor remainder in integral form. -/
theorem weighted_third_identity (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : ∀ x, HasDerivAt w (z x) x)
    (hz : Continuous z) (a b c : ℝ) :
    (∫ t in a..b, (t - c) ^ 2 • z t) =
      ((b - c) ^ 2 • w b - (2 * (b - c)) • v b + (2 : ℝ) • f b) -
      ((a - c) ^ 2 • w a - (2 * (a - c)) • v a + (2 : ℝ) • f a) := by
  have h (t : ℝ) :
      HasDerivAt (fun x => (x - c) ^ 2 • w x - (2 * (x - c)) • v x + (2 : ℝ) • f x)
        ((t - c) ^ 2 • z t) t := by
    have h₀ := (hasDerivAt_id' t).sub_const c
    have h₁ := ((h₀.pow 2).smul (hw t)).sub ((h₀.const_mul 2).smul (hv t))
    have h₂ := h₁.add ((hf t).const_smul (2 : ℝ))
    apply h₂.congr_deriv
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    module
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (((continuous_id.sub continuous_const).pow 2).smul hz |>.intervalIntegrable a b)

def sideCost (z : ℝ → E) (c a b : ℝ) := ∫ t in a..b, (t - c) ^ 2 * ‖z t‖

omit [CompleteSpace E] in
theorem third_norm_le (z : ℝ → E) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ‖∫ t in a..b, (t - c) ^ 2 • z t‖ ≤ sideCost z c a b := by
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- On both sides the weight is measured from the observed endpoint. -/
theorem split_third {a r b : ℝ} (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : ∀ x, HasDerivAt w (z x) x)
    (hz : Continuous z) (ha : a ≤ r) (hb : r ≤ b)
    (h₀ : f r = 0) (h₁ : v r = 0) (h₂ : w r = 0) :
    2 * ‖f a‖ ≤ sideCost z a a r ∧ 2 * ‖f b‖ ≤ sideCost z b r b := by
  have hl := third_norm_le z ha a
  have hr := third_norm_le z hb b
  rw [weighted_third_identity hf hv hw hz] at hl hr
  simpa [h₀, h₁, h₂, norm_smul] using And.intro hl hr

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem sideCost_le {a b c : ℝ} (hz : Continuous z) (hab : a ≤ b)
    (hc : c ∈ Icc a b) :
    sideCost z c a b ≤ (b - a) ^ 2 * ∫ t in a..b, ‖z t‖ := by
  unfold sideCost
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    ((((continuous_id.sub continuous_const).pow 2).mul hz.norm).intervalIntegrable _ _)
    ((continuous_const.mul hz.norm).intervalIntegrable _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change (t - c) ^ 2 ≤ (b - a) ^ 2
  rw [← sq_abs (t - c)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.1]⟩) 2

/-- Young's inequality with the exact cubic remainder. -/
theorem cubic_remainder (x l u : ℝ) :
    x ^ 3 + 2 * (l * u) ^ 3 - 3 * x * (l * u) ^ 2 = (x - l * u) ^ 2 * (x + 2 * l * u) := by ring

private theorem cubic_side {x l L : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hc : 2 * x ^ 3 ≤ l ^ 2 * L) {u : ℝ} (hu : 0 ≤ u) :
    6 * x * u ^ 2 ≤ L + 4 * l * u ^ 3 := by
  rcases hl.eq_or_lt with h|h
  · subst l
    norm_num at hc ⊢
    have : x = 0 := by
      by_contra! hh
      have hp := pow_pos (lt_of_le_of_ne hx (Ne.symm hh)) 3
      linarith
    simpa [this] using hL
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  have hpos : 0 ≤ (x - l * u) ^ 2 * (x + 2 * l * u) := by positivity
  rw [← cubic_remainder] at hpos
  linarith only [hc, hpos]

/-- Cube-root envelope in polynomial form. No inverse distances. -/
theorem cubic_budget {x y l r L R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : 0 < l + r) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (ha : 2 * x ^ 3 ≤ l ^ 2 * L) (hb : 2 * y ^ 3 ≤ r ^ 2 * R) :
    2 * (x + y) ^ 3 ≤ (l + r) ^ 2 * (L + R) := by
  let u := (x + y) / (l + r)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : (l + r) * u = x + y := mul_div_cancel₀ _ hs.ne'
  have h₁ := cubic_side hx hl hL ha hu
  have h₂ := cubic_side hy hr hR hb hu
  have hh : 2 * (x + y) * u ^ 2 ≤ L + R := by
    linarith only [h₁, h₂, congrArg (fun t : ℝ => t * u ^ 2) he]
  calc
    _ = (l + r) ^ 2 * (2 * (x + y) * u ^ 2) := by
      calc
        _ = 2 * (x + y) * (x + y) ^ 2 := by ring
        _ = 2 * (x + y) * ((l + r) * u) ^ 2 := by rw [he]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.weighted_third_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_third_identity

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.split_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split_third

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.cubic_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubic_budget

end RiemannResearch.Analysis.CriticalSignDetector
