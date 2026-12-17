import RiemannResearch.Analysis.RunEdgeZeroFree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds between two Euler test ordinates

Subtract a parabola centred at the midpoint of the interval. The resulting
polynomial in cosine and height is concave. The loss vanishes at the endpoints.
The amplitudes may be rounded down, but the frequencies in the endpoint
hypotheses are exact. The parameter a covers both a = 1 and a = 3/2.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimeRuns

/-- One corrected cosine square. Its second derivative is an exact negative square. -/
theorem cosine_square_concave (a w c : ℝ) :
    ConcaveOn ℝ Set.univ (fun t : ℝ =>
      2 * (a + Real.cos (t*w))^2 - (4+a^2/2)/2*w^2*(t-c)^2) := by
  let K := (4+a^2/2)/2*w^2
  let f := fun t : ℝ => 2 * (a + Real.cos (t*w))^2 - K*(t-c)^2
  let g := fun t : ℝ =>
    (-4*w) * ((a + Real.cos (t*w)) * Real.sin (t*w)) - (2*K)*(t-c)
  let h := fun t : ℝ => -(8*w^2*(Real.cos (t*w)+a/4)^2)
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := hasDerivAt_id' t
    have hw := ht.mul_const w
    have H := ((((hw.cos.const_add a).pow 2).const_mul (2:ℝ)).sub
      (((ht.sub_const c).pow 2).const_mul K))
    refine H.congr_deriv ?_
    dsimp [g]
    ring
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have ht := hasDerivAt_id' t
    have hw := ht.mul_const w
    have H := ((((hw.cos.const_add a).mul hw.sin).const_mul (-4*w)).sub
      ((ht.sub_const c).const_mul (2*K)))
    refine H.congr_deriv ?_
    dsimp [h,K]
    linear_combination 4*w^2 * Real.sin_sq_add_cos_sq (t*w)
  change ConcaveOn ℝ Set.univ f
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := g) (f'' := h) convex_univ
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t _ => neg_nonpos.mpr (by positivity))

/-- Finite test polynomial with nonnegative amplitudes on the selected support. -/
def chordSum (F : Finset ℕ) (b w : ℕ → ℝ) (a t : ℝ) : ℝ :=
  ∑ n ∈ F, b n * (2 * (a + Real.cos (t*w n))^2)

/-- One eighth of the common upper bound for the second derivative. -/
def chordCost (F : Finset ℕ) (b w : ℕ → ℝ) (a : ℝ) : ℝ :=
  (4+a^2/2)/8 * ∑ n ∈ F, b n * (w n)^2

theorem chordSum_concave (F : Finset ℕ) (b w : ℕ → ℝ) (a c : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n) :
    ConcaveOn ℝ Set.univ (fun t : ℝ =>
      chordSum F b w a t - 4 * chordCost F b w a * (t-c)^2) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa [chordSum,chordCost] using
      (concaveOn_const (0:ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
  | @insert i F hi ih =>
    have hi' := (cosine_square_concave a (w i) c).smul (hb i (Finset.mem_insert_self _ _))
    have hF := ih (fun n hn => hb n (Finset.mem_insert_of_mem hn))
    refine (hi'.add hF).congr ?_
    intro t _
    simp only [Pi.add_apply,smul_eq_mul,chordSum,chordCost,Finset.sum_insert hi]
    ring

/-- The loss at t is proportional to the product of its distances from the ends. -/
theorem chordSum_between (F : Finset ℕ) (b w : ℕ → ℝ) (a : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n) {l r t B : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (h₁ : B ≤ chordSum F b w a l) (h₂ : B ≤ chordSum F b w a r) :
    B - 4 * chordCost F b w a * (t-l) * (r-t) ≤ chordSum F b w a t := by
  let c := (l+r)/2
  let D := chordCost F b w a
  let f := fun u => chordSum F b w a u - 4 * D * (u-c)^2
  have hf : ConcaveOn ℝ Set.univ f := chordSum_concave F b w a c hb
  have hm : f l ≤ f t ∨ f r ≤ f t := by
    rcases hr.eq_or_lt with h | h
    · exact Or.inr (le_of_eq (congrArg f h.symm))
    rcases le_total (f t) (f r) with htr | hrt
    · exact Or.inl (hf.left_le_of_le_right'' (Set.mem_univ l) (Set.mem_univ r) hl h htr)
    · exact Or.inr hrt
  dsimp [f,c,D] at hm
  rcases hm with h | h
  · linarith only [h,h₁]
  · linarith only [h,h₂]

/-- A certified upper bound for the cost suffices for a whole closed cell. -/
theorem chordSum_cell (F : Finset ℕ) (b w : ℕ → ℝ) (a : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n) {l r t B D : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (h₁ : B ≤ chordSum F b w a l) (h₂ : B ≤ chordSum F b w a r)
    (hD : chordCost F b w a ≤ D) :
    B - D * (r-l)^2 ≤ chordSum F b w a t := by
  have hd : 0 ≤ chordCost F b w a := by
    unfold chordCost
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hb i hi) (sq_nonneg _))
  have h := chordSum_between F b w a hb hl hr h₁ h₂
  linarith only [h, mul_nonneg hd (sq_nonneg (2*t-l-r)),
    mul_le_mul_of_nonneg_right hD (sq_nonneg (r-l))]

/-- Rounded frequencies can safely upper-bound the cost. -/
theorem chordCost_le_of_bounds (F : Finset ℕ) (b w W : ℕ → ℝ) (a : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n) (hw : ∀ n ∈ F, |w n| ≤ W n) :
    chordCost F b w a ≤ chordCost F b W a := by
  unfold chordCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hb n hn)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w n)) (hw n hn) 2

/-- An endpoint may be certified from rational lower bounds on individual cosines. -/
theorem chordSum_lower_of_cos (F : Finset ℕ) (b w u : ℕ → ℝ) (a t : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n)
    (hu : ∀ n ∈ F, -a ≤ u n ∧ u n ≤ Real.cos (t*w n)) :
    (∑ n ∈ F, b n * (2 * (a + u n)^2)) ≤ chordSum F b w a t := by
  unfold chordSum
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hb n hn)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by linarith only [(hu n hn).1]) (by linarith only [(hu n hn).2]) 2

/-- Two endpoint inequalities imply the signed Euler bound at every height
in the cell, even when the von Mangoldt amplitudes are rounded down. -/
theorem finite_euler_gain_cell (F : Finset ℕ) (b : ℕ → ℝ) (a : ℝ)
    (hb : ∀ n ∈ F, 0 ≤ b n)
    (hu : ∀ n ∈ F, b n ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(4/3:ℝ)))
    {l r t B D : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (h₁ : B ≤ chordSum F b (fun n => Real.log n) a l)
    (h₂ : B ≤ chordSum F b (fun n => Real.log n) a r)
    (hD : chordCost F b (fun n => Real.log n) a ≤ D) :
    (2*a^2+1) * (logDeriv riemannZeta (eulerTestPoint 0)).re +
    (4*a) * (logDeriv riemannZeta (eulerTestPoint t)).re +
    (logDeriv riemannZeta (eulerTestPoint (2*t))).re ≤ -(B - D * (r-l)^2) := by
  apply (finite_weighted_euler_gain a t F).trans
  apply neg_le_neg
  refine (chordSum_cell F b (fun n => Real.log n) a hb hl hr h₁ h₂ hD).trans ?_
  unfold chordSum
  apply Finset.sum_le_sum
  intro n hn
  unfold weightedEulerGain
  linarith only [mul_le_mul_of_nonneg_right (hu n hn)
    (sq_nonneg (a + Real.cos (t * Real.log n)))]

#print axioms cosine_square_concave
#print axioms chordSum_concave
#print axioms chordSum_between
#print axioms chordSum_cell
#print axioms chordCost_le_of_bounds
#print axioms chordSum_lower_of_cos
#print axioms finite_euler_gain_cell

end RiemannResearch.Analysis.PrimeRuns
