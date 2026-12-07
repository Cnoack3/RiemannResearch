import RiemannResearch.Analysis.PrimeMellinSlidingCutoff

/-!
# Exact removal of the finite right-edge cutoff

Reflection gives the same complete sliding jump at opposite frequencies.
After demodulation their omitted prime tails differ only by a known scalar.
The weighted combination below removes that tail for each physical window.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeMellinSlidingCutoff
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps PrimeMellinWindowEnergy
open PrimeMellinSlidingEnergy

/-- Reflection makes the complete demodulated jump excess even. -/
theorem jumpExcess_neg_frequency {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (u x : ℝ) : jumpExcess A (-u) x = jumpExcess A u x := by
  simp only [jumpExcess, prime_jump_excess_eq hA hb, singleCharge, coshDefect,
    neg_mul, Real.cosh_neg]

/-- Mix the reflected frequencies after taking the two signed finite window readings. -/
def reflectedFiniteJump (X : ℕ) (A T u h t : ℝ) : ℝ :=
  (finiteSlidingJump X A T u h t +
    Real.exp (3*u/2) * finiteSlidingJump X A T (-u) h t) / (1+Real.exp (3*u/2))

/-- The common omitted right edge cancels exactly at every cutoff and every window start. -/
theorem reflectedFiniteJump_eq {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (X : ℕ) (u t : ℝ) :
    reflectedFiniteJump X A T u h t =
      slidingJump (windowHeights 0 T) (jumpExcess A u) h t := by
  have hp := slidingJump_sub_finite_eq hA hb hAT hh X u t
  have hn := slidingJump_sub_finite_eq hA hb hAT hh X (-u) t
  rw [show jumpExcess A (-u) = jumpExcess A u from funext (jumpExcess_neg_frequency hA hb u)] at hn
  have hk : (Real.exp (3*u/2)-1)/(2*Real.pi) +
      Real.exp (3*u/2) * ((Real.exp (3*(-u)/2)-1)/(2*Real.pi)) = 0 := by
    rw [show 3*(-u)/2 = -(3*u/2) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero, Real.pi_ne_zero] <;> ring
  unfold reflectedFiniteJump
  apply (div_eq_iff (by positivity : 1+Real.exp (3*u/2) ≠ 0)).mpr
  linear_combination -hp - Real.exp (3*u/2) * hn +
    (∫ v in (clippedHeight A T t)..(clippedHeight A T (t+h)), rightTailDensity X v).re * hk

/-- Whole-line energy of the reflected finite reading, normalized by width. -/
def reflectedFiniteEnergy (X : ℕ) (A T u h : ℝ) : ℝ :=
  (∫ t : ℝ, reflectedFiniteJump X A T u h t ^ 2) / h

theorem reflectedFiniteEnergy_eq {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (X : ℕ) (u : ℝ) :
    reflectedFiniteEnergy X A T u h = slidingEnergy (windowHeights 0 T) (jumpExcess A u) h := by
  unfold reflectedFiniteEnergy slidingEnergy
  simp_rw [reflectedFiniteJump_eq hA hb hAT hh]

theorem cofinal_reflectedFiniteEnergy_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (X : ℕ → ℕ) {T h : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hAT : ∀ n, A ≤ T n) (hh : ∀ n, 0 < h n) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      reflectedFiniteEnergy (X n) A (T n) u (h n) < ε) ↔ RiemannHypothesis := by
  have he n := reflectedFiniteEnergy_eq hA hb (hAT n) (hh n).le (X n) u
  simp_rw [he]
  exact cofinal_slidingEnergy_iff_RH hA hb hu hT hh

#print axioms reflectedFiniteJump_eq
#print axioms reflectedFiniteEnergy_eq
#print axioms cofinal_reflectedFiniteEnergy_iff_RH

end RiemannResearch.Analysis.PrimeMellinSlidingCutoff
