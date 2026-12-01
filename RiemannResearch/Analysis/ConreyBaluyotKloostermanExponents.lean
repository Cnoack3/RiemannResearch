/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact envelope of the seven Kloosterman monomials

S. A. C. Baluyot, *On the Zeros of Riemann's Zeta-function* (Rochester, 2017),
Lemma 3.1.6 and formulas (3.4.30)–(3.4.34), applies Lemma 1 of J.-M. Deshouillers
and H. Iwaniec, *Power mean-values for Dirichlet’s polynomials and the Riemann
zeta-function II*, Acta Arithmetica 43 (1984), 305–312.
The fourth-power expression there is a sum of seven monomials.
The following real logarithmic calculation is independent of the analytic estimate.
It also gives the envelope above the source's cutoff `y ≤ T^(8/13)`. This alone
says nothing about the other blocks of the mollified moment at those lengths.

https://hdl.handle.net/1802/32855
-/

namespace RiemannResearch.Analysis.ConreyBaluyot.Kloosterman

/-- The logarithms of `A^a N^n (AB)^u V^v` for the seven tuples in Lemma 3.1.6.
The arguments are respectively `log A`, `log N`, `log (AB)`, and `log V`. -/
inductive Row where
  | negTwo | oneTwo | threeTwo | negOne | oneFour | zeroFour | oneThree
  deriving DecidableEq

def Row.logMonomial : Row → ℝ → ℝ → ℝ → ℝ → ℝ
  | .negTwo, a, n, p, v => -2 * a + 2 * n + 4 * p + 4 * v
  | .oneTwo, a, n, p, v => a + 2 * n + 3 * p + 4 * v
  | .threeTwo, a, n, p, v => 3 * a + 2 * n + 3 * p + 3 * v
  | .negOne, a, n, p, v => -a + 4 * n + 3 * p + 4 * v
  | .oneFour, a, n, p, v => a + 4 * n + 3 * p + 3 * v
  | .zeroFour, _, n, p, v => 4 * n + 4 * p + 2 * v
  | .oneThree, a, n, p, v => a + 3 * n + 4 * p + 2 * v

/-- `t = log T` and `y` denotes the logarithm of the mollifier length. -/
noncomputable def logEnvelope (t y : ℝ) : ℝ := max (-2 * t + 7 * y / 2) (-4 * t + 27 * y / 4)

/-- Exact envelope when the three upper size cutoffs are inflated by `exp s`. -/
noncomputable def logEnvelopeWithCutoffSlack (t y s : ℝ) : ℝ :=
  max (-2 * t + 7 * y / 2 + 5 * s) (-4 * t + 27 * y / 4 + 7 * s)

/-- The logarithmic cost of cutoff inflation is branch-dependent. The coefficients
`5` and `7` are both sharp for the monomial size problem. -/
theorem logEnvelopeWithCutoffSlack_isLeastUniformBound {t y s K : ℝ}
    (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (∀ (r : Row) (a n p v : ℝ), y / 4 ≤ a → a ≤ y / 2 + s → p ≤ y + s → v ≤ y + s →
      r.logMonomial a n p v ≤ 4 * max (t + n) (p + v) + K) ↔
        logEnvelopeWithCutoffSlack t y s ≤ K := by
  constructor
  · intro h
    have ha : y / 4 ≤ y / 2 + s := by linarith only [hy, hs]
    let n := 2 * (y + s) - t
    have hm : max (t + n) (y + s + (y + s)) = 2 * (y + s) := by
      dsimp only [n]
      rw [show t + (2 * (y + s) - t) = 2 * (y + s) by ring,
        show y + s + (y + s) = 2 * (y + s) by ring, max_self]
    have hl := h .threeTwo (y / 2 + s) n (y + s) (y + s) ha le_rfl le_rfl le_rfl
    have hh := h .negOne (y / 4) n (y + s) (y + s) le_rfl ha le_rfl le_rfl
    rw [hm] at hl hh
    dsimp only [Row.logMonomial, n] at hl hh
    exact max_le (by linarith only [hl]) (by linarith only [hh])
  · intro h r a n p v ha₀ ha₁ hp hv
    obtain ⟨hl, hh⟩ := max_le_iff.mp h
    have htn := le_max_left (t + n) (p + v)
    have hpv := le_max_right (t + n) (p + v)
    have hthree : -3 * t + 9 * y / 2 + 5 * s ≤ K := by
      by_cases h : y ≤ t
      · linarith only [h, hl]
      · linarith only [lt_of_not_ge h, hy, hs, hh]
    cases r <;> simp only [Row.logMonomial] <;>
      linarith only [hy, hs, ha₀, ha₁, hp, hv, hl, hh, htn, hpv, hthree]

/-- With a common cutoff enlargement `M`, the lower-length branch applies
exactly when `length^13 * M^8 ≤ T^8`. -/
theorem logEnvelopeWithCutoffSlack_eq_first_iff (t y s : ℝ) :
    logEnvelopeWithCutoffSlack t y s = -2 * t + 7 * y / 2 + 5 * s ↔
      13 * y + 8 * s ≤ 8 * t := by
  rw [logEnvelopeWithCutoffSlack, max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

/-- When `A² ≤ 2AB`, an upper cutoff `AB ≤ exp(y+s)` implies the stronger
`log A ≤ y/2+2s/3` once `s ≥ 3 log 2`. -/
theorem logA_le_two_thirds_slack {a p y s c : ℝ}
    (ha : 2 * a ≤ p + c) (hp : p ≤ y + s) (hc : 3 * c ≤ s) :
    a ≤ y / 2 + (2 / 3) * s := by linarith only [ha, hp, hc]

/-- Least bound with the smaller cutoff inflation furnished by `A² ≤ 2AB`.
The fourth root costs `exp(s)` on the lower branch and `exp(7s/4)` on the upper.
As in the uninflated case, both branches are attained by setting `a=y/4`. -/
theorem coupledCutoff_isLeastUniformBound {t y s K : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (∀ (r : Row) (a n p v : ℝ), y / 4 ≤ a → a ≤ y / 2 + (2 / 3) * s →
      p ≤ y + s → v ≤ y + s → r.logMonomial a n p v ≤ 4 * max (t + n) (p + v) + K) ↔
        max (-2 * t + 7 * y / 2 + 4 * s) (-4 * t + 27 * y / 4 + 7 * s) ≤ K := by
  constructor
  · intro h
    have ha : y / 4 ≤ y / 2 + (2 / 3) * s := by linarith only [hy, hs]
    let n := 2 * (y + s) - t
    have hm : max (t + n) (y + s + (y + s)) = 2 * (y + s) := by
      dsimp only [n]
      rw [show t + (2 * (y + s) - t) = 2 * (y + s) by ring,
        show y + s + (y + s) = 2 * (y + s) by ring, max_self]
    have hl := h .negTwo (y / 4) n (y + s) (y + s) le_rfl ha le_rfl le_rfl
    have hh := h .negOne (y / 4) n (y + s) (y + s) le_rfl ha le_rfl le_rfl
    rw [hm] at hl hh
    dsimp only [Row.logMonomial, n] at hl hh
    exact max_le (by linarith only [hl]) (by linarith only [hh])
  · intro h r a n p v ha₀ ha₁ hp hv
    obtain ⟨hl, hh⟩ := max_le_iff.mp h
    have htn := le_max_left (t + n) (p + v)
    have hpv := le_max_right (t + n) (p + v)
    have hthree : -3 * t + 9 * y / 2 + (14 / 3) * s ≤ K := by
      linarith only [hl, hh, hy, hs]
    cases r <;> simp only [Row.logMonomial] <;>
      linarith only [hy, hs, ha₀, ha₁, hp, hv, hl, hh, htn, hpv, hthree]

theorem coupledCutoff_eq_first_iff (t y s : ℝ) :
    max (-2 * t + 7 * y / 2 + 4 * s) (-4 * t + 27 * y / 4 + 7 * s) =
      -2 * t + 7 * y / 2 + 4 * s ↔ 13 * y + 12 * s ≤ 8 * t := by
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

/-- Every raw log monomial, normalized by four times `log(max(TN,ABV))`, is
bounded on the full size range. Inflating the three upper size cutoffs by an
additive `s` in log space costs at most `7*s`. -/
theorem logMonomial_le_envelope (row : Row) {t y a n p v s : ℝ}
    (hy : 0 ≤ y) (hs : 0 ≤ s) (ha₀ : y / 4 ≤ a) (ha₁ : a ≤ y / 2 + s)
    (hp : p ≤ y + s) (hv : v ≤ y + s) :
    row.logMonomial a n p v ≤ 4 * max (t + n) (p + v) + logEnvelope t y + 7 * s := by
  have hrows := (logEnvelopeWithCutoffSlack_isLeastUniformBound (t := t) hy hs).mpr
    (le_rfl : logEnvelopeWithCutoffSlack t y s ≤ _)
  have hrow := hrows row a n p v ha₀ ha₁ hp hv
  have hl := le_max_left (-2 * t + 7 * y / 2) (-4 * t + 27 * y / 4)
  have hh := le_max_right (-2 * t + 7 * y / 2) (-4 * t + 27 * y / 4)
  have hbudget : logEnvelopeWithCutoffSlack t y s ≤ logEnvelope t y + 7 * s := by
    unfold logEnvelopeWithCutoffSlack logEnvelope
    exact max_le (by linarith only [hl, hs]) (by linarith only [hh])
  linarith only [hrow, hbudget]

/-- Optimality for the monomial size argument, with the cutoffs taken exactly.
At `log A=y/4`, `log(AB)=log V=y` and `log N=2y−t`, two of the actual
rows realize the two possible dominant powers (possibly tied). -/
theorem logEnvelope_isLeastUniformBound {t y K : ℝ} (hy : 0 ≤ y) :
    (∀ (r : Row) (a n p v : ℝ), y / 4 ≤ a → a ≤ y / 2 → p ≤ y → v ≤ y →
      r.logMonomial a n p v ≤ 4 * max (t + n) (p + v) + K) ↔ logEnvelope t y ≤ K := by
  simpa only [add_zero, mul_zero, logEnvelopeWithCutoffSlack, logEnvelope] using
    (logEnvelopeWithCutoffSlack_isLeastUniformBound (t := t) (K := K) hy (le_rfl : 0 ≤ (0 : ℝ)))

/-- The source's `T^(−2)y^(7/2)` branch is its exact larger monomial power
precisely when the length is at most `T^(8/13)`. -/
theorem logEnvelope_eq_first_iff (t y : ℝ) :
    logEnvelope t y = -2 * t + 7 * y / 2 ↔ 13 * y ≤ 8 * t := by
  rw [logEnvelope, max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

/-- After the fourth root in Lemma 3.1.6, the two competing factors are
`T^(−1/2) length^(7/8)` and `T^(−1) length^(27/16)`. -/
theorem fourthRootLogEnvelope (t y : ℝ) :
    logEnvelope t y / 4 = max (-t / 2 + 7 * y / 8) (-t + 27 * y / 16) := by
  unfold logEnvelope
  by_cases h : -4 * t + 27 * y / 4 ≤ -2 * t + 7 * y / 2
  · rw [max_eq_left h, max_eq_left (by linarith only [h])]; ring
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_right h', max_eq_right (by linarith only [h'])]; ring

#print axioms logEnvelopeWithCutoffSlack_isLeastUniformBound
#print axioms logEnvelopeWithCutoffSlack_eq_first_iff
#print axioms logA_le_two_thirds_slack
#print axioms coupledCutoff_isLeastUniformBound
#print axioms coupledCutoff_eq_first_iff
#print axioms logMonomial_le_envelope
#print axioms logEnvelope_isLeastUniformBound
#print axioms logEnvelope_eq_first_iff
#print axioms fourthRootLogEnvelope

end RiemannResearch.Analysis.ConreyBaluyot.Kloosterman
