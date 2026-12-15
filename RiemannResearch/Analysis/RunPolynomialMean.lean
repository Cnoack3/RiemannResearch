import RiemannResearch.Analysis.RunSampleMean
import RiemannResearch.Analysis.ShiftResultant
import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Selected means along nonconstant polynomials with natural coefficients

Source: user-provided fixed-stride resultant strategy. The odd polynomial
is 2P+1. A nonzero resultant bounds the common divisors at that lag.
The comparison P(r+h) ≤ 2^deg(P) P(r) for r ≥ h puts both observations
in the same window. Only the former argument needs integer coefficients.
The choice of polynomial is fixed before sending the block length to infinity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

open Polynomial

/-- The odd numbers governing the common-divisor obstruction. -/
def oddSamplePoly (P : ℕ[X]) : ℤ[X] := C 2 * P.map (Nat.castRingHom ℤ) + C 1

theorem oddSamplePoly_degree (P : ℕ[X]) : (oddSamplePoly P).natDegree = P.natDegree := by
  unfold oddSamplePoly
  rw [natDegree_add_C, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)]
  exact natDegree_map_eq_of_injective (show Function.Injective (Nat.castRingHom ℤ) from
    Nat.cast_injective) _

theorem oddSamplePoly_eval (P : ℕ[X]) (r : ℕ) :
    (oddSamplePoly P).eval (r : ℤ) = ((2 * P.eval r + 1 : ℕ) : ℤ) := by
  unfold oddSamplePoly
  rw [eval_add, eval_mul, eval_C, eval_C, eval_map, eval₂_at_natCast]
  simp

/-- An explicit integer whose absolute value bounds all common divisors
at a fixed lag when the resultant is nonzero. -/
def oddShiftResultant (P : ℕ[X]) (h : ℕ) : ℤ :=
  (oddSamplePoly P).resultant ((oddSamplePoly P).comp (X + C (h : ℤ)))

theorem polynomial_odd_dvd {P : ℕ[X]} (hp : 0 < P.natDegree) {r h d : ℕ}
    (hr : d ∣ 2 * P.eval r + 1) (hs : d ∣ 2 * P.eval (r + h) + 1) :
    d ∣ (oddShiftResultant P h).natAbs := by
  have he : (oddSamplePoly P).natDegree ≠ 0 := by rw [oddSamplePoly_degree]; exact hp.ne'
  have hd : (d : ℤ) ∣ oddShiftResultant P h := by
    apply dvd_resultant_of_dvd_eval (r := (r : ℤ)) he
    · rw [oddSamplePoly_eval]
      exact_mod_cast hr
    · rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, oddSamplePoly_eval]
      exact_mod_cast hs
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem oddShiftResultant_eventually_ne_zero (P : ℕ[X]) :
    ∀ᶠ h : ℕ in atTop, oddShiftResultant P h ≠ 0 := by
  apply eventually_resultant_shift_ne_zero
  intro e
  have h := oddSamplePoly_eval P 0
  rw [e, eval_zero] at h
  omega

/-- A nonconstant polynomial with natural coefficients eventually
dominates the parameter by its leading term alone. -/
theorem polynomialIndex_tendsto {P : ℕ[X]} (hp : 0 < P.natDegree) :
    Tendsto (fun r : ℕ => P.eval r) atTop atTop := by
  have hP : P ≠ 0 := by intro h; simp [h] at hp
  have hc : 1 ≤ P.coeff P.natDegree := by
    rw [coeff_natDegree]
    exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP)
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with r hr h₁
  rw [eval_eq_sum_range]
  calc
    N ≤ r := hr
    _ ≤ r ^ P.natDegree := by simpa using Nat.pow_le_pow_right h₁ hp
    _ ≤ P.coeff P.natDegree * r ^ P.natDegree := le_mul_of_one_le_left (Nat.zero_le _) hc
    _ ≤ _ := Finset.single_le_sum (f := fun i => P.coeff i * r ^ i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))

private theorem polynomial_window {P : ℕ[X]} (hp : 0 < P.natDegree)
    (h : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ r : ℕ in atTop, inJumpWindow t (P.eval r) (P.eval (r+h)) := by
  have hq := polynomialIndex_tendsto hp
  let D : ℕ := 2 ^ P.natDegree
  filter_upwards [eventually_ge_atTop h, hq.eventually (eventually_ge_atTop D),
    hq.eventually (odd_index_le_exp (half_pos ht))] with r hr hD he
  have hle : P.eval r ≤ P.eval (r+h) := by
    rw [eval_eq_sum_range, eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_add_right r h) i)
  have hub : P.eval (r+h) ≤ D * P.eval r := by
    rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hs : 2 ^ i ≤ D := Nat.pow_le_pow_right (by decide) hi'
    calc
      _ ≤ P.coeff i * (2*r)^i :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^i * (P.coeff i * r^i) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  refine ⟨hle, ?_⟩
  have hb : P.eval (r+h) ≤ P.eval r * P.eval r :=
    hub.trans (Nat.mul_le_mul_right _ hD)
  have hu : (↑(P.eval (r + h)) : ℝ) ≤ (↑(P.eval r) : ℝ) * ↑(P.eval r) := by
    exact_mod_cast hb
  rw [show t * (↑(P.eval r) : ℝ) = t / 2 * ↑(P.eval r) + t / 2 * ↑(P.eval r) by ring,
    Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_pos _).le)
  nlinarith only [hu, Nat.cast_nonneg (α := ℝ) (P.eval r)]

/-- The resultant criterion works at any single good lag. -/
theorem polynomial_pair_limit {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {P : ℕ[X]} (hp : 0 < P.natDegree) {h : ℕ}
    (hR : oddShiftResultant P h ≠ 0) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) (P.eval r)))
      (jumpLog (runIndex (testValuation j k) (P.eval (r+h)))))
      atTop (𝓝 (slopeRate j)) := by
  refine sample_pair_limit hj hn k (polynomialIndex_tendsto hp)
    (B := (oddShiftResultant P h).natAbs) (fun _ ht => polynomial_window hp h ht) ?_
  exact fun _ _ h₁ h₂ => Nat.le_of_dvd (Int.natAbs_pos.mpr hR) (polynomial_odd_dvd hp h₁ h₂)

/-- One stride for the entire polynomial, independent of the slope,
progression, block length and tolerance. -/
theorem polynomial_stride (P : ℕ[X]) :
    ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, 0 < h → oddShiftResultant P (H*h) ≠ 0 := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (oddShiftResultant_eventually_ne_zero P))
  exact ⟨H, (hH H le_rfl).1, fun h hh =>
    (hH (H*h) (le_mul_of_one_le_right (Nat.zero_le H) hh)).2⟩

/-- Every fixed nonconstant polynomial over the naturals admits uniform
recovery on arbitrary positive-density selections of moving blocks. -/
theorem polynomial_selected_error {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {P : ℕ[X]} (hp : 0 < P.natDegree) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
      L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (P.eval (m+r)) < S.card * ε := by
  obtain ⟨H,hH,hs⟩ := polynomial_stride P
  exact logJumpError_selected_stride hj k (polynomialIndex_tendsto hp) hH
    (fun h hh => polynomial_pair_limit hj hn k hp (hs h hh)) hδ hε

/-- One progression and one nonconstant natural polynomial, fixed per
slope. The degree is unrestricted and can vary with the slope. -/
def polynomialMeanPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ (k : ℕ) (P : ℕ[X]), 0 < P.natDegree ∧
    sampleMeanWitness j k (fun r => P.eval r)

theorem polynomialMeanPass_rate {j : ℕ} (hn : ¬ leaderException j)
    (h : polynomialMeanPass j) : slopeRate j ≤ 1 / (j : ℝ) := by
  obtain ⟨hj,k,P,hp,hw⟩ := h
  exact sampleMeanWitness_rate hw (polynomial_selected_error hj hn k hp)

theorem polynomialMeanMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass polynomialMeanPass (1 / 2) J) ↔
      RiemannHypothesis := by
  apply sampleMeanMass_iff_RH (fun hn h => polynomialMeanPass_rate hn h)
  intro h j hj
  have hX : 0 < (X : ℕ[X]).natDegree := by simp
  exact ⟨hj, 0, X, hX, sampleMeanWitness_of_RH h hj 0 (polynomialIndex_tendsto hX)⟩

/-- Even prescribing the polynomial and progression separately at every
slope gives an equivalent criterion. -/
theorem prescribedPolynomialMeanMass_iff_RH (P : ℕ → ℕ[X]) (k : ℕ → ℕ)
    (hp : ∀ j, 4 ≤ j → 0 < (P j).natDegree) :
    (∀ C : ℝ, ∃ J, C < slopeMass (fun j =>
      4 ≤ j ∧ sampleMeanWitness j (k j) (fun r => (P j).eval r)) (1 / 2) J) ↔
      RiemannHypothesis := by
  apply sampleMeanMass_iff_RH
  · intro j hn h
    exact polynomialMeanPass_rate hn ⟨h.1, k j, P j, hp j h.1, h.2⟩
  · intro h j hj
    exact ⟨hj, sampleMeanWitness_of_RH h hj _ (polynomialIndex_tendsto (hp j hj))⟩

#print axioms oddShiftResultant_eventually_ne_zero
#print axioms polynomial_odd_dvd
#print axioms polynomial_pair_limit
#print axioms polynomial_selected_error
#print axioms polynomialMeanMass_iff_RH
#print axioms prescribedPolynomialMeanMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
