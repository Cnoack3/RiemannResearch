import RiemannResearch.Analysis.XiRowKernelBounds
import RiemannResearch.Analysis.EulerRegularRowHeight

/-!
# The Euler-corrected two-edge prime-row criterion

Fix a regular upper height H ≥ 1. Replace the zeta factor in the
logarithmic derivative of ξ by the finite Dirichlet sum through the
last array prime Q with its Euler integral correction. Keep the
gamma and pole factors exactly. The signed difference of the two
real integrals approximates the actual marked row trace with error
O_H(log(2Q)/√Q), uniformly over all rows, as the array grows.

A one-sided bound for these arithmetic readings at arbitrarily large
array sizes is equivalent to criticality of every positive-height zero
through H. The last theorem tests regularity arithmetically as well.
At arbitrarily large fixed rational heights the same selected arrays
must pass both the lower bound on the modulus of the Euler sum along
the upper segment and the signed upper bound on the rows. The constants
and arrays may depend on height. Proving the one-sided upper bound at
unbounded heights remains open.

The exact signs and normalization are in ReflectedXiRowContour. The
Euler sum corresponds to DLMF 25.2.8, https://dlmf.nist.gov/25.2.E8.
The arithmetic readings use finite Dirichlet expressions in the
integrands and exact integrals. A numerical reading would require
separate control of quadrature and roundoff.
-/

noncomputable section
open Complex Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open EulerCorrectedZeta
open Zeta23.XiPrime (xi xi_analyticAt xi_ne_zero_of_re_pos logDeriv_xi_eq Lfn_eq_digamma)

/-- G_Q has the exact archimedean and pole terms and the logarithmic
derivative of the Euler-corrected finite sum. -/
def eulerXiLogDerivative (Q : ℕ) (s : ℂ) : ℂ :=
  1 / s + 1 / (s-1) - (Real.log Real.pi : ℂ) / 2 + (1/2:ℂ) * Complex.digamma (s/2) +
    deriv (zetaApprox Q) s / zetaApprox Q s

/-- At every row use the same cutoff Q, the last included array prime. -/
def eulerTwoEdgeRowContour (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  twoEdgeReading (fun s => xiRowKernel (n^3) j s * eulerXiLogDerivative (lastRowPrime n) s) H

theorem regular_xiTwoEdgeSet {H : ℝ} (hH : RegularRowHeight H) :
    ∀ s ∈ xiTwoEdgeSet H, (1/2:ℝ) ≤ s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0 := by
  intro s hs
  refine ⟨xiTwoEdgeSet_re hs,?_⟩
  rcases hs with ⟨t,_,rfl⟩ | ⟨σ,hσ,rfl⟩
  · have hr : 1 < (xiRightEdge t).re := by norm_num [xiRightEdge]
    exact ⟨fun h => by rw [h] at hr; norm_num at hr, riemannZeta_ne_zero_of_one_lt_re hr⟩
  · have he : xiUpperEdge H σ = (⟨σ,H⟩ : ℂ) := by rw [Complex.mk_eq_add_mul_I]; rfl
    rw [he]
    refine ⟨?_,regularTopZeta_ne_zero hH hσ⟩
    intro h
    have hz : H = 0 := congrArg Complex.im h
    linarith only [hz,hH.1]

/-- Replace just the zeta quotient in the exact ξ logarithmic derivative. -/
theorem eulerXiLogDerivative_eq (Q : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    eulerXiLogDerivative Q s = logDeriv xi s - deriv riemannZeta s / riemannZeta s +
      deriv (zetaApprox Q) s / zetaApprox Q s := by
  rw [logDeriv_xi_eq hs hs1 hz,Lfn_eq_digamma hs,logDeriv_apply]
  unfold eulerXiLogDerivative
  ring

/-- Error on the two-edge ξ reading itself. The constant and threshold
can depend on the regular height and are independent of the row. -/
theorem eulerTwoEdgeRowContour_error {H : ℝ} (hH : RegularRowHeight H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |eulerTwoEdgeRowContour H n j - reflectedXiRowContour H n j| ≤ C * eulerRowRate n := by
  have hreg := regular_xiTwoEdgeSet hH
  have hp (s : ℂ) (hs : s ∈ xiTwoEdgeSet H) : 0 < s.re :=
    lt_of_lt_of_le (by norm_num) (hreg s hs).1
  have hf : ContinuousOn (logDeriv xi) (xiTwoEdgeSet H) := by
    intro s hs
    have hx := xi_analyticAt s
    have hne := xi_ne_zero_of_re_pos (hp s hs) (hreg s hs).2.1 (hreg s hs).2.2
    exact (hx.deriv.continuousAt.div hx.continuousAt hne).continuousWithinAt
  have hz := continuousOn_zetaQuotient hreg
  obtain ⟨C,hC,hest⟩ := compact_quotient_error (isCompact_xiTwoEdgeSet H) hreg
  have hH0 : 0 ≤ H := zero_le_one.trans hH.1
  refine ⟨((H+3/2)/Real.pi)*C,by positivity,?_⟩
  filter_upwards [lastRowPrime_tendsto_atTop.eventually hest] with n hn j
  let Q := lastRowPrime n
  have he (s : ℂ) (hs : s ∈ xiTwoEdgeSet H) :
      eulerXiLogDerivative Q s = logDeriv xi s - deriv riemannZeta s / riemannZeta s +
        deriv (zetaApprox Q) s / zetaApprox Q s :=
    eulerXiLogDerivative_eq Q (hp s hs) (hreg s hs).2.1 (hreg s hs).2.2
  have hg : ContinuousOn (eulerXiLogDerivative Q) (xiTwoEdgeSet H) := ((hf.sub hz).add hn.1).congr he
  rw [abs_sub_comm]
  apply weighted_twoEdgeReading_error hH0 j hf hg
  intro s hs
  have he' : logDeriv xi s - eulerXiLogDerivative Q s =
      deriv riemannZeta s / riemannZeta s - deriv (zetaApprox Q) s / zetaApprox Q s := by rw [he s hs]; ring
  rw [he']
  exact hn.2 s hs

/-- Error on the actual marked zero trace with analytic multiplicities. -/
theorem eulerTwoEdgeRowContour_trace_error {H : ℝ} (hH : RegularRowHeight H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |eulerTwoEdgeRowContour H n j - reflectedPrimeRowTrace H n j| ≤
        C * (Real.log (2 * (lastRowPrime n:ℝ)) / Real.sqrt (lastRowPrime n)) := by
  have he := eulerTwoEdgeRowContour_error hH
  simp_rw [reflectedXiRowContour_eq_trace (zero_le_one.trans hH.1) hH.2,eulerRowRate_eq] at he
  exact he

theorem eventually_eulerTwoEdgeRowContour_error_lt {H ε : ℝ} (hH : RegularRowHeight H) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, |eulerTwoEdgeRowContour H n j - reflectedXiRowContour H n j| < ε := by
  obtain ⟨C,_,hC⟩ := eulerTwoEdgeRowContour_error hH
  have hlim : Tendsto (fun n => C * eulerRowRate n) atTop (𝓝 0) := by
    simpa using eulerRowRate_tendsto_zero.const_mul C
  filter_upwards [hC,hlim.eventually (eventually_lt_nhds he)] with n hn hl j
  exact (hn j).trans_lt hl

private theorem fixedEulerTwoEdgeRowBound_iff_exact {H : ℝ} (hH : RegularRowHeight H) :
    FixedCofinalRowBound (eulerTwoEdgeRowContour H) ↔ FixedCofinalRowBound (reflectedXiRowContour H) := by
  apply fixedCofinalRowBound_congr
  refine ⟨1,?_⟩
  filter_upwards [eventually_eulerTwoEdgeRowContour_error_lt hH (show (0:ℝ)<1 by norm_num)] with n hn j
  exact (hn j).le

/-- Fixed regular height, with a one-sided row estimate on a cofinal
set of array sizes. -/
theorem fixedEulerTwoEdgeRowBound_iff_critical {H : ℝ} (hH : RegularRowHeight H) :
    FixedCofinalRowBound (eulerTwoEdgeRowContour H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 :=
  (fixedEulerTwoEdgeRowBound_iff_exact hH).trans (fixedReflectedXiRowContour_iff_critical (zero_le_one.trans hH.1) hH.2)

theorem unboundedRegularEulerTwoEdgeRows_iff_RH :
    (∀ H : ℝ, ∃ q : ℚ, H ≤ (q:ℝ) ∧ RegularRowHeight (q:ℝ) ∧
      FixedCofinalRowBound (eulerTwoEdgeRowContour (q:ℝ))) ↔ RiemannHypothesis := by
  rw [← unboundedRegularRationalXiRowContours_iff_RH]
  constructor
  · intro h H
    obtain ⟨q,hq,hreg,hb⟩ := h H
    exact ⟨q,hq,hreg,(fixedEulerTwoEdgeRowBound_iff_exact hreg).mp hb⟩
  · intro h H
    obtain ⟨q,hq,hreg,hb⟩ := h H
    exact ⟨q,hq,hreg,(fixedEulerTwoEdgeRowBound_iff_exact hreg).mpr hb⟩

/-- The arithmetic hypothesis uses only finite Euler sums, gamma factors,
primes and two integrals. At each fixed height the same selected arrays
must pass the top modulus and the one-sided row estimates. -/
theorem unboundedEulerTwoEdgeRows_iff_RH :
    (∀ H : ℝ, ∃ q : ℚ, H ≤ (q:ℝ) ∧ EulerTopAndRowsBound (q:ℝ) (eulerTwoEdgeRowContour (q:ℝ))) ↔
      RiemannHypothesis := by
  simp_rw [eulerTopAndRowsBound_iff]
  exact unboundedRegularEulerTwoEdgeRows_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eulerTwoEdgeRowContour_trace_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerTwoEdgeRowContour_trace_error

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.unboundedEulerTwoEdgeRows_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unboundedEulerTwoEdgeRows_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
