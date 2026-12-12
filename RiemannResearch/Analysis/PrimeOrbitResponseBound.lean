import RiemannResearch.Analysis.PrimeOrbitResponse
import RiemannResearch.Analysis.PrimeOrbitCovarianceMass

/-!
# Canonical quantitative compact-prime covariance response

The Hilbert--Schmidt regularity hypothesis gives operator-norm convergence to
the explicitly assembled nuclear response.  The arithmetic and zero-counting
normalization errors are retained separately in a single explicit budget.

Source: the covariance estimates at repository commit
61692002115ff281a0676876b347c08a72ba798f and the subsequent actual-operator
spectral construction.  The present module identifies the two constructions.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactGaugeOrbitLaw
open Z07EmpiricalFMZ HilbertNuclear PrimeTorusHaar PoissonHaar

variable {h : HilbertSpace} {B : Operator}

/-- The operator-norm limit has the same entries as the canonical nuclear
response, so the two constructions agree under the weaker squared-entry
summability assumption. -/
theorem response_eq_canonical (hc : Tendsto (logOp h) atTop (𝓝 B)) :
    B = responseOperator h := by
  apply response_eq_of_entries hc
  intro i j
  simpa only [responseEntry] using responseOperator_entry h i j

theorem canonical_response (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) :
    Tendsto (logOp h) atTop (𝓝 (responseOperator h)) := by
  obtain ⟨B,hb,_⟩ := exists_response h hs
  simpa only [response_eq_canonical hb] using hb

/-- The canonical logarithmic response is bounded uniformly over the profile
by four times its squared Hilbert norm. -/
theorem responseOperator_norm_le (h : HilbertSpace) :
    ‖responseOperator h‖ ≤ 4 * ‖h‖ ^ 2 := by
  have hb := (opNorm_le_traceNorm (responseOperator h)).trans
    (responseOperator_traceNorm_le h)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

theorem responseOperator_diagonal (h : HilbertSpace) (i : Index) :
    responseOperator h (unitVec i) i = 0 := by
  rw [responseOperator_entry]
  simp [responseEntry,blockResponse,centeredPoissonMultiplier]

/-- This budget retains both the arithmetic Hilbert--Schmidt remainder and
the exact change from count normalization to logarithmic normalization. -/
def responseError (h : HilbertSpace) (K T : ℝ) : ℝ :=
  |scale T| * (|K * horizontalLogRate T| *
    Real.sqrt (∑' ij, weightedEntryMass h ij)) +
  |scale T - 2 * Real.pi| * (4 * ‖h‖ ^ 2 / (2 * Real.pi))

theorem responseError_nonneg (h : HilbertSpace) (K T : ℝ) :
    0 ≤ responseError h K T := by
  unfold responseError
  positivity

theorem responseError_tendsto_zero (h : HilbertSpace) (K : ℝ) :
    Tendsto (responseError h K) atTop (𝓝 0) := by
  unfold responseError
  have hscale : Tendsto scale atTop (𝓝 (2 * Real.pi)) := height_log_div_count
  have hrate : Tendsto (fun T : ℝ => |K * horizontalLogRate T|) atTop (𝓝 0) := by
    simpa only [mul_zero,abs_zero] using
      (horizontalLogRate_tendsto_zero.const_mul K).abs
  have hfirst := hscale.abs.mul
    (hrate.mul_const (Real.sqrt (∑' ij, weightedEntryMass h ij)))
  have hsecond := ((hscale.sub_const (2 * Real.pi)).abs).mul_const
    (4 * ‖h‖ ^ 2 / (2 * Real.pi))
  simpa only [responseError,zero_mul,mul_zero,sub_self,abs_zero,add_zero] using
    hfirst.add hsecond

/-- A quantitative operator-norm error with no unnamed limiting operator
constant.  Only the squared arithmetic-entry mass is required. -/
theorem canonical_response_error (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ‖logOp h T - responseOperator h‖ ≤ responseError h K T := by
  obtain ⟨B,hb,C,hBC,K,hK,hbound⟩ := exists_response h hs
  have he : B = responseOperator h := response_eq_canonical hb
  have hc : 0 < 2 * Real.pi := by positivity
  have hnorm : (2 * Real.pi) * ‖C‖ = ‖responseOperator h‖ := by
    rw [← he,hBC,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have hC : ‖C‖ ≤ 4 * ‖h‖ ^ 2 / (2 * Real.pi) := by
    apply (le_div_iff₀ hc).mpr
    calc
      ‖C‖ * (2 * Real.pi) = (2 * Real.pi) * ‖C‖ := mul_comm _ _
      _ = ‖responseOperator h‖ := hnorm
      _ ≤ 4 * ‖h‖ ^ 2 := responseOperator_norm_le h
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with T hT
  rw [he] at hT
  exact hT.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hC (abs_nonneg _)))

end RiemannResearch.Analysis.PrimeOrbitCovariance
