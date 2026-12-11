import RiemannResearch.RH.SparseParetoZeroCountTransfer
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The limiting count law for selected actual occurrence labels

If C counts particles of the global sparse process in (0,1], then the limit
assigns mass E[choose(C,k)]/E[2^C] to k. These are the binomial masses
obtained by biasing C by 2^C and retaining each of its particles with
probability one half. The binomial transform is integrable at every complex
argument.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open OccupationLaw

private abbrev unitCount := count (Ioc (0 : ℝ) 1)

variable {L : Measure (Measure ℝ)} (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)

private theorem unitCount_power_integrable
    (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun c => r ^ unitCount c) L :=
  ((hL.sparse_count_identDistrib unitWindow_subset_box measurableSet_Ioc).comp
    (measurable_of_countable (fun n : ℕ => r ^ n))).integrable_iff.mpr
      (limitCount_power_integrable unitWindow_subset_box measurableSet_Ioc hr)

private theorem hasSum_binomial {K : Type*} [RCLike K] (n : ℕ) (z : K) :
    HasSum (fun k : ℕ => z ^ k * (n.choose k : K)) ((1 + z) ^ n) := by
  rw [add_comm (1 : K) z, add_pow]
  simp only [one_pow, mul_one]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hnk : n < k := by
    have hn : ¬ k < n + 1 := fun h => hk (Finset.mem_range.mpr h)
    omega
  rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, mul_zero]

private theorem integrated_binomial
    (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)
    {K : Type*} [RCLike K] (z : K) :
    HasSum (fun k : ℕ => z ^ k * ∫ c, ((unitCount c).choose k : K) ∂L)
      (∫ c, (1 + z) ^ unitCount c ∂L) := by
  let bound := fun k (c : Measure ℝ) => ‖z‖ ^ k * ((unitCount c).choose k : ℝ)
  have hs (c : Measure ℝ) := hasSum_binomial (unitCount c) ‖z‖
  have hb : Integrable (fun c : Measure ℝ => ∑' k, bound k c) L := by
    change Integrable (fun c => ∑' k, ‖z‖ ^ k * ((unitCount c).choose k : ℝ)) L
    simp_rw [(hs _).tsum_eq]
    exact unitCount_power_integrable hL (by linarith [norm_nonneg z])
  have h := hasSum_integral_of_dominated_convergence
    (μ := L) (F := fun k c => z ^ k * ((unitCount c).choose k : K)) bound
    (fun k => ((measurable_of_countable (fun n : ℕ => z ^ k * (n.choose k : K))).comp
      (measurable_count measurableSet_Ioc)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun c => by
      simp [bound, norm_mul, norm_pow, RCLike.norm_natCast])
    (Eventually.of_forall fun c => (hs c).summable) hb
    (Eventually.of_forall fun c => hasSum_binomial (unitCount c) z)
  simpa only [integral_const_mul] using h

private def selectionMoment (L : Measure (Measure ℝ)) (k : ℕ) : ℝ :=
  ∫ c, ((unitCount c).choose k : ℝ) ∂L

private def selectionDenominator (L : Measure (Measure ℝ)) : ℝ :=
  ∫ c, (2 : ℝ) ^ unitCount c ∂L

private theorem selectionDenominator_pos
    (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L) :
    0 < selectionDenominator L := by
  have hprob : IsProbabilityMeasure L := hL.1
  have h : (∫ _c, (1 : ℝ) ∂L) ≤ selectionDenominator L :=
    integral_mono (integrable_const _) (unitCount_power_integrable hL (by norm_num))
      (fun _ => one_le_pow₀ (by norm_num))
  have : (1 : ℝ) ≤ selectionDenominator L := by simpa using h
  exact zero_lt_one.trans_le this

private theorem selectionMoment_nonneg (k : ℕ) : 0 ≤ selectionMoment L k :=
  integral_nonneg fun _ => Nat.cast_nonneg _

private theorem normalized_binomial (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L) :
    HasSum (fun k => selectionMoment L k / selectionDenominator L) 1 := by
  have h : HasSum (selectionMoment L) (selectionDenominator L) := by
    have ht := integrated_binomial hL (1 : ℝ)
    simp only [one_pow, one_mul, one_add_one_eq_two] at ht
    convert ht using 1 <;> first | exact AddCommMonoid.ext rfl | rfl
  simpa only [div_self (selectionDenominator_pos hL).ne'] using h.div_const (selectionDenominator L)

/-- Count distribution obtained from a two-to-the-count bias followed by
independent binomial thinning with retention probability one half. -/
def globalSelectionCount (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L) : PMF ℕ := by
  let q := fun k : ℕ => selectionMoment L k / selectionDenominator L
  have hn (k : ℕ) : 0 ≤ q k :=
    div_nonneg (selectionMoment_nonneg k) (selectionDenominator_pos hL).le
  have hq : HasSum q 1 := normalized_binomial hL
  refine ⟨fun k => ENNReal.ofReal (q k), ?_⟩
  have he : (∑' k, ENNReal.ofReal (q k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hq.summable, hq.tsum_eq, ENNReal.ofReal_one]
  exact he ▸ ENNReal.summable.hasSum

theorem globalSelectionCount_apply (k : ℕ) :
    ((globalSelectionCount hL) k).toReal =
      (∫ c, ((count (Ioc (0 : ℝ) 1) c).choose k : ℝ) ∂L) /
        ∫ c, (2 : ℝ) ^ count (Ioc (0 : ℝ) 1) c ∂L := by
  change (ENNReal.ofReal (selectionMoment L k / selectionDenominator L)).toReal = _
  exact ENNReal.toReal_ofReal
    (div_nonneg (selectionMoment_nonneg k) (selectionDenominator_pos hL).le)

theorem globalSelectionCount_hasSum (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k * ((((globalSelectionCount hL) k).toReal : ℝ) : ℂ))
      ((∫ c, (1 + z) ^ count (Ioc (0 : ℝ) 1) c ∂L) /
        ∫ c, (2 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L) := by
  have hd : (∫ c, (2 : ℂ) ^ unitCount c ∂L) = (selectionDenominator L : ℂ) := by
    simp only [selectionDenominator, ← integral_complex_ofReal, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hc (k : ℕ) :
      (∫ c, ((unitCount c).choose k : ℂ) ∂L) = (selectionMoment L k : ℂ) := by
    simp only [selectionMoment, ← integral_complex_ofReal, Complex.ofReal_natCast]
  change HasSum _ ((∫ c, (1 + z) ^ unitCount c ∂L) / ∫ c, (2 : ℂ) ^ unitCount c ∂L)
  rw [hd]
  have h := (integrated_binomial hL z).div_const (selectionDenominator L : ℂ)
  simp only [hc, div_eq_mul_inv, mul_assoc] at h
  have he (k : ℕ) : z ^ k * (((globalSelectionCount hL k).toReal : ℝ) : ℂ) =
      z ^ k * ((selectionMoment L k : ℂ) * (selectionDenominator L : ℂ)⁻¹) := by
    rw [globalSelectionCount_apply]
    change z ^ k * ((selectionMoment L k / selectionDenominator L : ℝ) : ℂ) = _
    rw [Complex.ofReal_div, div_eq_mul_inv]
  simp only [he, div_eq_mul_inv]
  convert h using 1 <;> first | exact AddCommMonoid.ext rfl | rfl

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
