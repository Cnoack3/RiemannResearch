import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic coefficient cost at the Nyman projection

The scale and the endpoint constants come from
`RiemannResearch/NYMAN_OPTIMAL_TRIAL_COST.md`. Thresholds are strict so that
the lower-limit statement also handles divergence to positive infinity.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange

/-- Physical time cutoff for a trial of mass `M = 1 + ∑ ‖cᵢ‖`. -/
def logCutoff (M : ℝ) : ℝ := 2 * Real.log M + 2 * Real.log (Real.log M)

theorem mass_exp_neg_cutoff {M : ℝ} (hM : 1 < M) :
    M * Real.exp (-logCutoff M / 2) = (Real.log M)⁻¹ := by
  have h : -logCutoff M / 2 = -Real.log M + -Real.log (Real.log M) := by
    unfold logCutoff
    ring
  rw [h, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith),
    Real.exp_log (Real.log_pos hM)]
  field_simp

theorem logCutoff_div_log :
    Tendsto (fun M => logCutoff M / Real.log M) atTop (𝓝 2) := by
  have hl : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
  have hh := (hl.comp Real.tendsto_log_atTop).const_mul 2
  have ht : Tendsto (fun M : ℝ => 2 + 2 * (Real.log (Real.log M) / Real.log M)) atTop (𝓝 2) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).add hh
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  dsimp [logCutoff]
  field_simp [(Real.log_pos hM).ne'] <;> ring

/-- The convention in Mathlib is `P_j(1-2t)`. Reflecting the argument
gives the standard shifted polynomial `P_j(2t-1)`. -/
def normalizedShiftedLegendre (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 * (j : ℝ) + 1) * Polynomial.aeval (1 - t) (Polynomial.shiftedLegendre j)

theorem shiftedLegendre_endpoint (j : ℕ) :
    normalizedShiftedLegendre j 0 = Real.sqrt (2 * (j : ℝ) + 1) * (-1) ^ j := by
  have h0 : Polynomial.aeval (0 : ℝ) (Polynomial.shiftedLegendre j) = 1 := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]
  have h1 := Polynomial.shiftedLegendre_eval_symm j (1 : ℝ)
  simpa [normalizedShiftedLegendre, h0] using
    congrArg (fun x : ℝ => Real.sqrt (2 * (j : ℝ) + 1) * x) h1

theorem shiftedLegendre_endpoint_energy (m : ℕ) :
    ∑ j ∈ Finset.range m, (normalizedShiftedLegendre j 0)^2 = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, shiftedLegendre_endpoint, mul_pow,
      Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm m 2, pow_mul]
    push_cast
    norm_num
    ring

/-- Recover the exponential budget from a strict lower threshold, including
the proof that division by the trial excess is legitimate. -/
theorem eventually_exp_budget {M E : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hE : ∀ᶠ n in atTop, 0 ≤ E n)
    (h : ∀ᶠ n in atTop, c < Real.log (M n) * E n) :
    ∀ᶠ n in atTop, 0 < E n ∧ Real.exp (c / E n) ≤ M n := by
  filter_upwards [hM, hE, h] with n hm he hn
  have hp : 0 < E n := lt_of_le_of_ne he (by
    intro hz
    rw [← hz, mul_zero] at hn
    linarith)
  exact ⟨hp, ((Real.exp_le_exp.mpr ((div_lt_iff₀ hp).mpr hn).le).trans_eq
    (Real.exp_log hm))⟩

end RiemannResearch.RH.Burnol.Volterra.NymanRange
