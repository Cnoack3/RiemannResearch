import RiemannResearch.Analysis.CountingTail
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-!
# Rounding the prime approximation to the inclusive zero count

Sources: Goldston, On the function S(T) in the theory of the Riemann
zeta-function, JNT 27 (1987), 149–177, Theorem 1, for the target residual.
Goldston–Montgomery's unit-support theorem as stated in arXiv:2310.01913
(1.3) motivates the two unit moments. These analytic inputs are explicit.
The rounding inequality and the transfer of limits are proved here.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23 ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.CountRounding
open CountingTail

def smooth (t : ℝ) : ℝ :=
  (t * Real.log t - t * (Real.log (2*Real.pi)+1)) / (2*Real.pi) + 7/8

def estimate (T t : ℝ) : ℝ :=
  smooth t - (∑ n ∈ Finset.Ioc 1 ⌊T⌋₊, vonMangoldt n * Real.sin (t * Real.log n) /
     (Real.sqrt n * Real.log n)) / Real.pi

def err (T t : ℝ) : ℝ := ((Ncount 0 t : ℝ) - estimate T t)^2

def D (T : ℝ) : ℝ := 2*Real.pi^2 * ((∫ t in Ioc (0:ℝ) T, err T t) / T)

def hits (T : ℝ) := {t : ℝ | round (estimate T t) = (Ncount 0 t : ℤ)}

def fraction (T : ℝ) : ℝ :=
  (volume.restrict (Ioc 0 T)).real (hits T) / T

theorem continuous_estimate (T : ℝ) : Continuous (estimate T) := by
  have hs : Continuous smooth :=
    ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).div_const _).add
      continuous_const
  unfold estimate
  fun_prop

theorem err_integrable (T U : ℝ) : IntegrableOn (err T) (Ioc 0 U) := by
  have hn : Monotone (fun t : ℝ => (Ncount 0 t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Ncount_mono le_rfl h)
  have hn2 : Monotone (fun t : ℝ => (Ncount 0 t : ℝ)^2) :=
    fun _ _ h => pow_le_pow_left₀ (by positivity) (hn h) 2
  have hf := continuous_estimate T
  have h : IntervalIntegrable (err T) volume 0 U := by
    have he : err T = fun t => (Ncount 0 t : ℝ)^2 -
        (Ncount 0 t : ℝ)*(2*estimate T t) + estimate T t ^ 2 := by
      funext t
      unfold err
      ring
    rw [he]
    exact ((hn2.intervalIntegrable).sub
      (hn.intervalIntegrable.mul_continuousOn (hf.const_mul 2).continuousOn)).add
        ((hf.pow 2).intervalIntegrable _ _)
  exact h.1

theorem hit_or_large (T t : ℝ) : t ∈ hits T ∨ 1/4 ≤ err T t := by
  by_cases h : |(Ncount 0 t : ℝ) - estimate T t| < 1/2
  · left
    change round (estimate T t) = (Ncount 0 t : ℤ)
    rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  · right
    unfold err
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (not_lt.mp h) 2
    rw [sq_abs] at h2
    linarith

theorem fraction_le_one (T : ℝ) : fraction T ≤ 1 := by
  unfold fraction
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have h : μ.real (hits T) ≤ max T 0 := by
    have hm := measureReal_mono (μ:=μ) (subset_univ (hits T))
    rw [show μ.real univ = volume.real (Ioc 0 T) by simp [μ, measureReal_def],
      Real.volume_real_Ioc, sub_zero] at hm
    exact hm
  by_cases ht : 0 < T
  · rw [div_le_iff₀ ht, one_mul]
    simpa [μ, max_eq_left ht.le] using h
  · exact (div_nonpos_of_nonneg_of_nonpos measureReal_nonneg (not_lt.mp ht)).trans zero_le_one

theorem rounding_inequality {T : ℝ} (ht : 0 < T) :
    1 - 2 / Real.pi^2 * D T ≤ fraction T := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let bad := {t | 1/4 ≤ err T t}
  have hall : hits T ∪ bad = univ :=
    eq_univ_of_forall (hit_or_large T)
  have hu : μ.real univ = T := by
    rw [show μ.real univ = volume.real (Ioc 0 T) by simp [μ, measureReal_def],
      Real.volume_real_Ioc, sub_zero, max_eq_left ht.le]
  have hm := measureReal_union_le (μ:=μ) (hits T) bad
  rw [hall,hu] at hm
  have hb : 1/4 * μ.real bad ≤ ∫ t, err T t ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun t => sq_nonneg _)) (err_integrable T T) _
  have he : 2 / Real.pi^2 * D T = 4 * (∫ t, err T t ∂μ) / T := by
    unfold D μ
    field_simp [Real.pi_ne_zero]
    ring
  rw [he, fraction]
  change 1 - 4 * (∫ t, err T t ∂μ) / T ≤ μ.real (hits T) / T
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht]
  linarith only [hm,hb]


/-- At finite height the analytic discrepancy enters with its sign. -/
theorem rounding_with_remainder {T : ℝ} (ht : 9 ≤ T) :
    1 - 2 / Real.pi^2 * ((D T - spectral T) +
      (tent T 0 * (Real.pi^2/6) - right T 0)) ≤ fraction T := by
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_
    (by positivity : 0 ≤ 2 / Real.pi^2)) 1) (rounding_inequality (by linarith : 0 < T))
  linarith only [spectral_bound ht]

/-- Goldston's mean-square approximation at the full height cutoff.
The hypothesis concerns an explicit prime polynomial and the actual form factor. -/
def GoldstonResidual : Prop :=
  Tendsto (fun T => D T - spectral T) atTop (𝓝 0)

/-- The two integrated consequences of the classical support-one asymptotic. -/
def UnitMoments : Prop :=
  Tendsto (fun T => tent T 0) atTop (𝓝 (4/3)) ∧
  Tendsto (fun T => right T 0) atTop (𝓝 (1/3))

theorem transfer_limit (f : ℝ → ℝ) {c : ℝ} (hf : Tendsto f atTop (𝓝 c))
    (h : ∀ᶠ T in atTop, D T ≤ f T) :
    1 - 2 / Real.pi^2 * c ≤ liminf fraction atTop := by
  have hl : Tendsto (fun T => 1 - 2 / Real.pi^2 * f T) atTop
      (𝓝 (1 - 2 / Real.pi^2 * c)) := tendsto_const_nhds.sub (hf.const_mul _)
  rw [← hl.liminf_eq]
  refine liminf_le_liminf ?_ ?_ (isCoboundedUnder_ge_of_le _ fraction_le_one)
  · filter_upwards [h, eventually_gt_atTop (0:ℝ)] with T hT ht
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hT (by positivity :
      0 ≤ 2 / Real.pi^2)) 1) (rounding_inequality ht)
  · refine ⟨1 - 2 / Real.pi^2 * c - 1, eventually_map.mpr ?_⟩
    exact (hl.eventually (lt_mem_nhds (by linarith))).mono fun _ h' => h'.le

/-- The limiting lower fraction of heights on which rounding recovers N exactly.
The two analytic inputs are stated separately, with no global pair law. -/
theorem rounding_bound (hg : GoldstonResidual) (hm : UnitMoments) :
    5/9 + 2/(3*Real.pi^2) ≤ liminf fraction atTop := by
  let f := fun T => D T - spectral T + (tent T 0 * (Real.pi^2/6) - right T 0)
  have hf : Tendsto f atTop (𝓝 (0 + (4/3 * (Real.pi^2/6) - 1/3))) :=
    hg.add ((hm.1.mul_const _).sub hm.2)
  have h : ∀ᶠ T in atTop, D T ≤ f T := by
    filter_upwards [eventually_ge_atTop (9:ℝ)] with T ht
    unfold f
    linarith only [spectral_bound ht]
  refine le_trans (le_of_eq ?_) (transfer_limit f hf h)
  field_simp [Real.pi_ne_zero]
  ring

theorem rounding_of_D (h : Tendsto D atTop (𝓝 1)) :
    1 - 2/Real.pi^2 ≤ liminf fraction atTop := by
  simpa using transfer_limit D h (Eventually.of_forall (fun _ => le_rfl))

theorem D_limit_iff (hg : GoldstonResidual) :
    Tendsto D atTop (𝓝 1) ↔ Tendsto spectral atTop (𝓝 1) := by
  constructor
  · intro h
    simpa only [sub_zero, sub_sub_cancel] using h.sub hg
  · intro h
    simpa only [zero_add, sub_add_cancel] using hg.add h

#print axioms rounding_inequality
#print axioms rounding_bound
#print axioms D_limit_iff

end RiemannResearch.Analysis.CountRounding
