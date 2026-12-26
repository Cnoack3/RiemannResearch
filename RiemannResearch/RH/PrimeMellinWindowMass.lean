import RiemannResearch.RH.ParetoResiduePhysicalAsymptotic
import RiemannResearch.RH.ParetoPrimeFeatureEscape
import RiemannResearch.RH.RamanujanWeakConvergence
import RiemannResearch.Analysis.HilbertWeakNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weakly null family with persistent Mellin-window mass

In the Nyman–Beurling step-function coordinates, scale each prime residue
by the square root of its conductor. The scaled vectors are weakly null.
On the unscaled critical line their magnitudes approach the zeta envelope.
The bounded window restriction of the Mellin map therefore need not be
compact, despite the global Plancherel identity. See the accompanying note
for the operator consequence. No assertion about a microscopic limit is used.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.Pareto
open RiemannResearch.Analysis.HilbertWeakNorm
open RiemannResearch.RH.RamanujanWeakConvergence
open RiemannResearch.RH.ArithmeticCumulative
open MellinFrequency

def scaledGenerator (p : ℕ) : ThresholdHilbert :=
  Real.sqrt (p : ℝ) • actualPrimeGenerator p

theorem scaledGenerator_weak : InnerWeakTendsto scaledGenerator atTop 0 := by
  refine pareto_innerWeak_of_bounded_pointwise scaledGenerator 0
    ?_ (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) ?_
  · intro n _
    have hz : hilbertSequence (0 : ThresholdHilbert) n = 0 := by
      change hilbertSequenceLinear (0 : ThresholdHilbert) n = 0
      rw [map_zero]
      rfl
    rw [hz]
    have ht : Tendsto (fun p : ℕ => Real.sqrt (p : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    apply ((tendsto_const_nhds (x := (n : ℝ))).div_atTop ht).congr'
    filter_upwards [eventually_gt_atTop n] with p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le n).trans_lt hp
    rw [scaledGenerator, hilbertSequence_smul, actualPrimeGenerator_sequence, Pi.smul_apply,
      smul_eq_mul, residueFraction, Nat.mod_eq_of_lt hp]
    rw [div_eq_iff (Real.sqrt_pos.2 hp').ne', mul_right_comm, ← pow_two, Real.sq_sqrt hp'.le]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
    rw [scaledGenerator, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [(actualPrimeGenerator_scaled_norm_bounds p hp).1,
      show (0 : ℝ) ≤ 1 / p by positivity]

/-- Uniform in t. This estimate is on the fixed line, before unfolding. -/
theorem scaledGenerator_modulus (p : ℕ) (hp : 0 < p) (t : ℝ) :
    |‖paretoMellin (scaledGenerator p) (criticalPoint t)‖ -
      ‖riemannZeta (criticalPoint t) / criticalPoint t‖| ≤
        (1 / Real.sqrt p) * ‖riemannZeta (criticalPoint t) / criticalPoint t‖ := by
  let s := criticalPoint t
  let w := (p : ℂ) ^ (-s)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hw : ‖w‖ ^ 2 = 1 / (p : ℝ) := by
    dsimp only [w,s]
    rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ hpC,
      Complex.norm_natCast_cpow_of_pos hp]
    rw [Complex.add_re, Complex.neg_re, criticalPoint_re]
    norm_num [Real.rpow_neg_one, one_div]
  have h1 : Real.sqrt p * ‖w‖ = 1 := by
    have h2 : (Real.sqrt p * ‖w‖)^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hpR.le, hw]
      field_simp
    nlinarith [show 0 ≤ Real.sqrt p * ‖w‖ by positivity]
  have hs : s ≠ 0 := criticalPoint_ne_zero t
  have hM : paretoMellin (actualPrimeGenerator p) s =
      (1 / (p : ℂ) - w) * (riemannZeta s / s) := by
    apply mul_left_cancel₀ hs
    rw [actualPrimeGenerator_mellin_zeta p hp s (by simp [s]) (criticalPoint_ne_one t)]
    dsimp only [w]
    field_simp [hs]
  have hb := abs_norm_sub_norm_le (w - 1 / (p : ℂ)) w
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, norm_one, Complex.norm_natCast,
    norm_sub_rev w] at hb
  have hu : Real.sqrt p * (1 / (p : ℝ)) = 1 / Real.sqrt p := by
    field_simp
    <;> rw [Real.sq_sqrt hpR.le]
  change |‖paretoMellin (scaledGenerator p) s‖ - ‖riemannZeta s / s‖| ≤ _
  rw [scaledGenerator, paretoMellin_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hM, norm_mul, ← mul_assoc, ← sub_one_mul, abs_mul,
    abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (p : ℝ))
  rw [hu] at hh
  rw [← abs_of_nonneg (Real.sqrt_nonneg (p : ℝ)), ← abs_mul] at hh
  simpa only [mul_sub, h1, abs_of_nonneg (Real.sqrt_nonneg (p : ℝ))] using hh

/-- Every prime at least five retains at least a quarter of the local
zeta-envelope energy on every fixed measurable frequency window. -/
theorem scaledGenerator_window (p : ℕ) (hp : p.Prime) (hp4 : 4 ≤ p) (W : Set ℝ) :
    (∫ t in W, ‖riemannZeta (criticalPoint t) / criticalPoint t‖^2) / 4 ≤
      ∫ t in W, ‖paretoMellin (scaledGenerator p) (criticalPoint t)‖^2 := by
  have he : scaledGenerator p =
      (Real.sqrt p * ‖actualPrimeGenerator p‖) • actualPrimeUnit p := by
    rw [actualPrimeUnit, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (actualPrimeGenerator_ne_zero hp)), mul_one]
    rfl
  have hi : Integrable (fun t => ‖paretoMellin (scaledGenerator p) (criticalPoint t)‖^2) := by
    rw [he]
    simp_rw [paretoMellin_smul, norm_smul, mul_pow]
    exact (actualPrimeUnit_mellin_integrable hp).const_mul _
  rw [← integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hi.integrableOn ?_
  filter_upwards with t
  have hd : (2 : ℝ) ≤ Real.sqrt p :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hp4)
  have h := (abs_le.mp (scaledGenerator_modulus p hp.pos t)).1
  have hb : 1 / Real.sqrt p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
  have h' := mul_le_mul_of_nonneg_right hb (norm_nonneg
    (riemannZeta (criticalPoint t) / criticalPoint t))
  have hh : ‖riemannZeta (criticalPoint t) / criticalPoint t‖ / 2 ≤
      ‖paretoMellin (scaledGenerator p) (criticalPoint t)‖ := by linarith
  convert pow_le_pow_left₀ (by positivity) hh 2 using 1
  ring

#print axioms scaledGenerator_weak
#print axioms scaledGenerator_window

end RiemannResearch.RH.Pareto
