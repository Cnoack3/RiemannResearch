import RiemannResearch.Analysis.FZTaperFourthMoment
import RiemannResearch.Analysis.FZProgressionMoment
import RiemannResearch.Analysis.ActualZetaSquareResidualBound
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Tactic

/-!
# Symmetric intervals for the mollified critical product
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open scoped ComplexConjugate

theorem critical_taper_continuous (X : ℕ) :
    Continuous (fun t => flatMollifier 1 X (linePoint t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (flat_analytic 1 X _).continuousAt.comp (by unfold linePoint; fun_prop)

theorem critical_product_continuous (X : ℕ) : Continuous (taperProduct X) :=
  InghamMollifier.continuous_critical_zeta.mul (critical_taper_continuous X)

theorem zeta_fourth_symmetric :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2,
      (∫ t in -T..T, ‖riemannZeta (linePoint t)‖ ^ 4) ≤ C * T * (Real.log T) ^ 4 := by
  obtain ⟨C,hc,hC⟩ := exists_actual_zeta_fourth_moment_bound
  have he (t : ℝ) : ‖riemannZeta (linePoint (-t))‖ = ‖riemannZeta (linePoint t)‖ := by
    have hn : linePoint t ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num [linePoint] at this
    rw [show linePoint (-t) = conj (linePoint t) by simp [linePoint, map_ofNat],
      riemannZeta_conj hn, Complex.norm_conj]
  let f := fun t => ‖riemannZeta (linePoint t)‖ ^ 4
  have h : Continuous f := InghamMollifier.continuous_critical_zeta.norm.pow 4
  refine ⟨2*C, by positivity, ?_⟩
  intro T ht
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := T) f
  simp only [f, neg_zero, he] at hneg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-T) 0) (h.intervalIntegrable 0 T)]
  change (∫ t in (0 : ℝ)..T, f t) = (∫ t in -T..0, f t) at hneg
  rw [← hneg]
  have h' : (∫ t in (0 : ℝ)..T, f t) ≤ C * T * (Real.log T)^4 := hC T ht
  linarith

theorem taper_mean_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {X : ℕ}, 2 ≤ T → 1 < X → (X : ℝ)^2 ≤ T →
      (∫ t in -T..T, ‖taperProduct X t‖ ^ 2) ≤
        C * T * (1 + Real.log T)^2 * (1 + Real.log X)^2 := by
  obtain ⟨C,hc,hC⟩ := zeta_fourth_symmetric
  let D := 12 * Real.sqrt (2 * π) * Real.exp (1 / 2 : ℝ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨C + 48*D, by positivity, ?_⟩
  intro T X ht hx hX
  have ht' : 0 < T := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ T)
  have hm := Real.log_nonneg (show 1 ≤ (X : ℝ) by exact_mod_cast hx.le)
  let a := 1 + Real.log T
  let b := 1 + Real.log X
  let f := fun t => ‖riemannZeta (linePoint t)‖
  let g := fun t => ‖flatMollifier 1 X (linePoint t)‖
  let p := fun t => ‖taperProduct X t‖^2
  have hf : Continuous f := InghamMollifier.continuous_critical_zeta.norm
  have hg : Continuous g := (critical_taper_continuous X).norm
  have hp : Continuous p := (critical_product_continuous X).norm.pow 2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hft : (∫ t in -T..T, f t ^ 4) ≤ C*T*a^4 :=
    (hC T ht).trans (by unfold a; gcongr; linarith)
  have hgt : (∫ t in -T..T, g t ^ 4) ≤ 48*D*T*b^4 := by
    refine (taper_fourth_interval hx (show -T ≤ T by linarith)).trans ?_
    calc
      _ ≤ D * (3 * T) * (2*b)^4 := by
        unfold D b
        gcongr <;> linarith
      _ = _ := by ring
  have hgf : Continuous (fun t => b^4 * f t ^ 4) := continuous_const.mul (hf.pow _)
  have hfg : Continuous (fun t => a^4 * g t ^ 4) := continuous_const.mul (hg.pow _)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    ((continuous_const.mul hp : Continuous (fun t => a^2*b^2*p t)).intervalIntegrable _ _)
    ((hgf.add hfg).intervalIntegrable _ _) (by
      intro t _
      have he : p t = (f t * g t)^2 := by simp [p, f, g, taperProduct]
      simp only [Pi.mul_apply, Pi.add_apply, he]
      nlinarith only [sq_nonneg (b^2*f t^2-a^2*g t^2), sq_nonneg (a*b*f t*g t)])
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hgf.intervalIntegrable _ _) (hfg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ (show 0 < a^2*b^2 by positivity)
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left hft (by positivity : 0 ≤ b^4))
    (mul_le_mul_of_nonneg_left hgt (by positivity : 0 ≤ a^4))).trans_eq ?_)
  change _ = a^2*b^2*((C+48*D)*T*a^2*b^2)
  ring

#print axioms taper_mean_interval


end RiemannResearch.Analysis.FZInterval
