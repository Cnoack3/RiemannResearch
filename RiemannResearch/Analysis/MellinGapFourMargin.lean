import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# A strict real logarithmic margin for the gap-four endpoint

Neither primality nor arithmetic distribution hypotheses are needed.
-/
namespace RiemannResearch.Analysis.TwinMellinWindow
/- Mixed Research Program, paper-443. -/
theorem log_quadratic_strict {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    t + t^2/2 < -Real.log (1-t) := by
  let f : ℝ → ℝ := fun x => -Real.log (1-x) - (x + x^2/2)
  have hd (x : ℝ) (hx : x < 1) :
      HasDerivAt f ((-(0-1)/(1-x)) - (1 + (2*x)/2)) x := by
    have ha := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log
      (by linarith : 1-x ≠ 0)).neg
    have hb := (hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const (2:ℝ))
    have hc := ha.sub hb
    change HasDerivAt f _ x at hc
    simpa [neg_div] using hc
  have hm : StrictMonoOn f (Set.Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · intro x hx
      exact (hd x (lt_of_le_of_lt hx.2 hu)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h : x < 1 := hx.2.trans hu
      rw [(hd x h).deriv]
      apply sub_pos.mpr
      rw [lt_div_iff₀ (by linarith : 0 < 1-x)]
      nlinarith [sq_pos_of_pos hx.1]
  have h := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  simpa [f, sub_pos] using h

theorem gap_four_log_margin {Y p q : ℝ} (hY : 0 < Y) (hp : Y ≤ p)
    (hq : q = p+4) (hupper : q ≤ 9*Y/8) :
    512/81 < Y*(Y*(Real.log q-Real.log p)-32/9) - (256/81)*(9*Y/8-q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have h := log_quadratic_strict (t:=4/q) (by positivity)
    ((div_lt_iff₀ hq0).mpr (by linarith))
  rw [show 1-4/q=p/q by field_simp; linarith,
      Real.log_div hp0.ne' hq0.ne'] at h
  have hid : Y*(Y*(4/q+(4/q)^2/2)-32/9)-(256/81)*(9*Y/8-q) =
      4*(9*Y-8*q)^2/(81*q)+8*(Y/q)^2 := by field_simp; ring
  have hb : 8/9 ≤ Y/q := (le_div_iff₀ hq0).mpr (by linarith)
  have hs : 512/81 ≤ 8*(Y/q)^2 := by nlinarith
  have hz : 0 ≤ 4*(9*Y-8*q)^2/(81*q) := by positivity
  have ht := mul_lt_mul_of_pos_left h (sq_pos_of_pos hY)
  linarith only [hid, hs, hz, ht]
end RiemannResearch.Analysis.TwinMellinWindow

#print axioms RiemannResearch.Analysis.TwinMellinWindow.log_quadratic_strict
#print axioms RiemannResearch.Analysis.TwinMellinWindow.gap_four_log_margin
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.log_quadratic_strict,
      ``RiemannResearch.Analysis.TwinMellinWindow.gap_four_log_margin] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
