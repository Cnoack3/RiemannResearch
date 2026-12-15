import RiemannResearch.RH.CotangentBridge
import RiemannResearch.RH.ParetoProgressionDigamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reciprocal weights of reflected intervals of a positive real period

The digamma series and reflection formula are supplied by ParetoProgressionDigamma
and CotangentBridge (DLMF 5.5.4). The endpoints below may be real.
The Nyman application pairs intervals on which a balanced trial has constant loss.
-/
noncomputable section
namespace RiemannResearch.RH.Pareto

private theorem reciprocal_gap_series {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun k : ℕ => 1/((k : ℝ)*q+a) - 1/((k : ℝ)*q+b))
      (( (Complex.digamma ((b/q : ℝ) : ℂ)).re -
         (Complex.digamma ((a/q : ℝ) : ℂ)).re ) / q) := by
  have h := ((hasSum_reciprocal_difference_positive (div_pos ha hq)).sub
    (hasSum_reciprocal_difference_positive (div_pos hb hq))).mul_left (1/q)
  have scale (k : ℕ) (r : ℝ) :
      1/((k : ℝ)*q+r) = (1/q)*(1/((k : ℝ)+r/q)) := by
    rw [show (k : ℝ)*q+r = ((k : ℝ)+r/q)*q by field_simp]
    simp [div_eq_mul_inv, mul_comm]
  convert h using 1 <;> try rfl
  · funext k
    rw [scale k a, scale k b]
    ring
  · ring

/-- Total reciprocal-square mass of all copies of an interval and its
reflection. The two contributions are counted with multiplicity if they overlap. -/
theorem reflected_interval_mass {q a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbq : b < q) :
    HasSum (fun k : ℕ =>
      (1/((k : ℝ)*q+a) - 1/((k : ℝ)*q+b)) +
      (1/((k : ℝ)*q+(q-b)) - 1/((k : ℝ)*q+(q-a))))
      (Real.pi/q * (Real.cos (Real.pi*(a/q))/Real.sin (Real.pi*(a/q)) -
                    Real.cos (Real.pi*(b/q))/Real.sin (Real.pi*(b/q)))) := by
  have hb : 0 < b := ha.trans_le hab
  have hq : 0 < q := hb.trans hbq
  have h := (reciprocal_gap_series hq ha hb).add
    (reciprocal_gap_series hq (sub_pos.mpr hbq) (sub_pos.mpr (hab.trans_lt hbq)))
  have h₁ := re_digamma_reflection_real (div_pos ha hq) ((div_lt_one hq).2 (hab.trans_lt hbq))
  have h₂ := re_digamma_reflection_real (div_pos hb hq) ((div_lt_one hq).2 hbq)
  rw [show (q-b)/q = 1-b/q by field_simp,
      show (q-a)/q = 1-a/q by field_simp] at h
  convert h using 1
  linear_combination (1/q)*h₁ - (1/q)*h₂

/-- The exact loss on both unit boundary cells around every positive
multiple of q, for a balanced trial whose squared residual there is one. -/
theorem reflected_boundary_mass {q : ℝ} (hq : 2 ≤ q) :
    HasSum (fun k : ℕ => 1/(((k : ℝ)+1)*q-1) - 1/(((k : ℝ)+1)*q+1))
      (1 - Real.pi/q * (Real.cos (Real.pi*(1/q))/Real.sin (Real.pi*(1/q)))) := by
  have hq' : 0 < q := by linarith
  have h := reciprocal_gap_series (q := q) (a := q-1) (b := q+1) hq' (by linarith) (by linarith)
  rw [show (q-1)/q = 1-1/q by field_simp,
      show (q+1)/q = 1/q+1 by field_simp; ring,
      re_digamma_add_one (x := 1/q) (by positivity)] at h
  have hr := re_digamma_reflection_real (x := 1/q) (by positivity)
    ((div_lt_one hq').2 (by linarith))
  convert h using 1
  · funext k
    rw [show ((k : ℝ)+1)*q-1 = k*q+(q-1) by ring,
      show ((k : ℝ)+1)*q+1 = k*q+(q+1) by ring]
  · have hinv : 1 / (1 / q) = q := by simp
    have hone : q / q = 1 := div_self hq'.ne'
    rw [hinv]
    linear_combination -hr/q - hone

/--
info: 'RiemannResearch.RH.Pareto.reflected_interval_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_interval_mass
/--
info: 'RiemannResearch.RH.Pareto.reflected_boundary_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_boundary_mass

end RiemannResearch.RH.Pareto
