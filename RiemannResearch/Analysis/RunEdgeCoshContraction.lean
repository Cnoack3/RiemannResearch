import RiemannResearch.Analysis.RunEdgeCoshBudget
import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageOrigin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-rank contraction of the reflected mark

The loss from replacing cosh by exp matters at logarithmic tilts.
Keep the last included prime in the numerator and the first omitted
one in the denominator before applying the scalar logarithmic bound.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

theorem cubic_origin_cosh {T : ℝ} (hn : 0 < rows T) (ρ : ℂ) :
    max 1 (originAt .decreasing (rows T) ρ) ≤
      Real.cosh (|ρ.re-1/2| * lastLog (rows T)) := by
  let n := rows T
  let d := ρ.re-1/2
  let k := (n:ℝ)^(1/6:ℝ) * Real.sqrt (n^3:ℕ)
  let x := reflectedOrigin .decreasing n (n^3) d ρ.im
  let y := reflectedOrigin .decreasing n (n^3) 0 ρ.im
  let c := Real.cosh (|d| * lastLog n)
  have hn0 : 0 < n := hn
  have hm : 0 < n^3 := by positivity
  have hk : 0 < k := by unfold k; positivity
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  have he (j : ℕ) : row .orbit (n^3) d ρ.im j = row .pareto (n^3) 0 ρ.im j := by
    funext t
    simp only [row,step,View.amplitude,zero_mul,Real.cosh_zero,one_mul]
  have horb : field .orbit .decreasing n (n^3) d ρ.im 0 0 =
      field .pareto .decreasing n (n^3) 0 ρ.im 0 0 := by simp only [field,he]
  have hid : markedOriginScore .decreasing (rows T) ρ - originScore T ρ.im = k*(x-y) := by
    rw [markedOriginScore, originScore, ← field_orbit .decreasing (rows T) (mesh T) d]
    change field .pareto .decreasing n (n^3) d ρ.im 0 0 -
      field .orbit .decreasing n (n^3) d ρ.im 0 0 = _
    rw [horb, field_origin_reflected _ _ _ hm, field_origin_reflected _ _ _ hm]
    dsimp only [k,x,y]
    ring
  have hd := markedOriginScore_close_cosh hn ρ (le_refl _)
  rw [hid] at hd
  have hu : k*(x-y) ≤ k*(Real.sqrt 2*(c-1)) := by
    apply (le_abs_self _).trans
    apply hd.trans_eq
    change (n:ℝ)^(1/6:ℝ) * (Real.sqrt (n^3:ℕ) * (Real.sqrt 2 * (c-1))) = _
    exact (mul_assoc _ _ _).symm
  have hxy := le_of_mul_le_mul_left hu hk
  have hy : y ≤ Real.sqrt 2 :=
    (le_abs_self _).trans (reflectedOrigin_critical .decreasing hn0 hm ρ.im)
  apply max_le (Real.one_le_cosh _)
  change x / Real.sqrt 2 ≤ c
  exact (div_le_iff₀ hs).mpr (by linarith only [hxy,hy])

/-- A supporting line to log cosh, with the positive denominator cleared.
Apply the exponential tangent separately to the two reflected phases. -/
theorem log_cosh_support (x z : ℝ) :
    (Real.exp x - Real.exp (-x)) * (z-x) ≤
      (Real.exp x + Real.exp (-x)) *
        (Real.log (Real.cosh z) - Real.log (Real.cosh x)) := by
  have hx := zero_lt_one.trans_le (Real.one_le_cosh x)
  have hz := zero_lt_one.trans_le (Real.one_le_cosh z)
  have he (a b : ℝ) :
      Real.exp a * ((b-a+(Real.log (Real.cosh x)-Real.log (Real.cosh z)))+1) ≤
        Real.exp b * (Real.cosh x / Real.cosh z) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos a).le).trans_eq
    rw [Real.exp_add, ← mul_assoc, ← Real.exp_add, show a + (b-a) = b by ring,
      Real.exp_sub, Real.exp_log hx, Real.exp_log hz]
  have hid : (Real.exp z + Real.exp (-z)) * (Real.cosh x / Real.cosh z) =
      Real.exp x + Real.exp (-x) := by
    rw [show Real.exp z + Real.exp (-z) = 2 * Real.cosh z by rw [Real.cosh_eq]; ring,
      show Real.exp x + Real.exp (-x) = 2 * Real.cosh x by rw [Real.cosh_eq]; ring]
    field_simp
  linarith only [he x z, he (-x) (-z), hid]

theorem log_cosh_chord {d u : ℝ} (hd : 0 ≤ d) (hdu : d ≤ u) (H : ℝ) :
    Real.log (Real.cosh (d*H)) * u ≤ Real.log (Real.cosh (u*H)) * d := by
  have ha := log_cosh_support (d*H) 0
  rw [Real.cosh_zero,Real.log_one] at ha
  have hb := log_cosh_support (d*H) (u*H)
  apply le_of_mul_le_mul_left _ (add_pos (Real.exp_pos (d*H)) (Real.exp_pos (-(d*H))))
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hdu),
    mul_le_mul_of_nonneg_right hb hd]

/-- Exact deterministic cap at the outer endpoint, before any scalar relaxation. -/
def edgeCoshCap (n : ℕ) (u : ℝ) :=
  Real.log (Real.cosh (u * lastLog n)) / logCell (n^3) n 0

theorem passageDisplacement_chord {T u : ℝ} (hn : 0 < rows T)
    (ρ : ℂ) (hρ : |ρ.re-1/2| ≤ u) :
    passageDisplacement .decreasing (rows T) ρ * u ≤
      edgeCoshCap (rows T) u * |ρ.re-1/2| := by
  have h0 := abs_nonneg (ρ.re-1/2)
  have h := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (cubic_origin_cosh hn ρ)
  unfold passageDisplacement edgeCoshCap
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h (h0.trans hρ)).trans
      (log_cosh_chord h0 hρ _)) (cubicTopLog_pos _).le

/-- The linear loss follows from two scalar tangent inequalities. -/
theorem log_cosh_contraction {x H : ℝ} (hx : 0 ≤ x) (hH : 2*x ≤ H) :
    Real.log (Real.cosh x) ≤ x * H / (H+1) := by
  have h0 : 0 ≤ H := by linarith
  have hp : 0 < Real.cosh x := zero_lt_one.trans_le (Real.one_le_cosh _)
  have he : Real.cosh x / Real.exp x = (1 + Real.exp (-(2*x)))/2 := by
    rw [Real.cosh_eq, show -(2*x) = -x-x by ring, Real.exp_sub]
    field_simp
  have h := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos x))
  rw [Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp, he] at h
  have hneg : Real.exp (-(2*x)) ≤ 1/(2*x+1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
  calc
    _ ≤ x - x/(2*x+1) := by
      have hid : (1 + 1/(2*x+1))/2 - 1 = -(x/(2*x+1)) := by field_simp; ring
      linarith only [h,hneg,hid]
    _ ≤ x - x/(H+1) := sub_le_sub_left
      (div_le_div_of_nonneg_left hx (by positivity) (by linarith)) _
    _ = _ := by field_simp; ring

theorem edgeCoshCap_le {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    edgeCoshCap n u ≤ u * lastLog n / (lastLog n + 1) := by
  let H := lastLog n
  have hH : 0 < H := lastLog_pos _
  have hh : 2*(u*H) ≤ H := by linarith only [mul_le_mul_of_nonneg_right hu' hH.le]
  apply (div_le_iff₀ (cubicTopLog_pos n)).mpr
  apply (log_cosh_contraction (mul_nonneg hu hH.le) hh).trans
  calc
    _ = u * H / (H+1) * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lastLog_le_omitted hn) (by positivity)

/-- At every positive scheduled rank the readout contracts the geometric
displacement by at least a fraction 1/(H+1), H the last prime logarithm. -/
theorem passageDisplacement_cosh_contraction {T : ℝ} (hn : 0 < rows T)
    (ρ : ℂ) (hρ : |ρ.re-1/2| ≤ 1/2) :
    passageDisplacement .decreasing (rows T) ρ ≤
      |ρ.re-1/2| * lastLog (rows T) / (lastLog (rows T) + 1) := by
  have h := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (cubic_origin_cosh hn ρ)
  exact (div_le_div_of_nonneg_right h (cubicTopLog_pos _).le).trans
    (edgeCoshCap_le hn (abs_nonneg _) hρ)

#print axioms log_cosh_chord
#print axioms passageDisplacement_chord
#print axioms cubic_origin_cosh
#print axioms log_cosh_contraction
#print axioms passageDisplacement_cosh_contraction

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
