import RiemannResearch.Analysis.ReflectedPassageMovingTail
import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive coupled moments of the two origin fields

Source: Chapter 04, "Which moments detect a fixed pair", and the 15 December
2026 passage moment note. The finite log-rate estimate retains multiplicities,
the exact normalization, and the half from the hyperbolic cosine. Both fields
are evaluated on the very same zero. No zero-free half-plane is used.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine

namespace PassageMoment

def top (n : ℕ) := logCell (n ^ 3) n 0

theorem top_pos (n : ℕ) : 0 < top n := cubicTopLog_pos n

def gap (ρ : ℂ) : ℝ := 1/2 - |ρ.re-1/2|

theorem gap_pos {T : ℝ} {ρ : ℂ} (h : ρ ∈ ActualZeroOrdinate.cutoff T) : 0 < gap ρ :=
  sub_pos.mpr (displacement_lt_half h)

def excess (o : RowOrder) (n : ℕ) (ρ : ℂ) : ℝ :=
  max 0 (originAt o n ρ - reflectedOrigin o n (n ^ 3) 0 ρ.im / Real.sqrt 2)

theorem excess_eq_fields (o : RowOrder) {n : ℕ} (hn : 0 < n) (ρ : ℂ) :
    excess o n ρ = max 0 ((field .pareto o n (n ^ 3) (ρ.re-1/2) ρ.im 0 0 -
      field .orbit o n (n ^ 3) (ρ.re-1/2) ρ.im 0 0) / edgeScale n) := by
  have ho : field .orbit o n (n ^ 3) (ρ.re-1/2) ρ.im 0 0 =
      field .pareto o n (n ^ 3) 0 ρ.im 0 0 := by
    have hr (j : ℕ) : row .orbit (n ^ 3) (ρ.re-1/2) ρ.im j =
        row .pareto (n ^ 3) 0 ρ.im j := by
      funext t
      simp only [row, step, View.amplitude, zero_mul, Real.cosh_zero, one_mul]
    simp only [field, hr]
  rw [ho, field_origin_reflected _ _ _ (by positivity),
    field_origin_reflected _ _ _ (by positivity)]
  unfold excess originAt edgeScale
  congr 1
  have h : 0 < (n : ℝ) ^ (1/6 : ℝ) := by positivity
  have hs : 0 < Real.sqrt ((n ^ 3 : ℕ) : ℝ) := by positivity
  field_simp
  ring

private theorem step_half {n : ℕ} (hn : 0 < n) (j : Fin n) (r : ℕ) (hr : r < 3 * n ^ 3)
    (d γ : ℝ) :
    |step .pareto (n ^ 3) j r d γ - step .pareto (n ^ 3) j r 0 γ| ≤
      Real.sqrt 2 * (Real.exp (|d| * top n) / 2) := by
  have hl : 0 ≤ logCell (n ^ 3) j r :=
    Real.log_nonneg (by exact_mod_cast (orderedPrime (j.val * (3 * n ^ 3) + r)).property.one_le)
  have hu : logCell (n ^ 3) j r ≤ top n :=
    (row_le_lastLog j hr).trans (lastLog_le_omitted hn)
  have hc : |Real.cosh (d * logCell (n ^ 3) j r) - 1| ≤ Real.exp (|d| * top n) / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)), ← Real.cosh_abs,
      abs_mul, abs_of_nonneg hl, Real.cosh_eq]
    have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (abs_nonneg d))
    have h₂ := Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (abs_nonneg d) hl))
    rw [Real.exp_zero] at h₂
    linarith
  have hx : |primeStep (n ^ 3) j r γ| ≤ Real.sqrt 2 := by
    unfold primeStep
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
  simp only [step, View.amplitude, zero_mul, Real.cosh_zero]
  rw [← sub_mul, abs_mul, mul_comm (Real.sqrt 2)]
  exact mul_le_mul hc hx (abs_nonneg _) (by positivity)

theorem excess_le_half (o : RowOrder) {n : ℕ} (hn : 0 < n) (ρ : ℂ) :
    excess o n ρ ≤ Real.exp (|ρ.re - 1/2| * top n) / 2 := by
  let m := n ^ 3
  let X (d : ℝ) (i : Fin n) (r : ℕ) := step .pareto m (o.index i) r d ρ.im
  let d := ρ.re - 1/2
  let B := Real.exp (|d| * top n) / 2
  let D := Real.sqrt 2 * B
  have hm : 0 < m := by unfold m; positivity
  have hs : 0 < Real.sqrt (m : ℝ) := by positivity
  have hD : 0 ≤ D := by unfold D B; positivity
  have hr (i : Fin n) (u z : ℝ) (huz : u ≤ z) :
      |(Cells.row m (X d) i z - Cells.row m (X d) i u) -
        (Cells.row m (X 0) i z - Cells.row m (X 0) i u)| ≤
        Real.sqrt m * D * (z-u) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left huz 1) (Nat.cast_nonneg (α := ℝ) m)
    have hmass : (∑ r ∈ Finset.range (3*m), (Cells.overlap m r z - Cells.overlap m r u)) ≤
        (m:ℝ)*(z-u) := by
      apply (sum_clipped_increment_le _ h).trans
      exact le_of_eq (by ring)
    rw [Cells.row_increment_difference, abs_div, abs_of_nonneg hs.le]
    apply (div_le_iff₀ hs).mpr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ r ∈ Finset.range (3*m), D * (Cells.overlap m r z - Cells.overlap m r u) := by
        apply Finset.sum_le_sum
        intro r hr
        have hdiff : 0 ≤ Cells.overlap m r z - Cells.overlap m r u := by
          apply sub_nonneg.mpr
          unfold Cells.overlap
          gcongr
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_right
          (step_half hn (o.index i) r (Finset.mem_range.mp hr) d ρ.im) hdiff
      _ ≤ D * ((m:ℝ)*(z-u)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hmass hD
      _ = _ := by
        linear_combination (D*(z-u)) * (Real.sq_sqrt (Nat.cast_nonneg m)).symm
  have hb := passage_stability_of_increment_bound hn _ _ (Cells.continuous_row m (X d))
    (Cells.continuous_row m (X 0)) (a := 0) (b := 1) (ε := Real.sqrt m * D)
    zero_le_one (fun i u z _ huz _ => hr i u z huz)
  rw [sub_zero, mul_one] at hb
  apply max_le (by positivity)
  change passage (Cells.row m (X d)) 0 1 / Real.sqrt m / Real.sqrt 2 -
    passage (Cells.row m (X 0)) 0 1 / Real.sqrt m / Real.sqrt 2 ≤ B
  rw [← sub_div, ← sub_div]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  apply (div_le_iff₀ hs).mpr
  exact (le_abs_self _).trans (hb.trans_eq (by unfold D; ring))

def rate (o : RowOrder) (n : ℕ) (T p : ℝ) : ℝ :=
  Real.log (1 + (realSum T (fun ρ => excess o n ρ ^ p) / (Ncount 0 T : ℝ)) ^ (1/p)) / top n

def mass (T s : ℝ) : ℝ := realSum T (fun ρ => Real.exp (-s * gap ρ))

theorem sum_le_mass (o : RowOrder) {n : ℕ} (hn : 0 < n) (T : ℝ) {p : ℝ} (hp : 0 < p) :
    realSum T (fun ρ => excess o n ρ ^ p) ≤
      Real.exp (p * (top n / 2 - Real.log 2)) * mass T (p * top n) := by
  unfold mass
  rw [realSum, realSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (Real.rpow_le_rpow (le_max_left 0 _) (excess_le_half o hn ρ) hp.le).trans_eq ?_
  have he : Real.exp (|ρ.re - 1/2| * top n) / 2 =
      Real.exp (|ρ.re - 1/2| * top n - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [he, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  unfold gap
  ring

/-- Transfer a logarithmic mass budget. The exact residual can be kept
as log(1 + exp(b*top)/2) rather than spending the half on the added 1. -/
theorem rate_bound (o : RowOrder) {n : ℕ} (hn : 0 < n) {p T b : ℝ}
    (hp : 0 < p) (hN : 0 < Ncount 0 T)
    (h : mass T (p * top n) ≤ Real.exp (p * top n * (b - 1 / 2)) * (Ncount 0 T : ℝ)) :
    rate o n T p ≤ Real.log (1 + Real.exp (b * top n) / 2) / top n := by
  have hNp : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hN
  have hnneg : 0 ≤ realSum T (fun ρ => excess o n ρ ^ p) :=
    realSum_nonneg _ _ fun _ _ => Real.rpow_nonneg (le_max_left _ _) _
  have hu : realSum T (fun ρ => excess o n ρ ^ p) / (Ncount 0 T : ℝ) ≤
      Real.exp ((b * top n - Real.log 2) * p) := by
    apply (div_le_iff₀ hNp).mpr
    refine (sum_le_mass o hn T hp).trans ((mul_le_mul_of_nonneg_left h
      (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have ht := Real.rpow_le_rpow (div_nonneg hnneg hNp.le) hu
    (by positivity : 0 ≤ 1/p)
  rw [← Real.exp_mul, mul_assoc, mul_one_div_cancel hp.ne', mul_one,
    Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)] at ht
  apply div_le_div_of_nonneg_right _ (top_pos n).le
  apply Real.log_le_log (add_pos_of_pos_of_nonneg one_pos
    (Real.rpow_nonneg (div_nonneg hnneg hNp.le) _))
  exact add_le_add_right ht _

theorem rate_le (o : RowOrder) {n : ℕ} (hn : 0 < n) {p T b : ℝ}
    (hp : 0 < p) (hN : 0 < Ncount 0 T)
    (hb : Real.log 2 ≤ b * top n)
    (h : mass T (p * top n) ≤ Real.exp (p * top n * (b - 1 / 2)) * (Ncount 0 T : ℝ)) :
    rate o n T p ≤ b := by
  refine (rate_bound o hn hp hN h).trans ((div_le_iff₀ (top_pos n)).mpr ?_)
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)

/-- A single occurrence suffices for the reverse bound. -/
theorem rate_lower (o : RowOrder) (n : ℕ) {p T v : ℝ} (hp : 0 < p)
    (hN : 0 < Ncount 0 T) (c : Copies T) (hv : Real.exp v ≤ excess o n c.1.1) :
    (v - Real.log (Ncount 0 T : ℝ) / p) / top n ≤ rate o n T p := by
  have hNp : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hN
  have he : Real.exp (v * p) ≤ realSum T (fun ρ => excess o n ρ ^ p) := by
    rw [Real.exp_mul, realSum_eq_copies]
    refine (Real.rpow_le_rpow (Real.exp_pos _).le hv hp.le).trans ?_
    exact Finset.single_le_sum (f := fun j : Copies T => excess o n j.1.1 ^ p)
      (fun j _ => Real.rpow_nonneg (le_max_left _ _) _) (Finset.mem_univ c)
  have ha := Real.rpow_le_rpow (div_nonneg (Real.exp_pos (v*p)).le hNp.le)
    (div_le_div_of_nonneg_right he hNp.le) (by positivity : 0 ≤ 1/p)
  have hh : Real.exp (v*p) / (Ncount 0 T : ℝ) =
      Real.exp (v*p - Real.log (Ncount 0 T : ℝ)) := by
    rw [Real.exp_sub, Real.exp_log hNp]
  rw [hh, ← Real.exp_mul, show (v*p-Real.log (Ncount 0 T : ℝ))*(1/p) =
    v-Real.log (Ncount 0 T : ℝ)/p by field_simp] at ha
  apply div_le_div_of_nonneg_right _ (top_pos n).le
  exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (by linarith))

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
