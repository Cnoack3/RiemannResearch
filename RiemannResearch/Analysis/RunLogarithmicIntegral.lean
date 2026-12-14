import RiemannResearch.Analysis.RunPositiveIntegral
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunIncrementBudget
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic attenuation and the threshold for prime readings

Extension of Prime Windows and Fixed Zeros, §3. Replace inverse quadratic
suppression by any inverse power p > 1 of one plus the logarithm.
The threshold is unchanged. This is still an arithmetic obligation.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def logIntegral (p : ℝ) (j : ℕ) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (1:ℝ), ENNReal.ofReal
    (1 / (1 + Real.log (1 + |attenuated j b t|)) ^ p)

theorem logIntegral_iff {p : ℝ} (hp : 1 < p) {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b) :
    logIntegral p j b = ⊤ ↔ slopeRate j ≤ b := by
  have hp' := zero_lt_one.trans hp
  constructor
  · intro he
    by_contra! hd
    obtain ⟨c,hbc,hc⟩ := exists_between hd
    let a := c-b
    have ha : 0 < a := sub_pos.mpr hbc
    let g := fun n : ℕ => (1/(n:ℝ)^p) * (1/a^p)
    have hs : Summable g := (Real.summable_one_div_nat_rpow.mpr hp).mul_right _
    apply (ne_of_lt (integral_lt_top_of_smallSet (f:=fun t =>
      ENNReal.ofReal (1 / (1 + Real.log (1 + |attenuated j b t|)) ^ p)) hj
      (hb.trans hbc.le) hc ?_ (fun n => by unfold g; positivity) hs ?_)) he
    · intro t
      apply ENNReal.ofReal_le_one.mpr
      exact div_le_self zero_le_one (Real.one_le_rpow
        (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))) hp'.le)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro t ht ht'
      have hh : Real.exp (n*a) ≤ 1 + |attenuated j b t| := by
        apply le_add_of_nonneg_of_le zero_le_one
        rw [attenuated,abs_mul,abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (t*a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 ha.le)
          _ = Real.exp (-(t*b)) * Real.exp (t*c) := by
            rw [← Real.exp_add]; unfold a; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ht'.le (Real.exp_pos _).le
      have he' := Real.log_le_log (Real.exp_pos _) hh
      rw [Real.log_exp] at he'
      apply ENNReal.ofReal_le_ofReal
      unfold g
      rw [div_mul_div_comm,one_mul,← Real.mul_rpow (Nat.cast_nonneg n) ha.le]
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.rpow_le_rpow (by positivity)
        (le_add_of_nonneg_of_le zero_le_one he') hp'.le
  · intro hd
    obtain ⟨C,hC,h⟩ := attenuated_bounded hj hd
    have hl : 0 ≤ Real.log (1+C) := Real.log_nonneg (le_add_of_nonneg_right hC.le)
    apply tail_integral_top (show 0 < 1/(1 + Real.log (1+C))^p by positivity)
    filter_upwards [h] with t ht
    have h₀ : 0 ≤ Real.log (1 + |attenuated j b t|) :=
      Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))
    apply ENNReal.ofReal_le_ofReal
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ hp'.le
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl ht))

theorem logIntegral_iff_RH {p : ℝ} (hp : 1 < p) :
    (∃ᶠ j : ℕ in atTop, logIntegral p j (1/j) = ⊤) ↔ RiemannHypothesis := by
  rw [← cofinal_positiveIntegral_iff_RH]
  apply Filter.frequently_congr
  filter_upwards [eventually_ge_atTop 4] with j hj
  exact (logIntegral_iff hp hj (by positivity)).trans (positiveIntegral_iff hj (by positivity)).symm

theorem verified_positiveIntegral {j : ℕ} (hj : 4 ≤ j) (hl : j ≤ 204) :
    positiveIntegral j (1/j) = ⊤ := by
  apply (positiveIntegral_iff hj (by positivity)).mpr
  apply slopeRate_le (by positivity)
  intro z hz
  apply (rate_lt_of_checked (by norm_num : (0:ℝ) ≤ 1007/50)
    checkedBelow_evenGrid hj (by positivity) _ hz).le
  have h : (j:ℝ) ≤ 204 := by exact_mod_cast hl
  have h' : 0 < j := by omega
  rw [mul_assoc (4:ℝ),mul_one_div_cancel (by positivity : (j:ℝ) ≠ 0)]
  linarith

end RiemannResearch.Analysis.PrimeRuns
