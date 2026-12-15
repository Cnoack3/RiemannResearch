import RiemannResearch.Analysis.MicroscopicRetainedProfile
import RiemannResearch.Analysis.MicroscopicRankWindows
import Mathlib.Tactic

/-!
# Stop-loss layers of a pair of adjacent integer counts

At level j the joint stop-loss less the two separate stop-losses is a
nonnegative tent. Summing through J counts the cross pairs at chronological
rank at most J. This is the truncated factorial moment, with no tie term.
-/
noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.MicroscopicRankCover

def crossLayer (j a b : ℕ) : ℝ :=
  max ((a:ℝ) + b - j) 0 - max ((a:ℝ) - j) 0 - max ((b:ℝ) - j) 0

def crossLayers (J a b : ℕ) : ℝ :=
  (retained J (a + b) - retained J a - retained J b) / 2

theorem crossLayer_tent (j a b : ℕ) :
    crossLayer j a b = min (min (a:ℝ) b) (min (j:ℝ) (max ((a:ℝ) + b - j) 0)) := by
  have ha : (0:ℝ) ≤ a := by positivity
  have hb : (0:ℝ) ≤ b := by positivity
  have hj : (0:ℝ) ≤ j := by positivity
  unfold crossLayer
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem retained_step (J k : ℕ) :
    retained (J + 1) k = retained J k + 2 * max ((k:ℝ) - (J + 1:ℕ)) 0 := by
  rcases le_or_gt k J with h|h
  · rw [retained_sq h, retained_sq (show k ≤ J + 1 by omega),
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast (show k ≤ J + 1 by omega)))]
    ring
  · have h' : J + 1 ≤ k := h
    rw [retained_linear h', retained_linear h.le,
      max_eq_left (sub_nonneg.mpr (by exact_mod_cast h'))]
    push_cast
    ring

theorem crossLayers_step (J a b : ℕ) :
    crossLayers (J + 1) a b = crossLayers J a b + crossLayer (J + 1) a b := by
  simp only [crossLayers, retained_step, crossLayer, Nat.cast_add]
  ring

theorem crossLayers_sum (J a b : ℕ) :
    crossLayers J a b = ∑ j ∈ Finset.range J, crossLayer (j + 1) a b := by
  induction J with
  | zero =>
    simp [crossLayers, retained_linear (Nat.zero_le _)]
  | succ J ih => rw [Finset.sum_range_succ, crossLayers_step, ih]

theorem crossLayers_mono (a b : ℕ) : Monotone (fun J => crossLayers J a b) := by
  apply monotone_nat_of_le_succ
  intro J
  rw [crossLayers_step, crossLayer_tent]
  exact le_add_of_nonneg_right (by positivity)

theorem crossLayers_full {J a b : ℕ} (h : a + b ≤ J) :
    crossLayers J a b = (a:ℝ) * b := by
  rw [crossLayers, retained_sq h, retained_sq (show a ≤ J by omega),
    retained_sq (show b ≤ J by omega)]
  push_cast
  ring

theorem crossLayers_bounds (J a b : ℕ) :
    0 ≤ crossLayers J a b ∧ crossLayers J a b ≤ (a:ℝ) * b := by
  refine ⟨?_, (crossLayers_mono a b (le_max_left J (a + b))).trans_eq
    (crossLayers_full (le_max_right _ _))⟩
  rw [crossLayers_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [crossLayer_tent]
  positivity

theorem crossLayers_integral {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ)
    {h : ℝ} (hh : 0 ≤ h) :
    2 * (∫ t : ℝ, crossLayers J (population n x h t) (population n x h (t + h))) =
      (∫ t : ℝ, retained J (population n x (2 * h) t)) -
      2 * ∫ t : ℝ, retained J (population n x h t) := by
  have hi := retained_integrable hx n J h
  have hj : Integrable (fun t => retained J (population n x h (t + h))) := hi.comp_add_right h
  have hk := retained_integrable hx n J (2 * h)
  have hd : Integrable (fun t => retained J (population n x (2 * h) t) -
      retained J (population n x h t)) := hk.sub hi
  simp_rw [crossLayers, ← population_double n x hh]
  rw [integral_div, integral_sub hd hj, integral_sub hk hi,
    integral_add_right_eq_self (fun t => retained J (population n x h t)) h]
  ring

end RiemannResearch.Analysis.MicroscopicRankCover
