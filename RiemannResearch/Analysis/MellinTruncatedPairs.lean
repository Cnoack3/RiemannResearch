import RiemannResearch.Analysis.MellinSubstitution
import RiemannResearch.Analysis.MellinDensity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passage from the truncated wheel to the actual shift-two comparison

For Notes 458 and 493, identify the coefficient mean square with the norm of
the actual vector difference. This supplies a reversible reduction of all
three comparisons to the same tests using only the truncated model.
-/

noncomputable section
open Filter MeasureTheory Finset
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

theorem wave_sum_ae (X : ℕ) (T : ℝ) (c : ℕ → ℝ) :
    (⇑(∑ n ∈ Ioc X (2 * X), c n • wave T (Real.log (n / (X : ℝ))))) =ᵐ[band T]
      fun t => ∑ n ∈ Ioc X (2 * X), (c n : ℂ) * phase (Real.log (n / (X : ℝ))) t := by
  let v (n : ℕ) := Real.log (n / (X : ℝ))
  have e (n : ℕ) : ⇑(c n • wave T (v n)) =ᵐ[band T]
      fun t => (c n : ℂ) * phase (v n) t := by
    filter_upwards [Lp.coeFn_smul (c n) (wave T (v n)), (phase_mem T (v n)).coeFn_toLp]
      with t ht hw
    rw [ht, Pi.smul_apply, wave, hw, Complex.real_smul]
  refine (Lp.coeFn_fun_finsetSum (Ioc X (2 * X)) (fun n => c n • wave T (v n))).trans ?_
  filter_upwards [ae_all_iff.mpr e] with t ht
  exact sum_congr rfl fun n _ => ht n

theorem wave_sum_norm (X : ℕ) (T : ℝ) (c : ℕ → ℝ) :
    ‖(Real.log X ^ 2 / X) •
      (∑ n ∈ Ioc X (2 * X), c n • wave T (Real.log (n / (X : ℝ))))‖ = bandCost X T c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), bandCost]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), l2_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [wave_sum_ae X T c] with t ht
  rw [ht]

/-- No endpoint assumption or frequency restriction is needed for this identity. -/
theorem pair_cost (X : ℕ) (T : ℝ) (f g u v : ℕ → ℝ) :
    ‖pair X T f g - pair X T u v‖ =
      bandCost X T (fun n => f n * g (n + 2) - u n * v (n + 2)) := by
  rw [← wave_sum_norm, pair, pair, ← sum_sub_distrib, smul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← sub_smul, smul_smul]
  congr 1
  ring

/-- The prime mask is unchanged. The two Boolean flags select which endpoints
use the model and therefore require sieve truncation. -/
theorem pair_truncation {Y T : ℕ → ℝ} (p q : Bool)
    (ht : ∀ᶠ X in atTop, 0 ≤ T X ∧ T X ≤ (X : ℝ)) :
    Rapid fun X =>
      ‖pair X (T X) (endpoint X (Y X) p false) (endpoint X (Y X) q false) -
        pair X (T X) (endpoint X (Y X) p true) (endpoint X (Y X) q true)‖ := by
  simp only [pair_cost]
  exact truncation_in_band Y T p q ht

/-- Replacing a vector by one at rapidly decreasing distance preserves
every comparison with an arbitrary moving target. -/
theorem rapid_norm_replace {T : ℕ → ℝ} {f g : ∀ X, Space (T X)}
    (r : ∀ X, Space (T X)) (h : Rapid fun X => ‖f X - g X‖)
    (h' : Rapid fun X => ‖g X - r X‖) :
    Rapid fun X => ‖f X - r X‖ := by
  intro k
  have hl := (h k).add (h' k)
  rw [add_zero] at hl
  refine squeeze_zero (fun X => mul_nonneg (by positivity) (norm_nonneg _)) ?_ hl
  intro X
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)

theorem rapid_norm_replace_iff {T : ℕ → ℝ} {f g : ∀ X, Space (T X)}
    (r : ∀ X, Space (T X)) (h : Rapid fun X => ‖f X - g X‖) :
    (Rapid fun X => ‖f X - r X‖) ↔ (Rapid fun X => ‖g X - r X‖) := by
  have hg : Rapid fun X => ‖g X - f X‖ := by
    have e : (fun X => ‖g X - f X‖) = (fun X => ‖f X - g X‖) :=
      funext fun _ => norm_sub_rev _ _
    rw [e]
    exact h
  exact ⟨rapid_norm_replace r hg, rapid_norm_replace r h⟩

def ShortComparison (S : ℝ) (Y T : ℕ → ℝ) (p q : Bool) : Prop :=
  Rapid fun X =>
    ‖pair X (T X) (endpoint X (Y X) p true) (endpoint X (Y X) q true) -
      mainTerm X S (T X)‖

def ShortComparisons (S : ℝ) (Y T : ℕ → ℝ) : Prop :=
  ShortComparison S Y T false false ∧ ShortComparison S Y T true false ∧
    ShortComparison S Y T false true

theorem comparisons_iff_short {S : ℝ} {Y T : ℕ → ℝ}
    (ht : ∀ᶠ X in atTop, 0 ≤ T X ∧ T X ≤ (X : ℝ)) :
    Comparisons S Y T ↔ ShortComparisons S Y T := by
  have test (p q : Bool) := rapid_norm_replace_iff (T := T)
    (fun X => mainTerm X S (T X)) (pair_truncation (Y := Y) p q ht)
  exact ⟨fun h => ⟨(test false false).mp h.crt, (test true false).mp h.forward,
    (test false true).mp h.reverse⟩, fun h => ⟨(test false false).mpr h.1,
    (test true false).mpr h.2.1, (test false true).mpr h.2.2⟩⟩

theorem transfer_of_short {S : ℝ} {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X)
    (hs : ShortComparisons S Y T) : Rapid (error S Y T) ∧ LimitingTransfer S Y T := by
  have ht := (parameters h hy).mono fun _ hx => And.intro (zero_le_one.trans hx.1) hx.2.1
  have c := (comparisons_iff_short ht).mpr hs
  exact ⟨transfer c, transfer_limit c (density_limit S T)⟩

end RiemannResearch.Analysis.CompositeMellinTransfer
