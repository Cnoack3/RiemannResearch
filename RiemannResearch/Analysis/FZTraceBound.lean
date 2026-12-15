import RiemannResearch.Analysis.FZGaussianMean
import RiemannResearch.Analysis.FZSignedTwists
import Mathlib.Tactic

/-!
# Unconditional estimates on the actual retained harmonics
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem lowModes_card_le {k S : ℝ} (hk : 0 < k) (hs : 1 ≤ S) :
    ((lowModes k S).card : ℝ) ≤ (3+20/k) * (1 + Real.log S) := by
  have hl := Real.log_nonneg hs
  let u := 10 * Real.log S / k
  have hu : 0 ≤ u := by unfold u; positivity
  have hm : 0 ≤ ⌈u⌉ := by exact_mod_cast hu.trans (Int.le_ceil u)
  rw [lowModes, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by
    change 0 ≤ ⌈u⌉ + 1 - -⌈u⌉
    omega)]
  push_cast
  have h := Int.ceil_lt_add_one (10 * Real.log S / k)
  have hdiv : 0 < 20/k := by positivity
  linarith [show 20/k * Real.log S = 2 * (10 * Real.log S / k) by ring]

theorem retainedCost_le_mass (α S : ℝ) (X : ℕ) :
    retainedCost α S X ≤ ((lowModes (twistRate α) S).card : ℝ) *
      (∫ x, criticalDensity α S X x) := by
  simpa [retainedCost] using Finset.sum_le_sum (s := lowModes (twistRate α) S)
    fun n _ => criticalTwist_le_mass α S X n

theorem retainedCost_polylog {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : ℝ} {X : ℕ}, 2 ≤ S → 1 < X → (X : ℝ)^2 ≤ S →
      retainedCost α S X ≤ D * S * (1 + Real.log S)^3 * (1 + Real.log X)^2 := by
  obtain ⟨C,hc,hC⟩ := gaussian_taper_mean
  have hk : 0 < twistRate α := by unfold twistRate; positivity
  refine ⟨(3+20/twistRate α) * C * α, by positivity, ?_⟩
  intro S X hs hx hX
  have hs' : 1 ≤ S := by linarith
  have hl := Real.log_nonneg hs'
  refine (retainedCost_le_mass _ _ _).trans ?_
  refine (mul_le_mul (lowModes_card_le hk hs') (hC ha hs hx hX).2
    (integral_nonneg (density_nonneg _ _ _)) (by positivity)).trans_eq ?_
  ring

theorem twistTrace_polylog {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : ℝ} {X : ℕ}, 2 ≤ S → 1 < X → (X : ℝ)^2 ≤ S →
      ∀ v : ℝ, (twistTrace α S X v).re ≤ D * S * (1 + Real.log S)^3 * (1 + Real.log X)^2 := by
  obtain ⟨D,hd,hD⟩ := retainedCost_polylog ha
  refine ⟨D,hd,?_⟩
  intro S X hs hx hX v
  refine (Complex.re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_)
  simp only [twistTerm_norm]
  exact hD hs hx hX

#print axioms twistTrace_polylog


end RiemannResearch.Analysis.FZInterval
