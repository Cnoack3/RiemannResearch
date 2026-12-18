import RiemannResearch.Analysis.WeightedHorizontalMultiplicity
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Gaussian excess for all the actual ordinates

Source: the RH edition of Finite prime sums, the Airy sheet and zero
multiplicities, pp. i, 107 and 109. We work first with literal finite
sums on the actual ordinate support. The transfer theorem separates
the analytic prime-array identifications from the simplicity test.
See Goldston–Lee–Schettler–Suriajaya, §7, https://arxiv.org/abs/2503.15449,
for the distinction between ordered collisions and their density.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.WeightedHorizontalMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate

def heatPeak (t H : ℝ) : ℝ :=
  2 * ∑ x ∈ actualOrdinateSupport H,
    (actualOrdinateMultiplicity H x : ℝ) * Real.exp (-t * x ^ 2 / 2)

def heatSquare (t H : ℝ) : ℝ :=
  2 * ∑ x ∈ actualOrdinateSupport H,
    (actualOrdinateMultiplicity H x : ℝ) ^ 2 * Real.exp (-t * x ^ 2)

def amplitude (t x : ℝ) : ℝ := Real.exp (-t * x ^ 2 / 2)

theorem heat_exact (t H : ℝ) :
    heatSquare t H - heatPeak (2 * t) H = 2 * defect (amplitude t) H := by
  unfold heatSquare heatPeak defect amplitude
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_pow, pow_two (Real.exp _), ← Real.exp_add,
    show -(2 * t) * x ^ 2 / 2 = -t * x ^ 2 by ring,
    show -t * x ^ 2 / 2 + -t * x ^ 2 / 2 = -t * x ^ 2 by ring]
  ring

theorem double_zero_floor (t : ℝ) {H K x : ℝ} (h : H ≤ K)
    (hx : x ∈ actualOrdinateSupport H) (hm : 2 ≤ actualOrdinateMultiplicity H x) :
    4 * Real.exp (-t * x ^ 2) ≤ heatSquare t K - heatPeak (2 * t) K := by
  rw [heat_exact]
  have hh := two_copies_persist (amplitude t) h hx hm
  rw [amplitude, pow_two (Real.exp _), ← Real.exp_add,
    show -t * x ^ 2 / 2 + -t * x ^ 2 / 2 = -t * x ^ 2 by ring] at hh
  linarith

/-- Arbitrarily small one-sided excess on cofinal cutoffs at a single
scale suffices. Neither separate limit nor a pair law is required. -/
theorem heat_cofinal_iff (t : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ H in atTop, heatSquare t H ≤ heatPeak (2 * t) H + ε) ↔
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have hp : ∀ x, 0 < amplitude t x := fun _ => Real.exp_pos _
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro he H
    apply (defect_zero_iff hp H).mp
    refine le_antisymm (le_of_not_gt fun h => ?_) (defect_nonneg _ _)
    obtain ⟨K, hk, hge⟩ := ((he _ h).and_eventually (eventually_ge_atTop H)).exists
    have hm := defect_mono (amplitude t) hge
    linarith [heat_exact t K]
  · intro ha ε he
    exact Eventually.frequently (Eventually.of_forall fun H => by
      have hz := (defect_zero_iff hp H).mpr (ha H)
      linarith [heat_exact t H])

/-- Transfers the criterion from the spectral sums whenever the specified
two real limits have been independently identified. -/
theorem heat_limit_iff (t M V : ℝ)
    (hp : Tendsto (heatPeak (2 * t)) atTop (𝓝 M))
    (hv : Tendsto (heatSquare t) atTop (𝓝 V)) :
    V ≤ M ↔ RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro h
    apply (heat_cofinal_iff t).mp
    intro ε hε
    exact ((hv.sub hp).eventually (gt_mem_nhds (show V - M < ε by linarith))).frequently.mono
      (fun H hH => by
        change heatSquare t H - heatPeak (2 * t) H < ε at hH
        linarith)
  · intro h
    have hh := (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global).mpr h
    apply le_of_tendsto_of_tendsto hv hp
    exact Eventually.of_forall fun H => by
      have hz := (defect_zero_iff (g := amplitude t) (fun _ => Real.exp_pos _) H).mpr (hh H)
      linarith [heat_exact t H]

/-- Sharp unnormalised cutoff criterion. The bound is strict. -/
theorem collision_cofinal_iff :
    (∃ᶠ H in atTop, actualCollision H < Ncount 0 H + 2) ↔
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro hex H
    obtain ⟨K, hk, hge⟩ := (hex.and_eventually (eventually_ge_atTop H)).exists
    have hu := actualCollision_eq_count_add_excess K
    obtain ⟨k, he⟩ := actualCollision_sub_count_even K
    have hc : actualCollision K = Ncount 0 K := by omega
    intro ρ hr
    have hm := mem_cutoff.mp hr
    exact (actualCollision_eq_count_iff K).mp hc ρ
      (mem_cutoff.mpr ⟨hm.1, hm.2.1, hm.2.2.trans hge⟩)
  · intro ha
    exact Eventually.frequently (Eventually.of_forall fun H => by
      rw [(actualCollision_eq_count_iff H).mpr (ha H)]
      omega)

/-- Observation scales may vary with the cutoff and need only be bounded
above on the good observations. No uniform lower bound on the scale. -/
theorem moving_heat_iff (B : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ H in atTop, ∃ t : ℝ, t ≤ B ∧
      heatSquare t H ≤ heatPeak (2 * t) H + ε) ↔
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← heat_cofinal_iff B]
  constructor
  · intro h ε hp
    refine (h ε hp).mono ?_
    rintro H ⟨t, ht, he⟩
    have hle : defect (amplitude B) H ≤ defect (amplitude t) H := by
      rw [defect_eq_sum, defect_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (neg_le_neg ht) (sq_nonneg x)) (by norm_num))) _
    linarith [heat_exact B H, heat_exact t H]
  · intro h ε hp
    exact (h ε hp).mono (fun _ hx => ⟨B, le_rfl, hx⟩)

/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.moving_heat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moving_heat_iff

/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.collision_cofinal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collision_cofinal_iff

/-- info: 'RiemannResearch.Analysis.WeightedHorizontalMultiplicity.heat_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_limit_iff

end RiemannResearch.Analysis.WeightedHorizontalMultiplicity
