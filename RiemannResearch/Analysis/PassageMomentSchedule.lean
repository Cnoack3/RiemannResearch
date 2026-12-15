import RiemannResearch.Analysis.PassageMomentWindows
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import RiemannResearch.Analysis.ReflectedPassagePrimeRows
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Height schedules on the cubic array

Source: December 15 Chapter 04 moment estimate, Section 4. The scale
calculation uses the local nth-prime asymptotic. Visibility at the changing
extremal ordinate is an explicit input, distinct from fixed-ordinate visibility.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine
namespace PassageMoment

open Asymptotics

def fastRows (T : ℝ) := ⌈T * Real.log T⌉₊

theorem fastRows_top : Tendsto fastRows atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T ht hl
  have h : (a:ℝ) ≤ (fastRows T : ℝ) := ht.trans ((le_mul_of_one_le_right
    ((Nat.cast_nonneg a).trans ht) hl).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem prime_bounds :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) ≤ ((orderedPrime k : ℕ) : ℝ) ∧
      ((orderedPrime k : ℕ) : ℝ) ≤ 2 * ((k:ℝ) * Real.log k) := by
  have hp : ∀ᶠ k : ℕ in atTop, (k : ℝ) * Real.log k ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
    have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
    exact (mul_pos (zero_lt_one.trans hk') (Real.log_pos hk')).ne'
  have h : Tendsto (fun k : ℕ => ((orderedPrime k : ℕ) : ℝ) / ((k:ℝ) * Real.log k))
      atTop (𝓝 1) := (isEquivalent_iff_tendsto_one hp).mp
    RiemannResearch.NumberTheory.PrimeNumberTheorem.nth_prime_asymp
  filter_upwards [h.eventually_le_const (by norm_num : (1:ℝ) < 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)] with k hu hk
  have hpos := (Real.exp_pos 2).trans_le hk
  have hh := Real.log_le_log (Real.exp_pos _) hk
  rw [Real.log_exp] at hh
  exact ⟨by exact_mod_cast orderedPrime_strictMono.id_le k,
    (div_le_iff₀ (mul_pos hpos (by linarith : 0 < Real.log k))).mp hu⟩

theorem fastRows_scale :
    ∀ᶠ T : ℝ in atTop, 0 < fastRows T ∧ 4 * Real.log T ≤ top (fastRows T) ∧
      top (fastRows T) ≤ 4 * Real.log T + 12 * Real.log (Real.log T) := by
  let K := fun T => fastRows T * (3 * (fastRows T)^3)
  have hk : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [fastRows_top.eventually_ge_atTop a,
      fastRows_top.eventually_gt_atTop 0] with T ha hn
    exact ha.trans (Nat.le_mul_of_pos_right _ (by positivity))
  filter_upwards [hk.eventually prime_bounds, fastRows_top.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 64, eventually_gt_atTop (1:ℝ)]
    with T ⟨hlo,hhi⟩ hn hL hT
  have hTp : 0 < T := by linarith
  have hLp : 0 < Real.log T := by linarith
  have hnp : (0:ℝ) < fastRows T := by exact_mod_cast hn
  have hkp : (0:ℝ) < K T := by unfold K; positivity
  have hL1 : 1 ≤ Real.log T := by linarith
  have htl := le_mul_of_one_le_right hTp.le hL1
  have hlow : T ≤ (fastRows T : ℝ) := htl.trans (Nat.le_ceil _)
  have hhigh : (fastRows T : ℝ) ≤ 2 * (T * Real.log T) := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hTp.le hLp.le)
    unfold fastRows
    linarith
  have hnl := Real.log_le_log hTp hlow
  have hnh := Real.log_le_log hnp hhigh
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hTp.ne' hLp.ne'] at hnh
  have he : Real.log (K T) = Real.log 3 + 4 * Real.log (fastRows T) := by
    unfold K
    push_cast
    rw [Real.log_mul hnp.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    ring
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ Real.log T by linarith)
  have h₃ := Real.log_le_log (by norm_num : (0:ℝ)<3) (show 3 ≤ Real.log T by linarith)
  have h₄ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hu : Real.log (K T) ≤ 4 * Real.log T + 9 * Real.log (Real.log T) := by linarith
  have hkl : 0 < Real.log (K T) := by linarith
  have hb : Real.log (K T) ≤ Real.log T * Real.log T := by
    nlinarith [Real.log_le_sub_one_of_pos hLp]
  have hu' := Real.log_le_log hkl hb
  rw [Real.log_mul hLp.ne' hLp.ne'] at hu'
  have htop : top (fastRows T) = Real.log ((orderedPrime (K T) : ℕ) : ℝ) := rfl
  rw [htop]
  refine ⟨hn, le_trans (by linarith : 4 * Real.log T ≤ Real.log (K T))
    (Real.log_le_log hkp hlo), ?_⟩
  have hv := Real.log_le_log (hkp.trans_le hlo) hhi
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hkp.ne' hkl.ne'] at hv
  linarith

theorem first_at_fastRows (o : RowOrder) (b : ℝ → ℝ) (hU : NearEdge)
    (hb : Tendsto b atTop (𝓝 0)) (hl : NegligibleLogs b)
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (fastRows T) c.1.1.im) :
    Tendsto (fun T => (1/4 - rate o (fastRows T) T 1) / b T) atTop (𝓝 1) :=
  first_moment o fastRows b hU fastRows_scale hb hl hr

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
