import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# Density one from the surplus on a single dyadic orbit

For this conclusion only the positive part of the second-moment error
is needed. No lower control on that error is imposed at any width.
-/
noncomputable section
open Filter Zeta23 Asymptotics
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryWidthLoss MontgomeryPositiveGap ActualZeroOrdinate ActualZeroCollisionCertificate

def BinaryWidth (r : ℝ) : Prop := ∃ m n : ℕ, r = (2:ℝ)^m / 2^n

theorem BinaryWidth.twice {r : ℝ} (h : BinaryWidth r) : BinaryWidth (2 * r) := by
  obtain ⟨m, n, hm⟩ := h
  exact ⟨m + 1, n, by rw [hm, pow_succ]; ring⟩

def BinarySurplus (b : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → BinaryWidth r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    8 * windowError T r ≤ b r *
      (2 * surplus windowError T (2 * r) + surplus windowError T (4 * r)) + ε

theorem BinarySurplus.dyadic_upper {b W : ℝ → ℝ} {d : ℝ} (h : BinarySurplus b)
    (hc : UpperControl windowError b W d) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, windowError T (1 / 2^n) ≤ ε := by
  classical
  let X := fun T r => if BinaryWidth r then surplus windowError T r else 0
  have h0 (T r : ℝ) : 0 ≤ X T r := by
    unfold X
    split
    · exact le_max_right _ _
    · exact le_rfl
  have h1 (T r : ℝ) : surplus X T r = X T r := max_eq_left (h0 T r)
  have h2 (T r : ℝ) : shortfall X T r = 0 := max_eq_right (neg_nonpos.mpr (h0 T r))
  have hx : UpperControl X b W d := by
    refine ⟨hc.nonneg, hc.small, ?_, hc.step, hc.rate⟩
    intro r hr
    filter_upwards [hc.bound _ hr] with T ht
    rw [h1]
    unfold X
    split
    · exact ht
    · exact (le_max_right _ _).trans ht
  have hb : Balance X b 0 := by
    intro q hq η hη
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hn (T : ℝ) : 0 ≤ b q * (2 * X T (2 * q) + X T (4 * q)) :=
      mul_nonneg (hc.nonneg _ hr) (add_nonneg (mul_nonneg (by norm_num) (h0 T _)) (h0 T _))
    by_cases hy : BinaryWidth q
    · have h4 : BinaryWidth (4 * q) := by
        rw [show 4 * (q:ℝ) = 2 * (2 * q) by ring]
        exact hy.twice.twice
      filter_upwards [h q hr hy η hη] with T ht
      simp only [h1, h2, mul_zero, add_zero]
      have hp := hn T
      simp only [X, if_pos hy, if_pos hy.twice, if_pos h4] at hp ⊢
      unfold surplus
      rcases le_total (windowError T q) 0 with ha|ha
      · rw [max_eq_right ha, mul_zero]
        exact add_nonneg hp hη.le
      · rw [max_eq_left ha]
        exact ht
    · apply Eventually.of_forall
      intro T
      simp only [h1, h2, mul_zero, add_zero, show X T q = 0 from if_neg hy]
      exact add_nonneg (hn T) hη.le
  have hv := hb.surplus_vanish hx (1 / 2^n) (by positivity) ε he
  push_cast at hv
  have hw : BinaryWidth (1 / 2^n) := ⟨0, n, by simp⟩
  filter_upwards [hv] with T ht
  rw [h1, show X T (1 / 2^n) = surplus windowError T (1 / 2^n) from if_pos hw] at ht
  exact (le_max_left _ _).trans ht

theorem BinarySurplus.collision_limit {b W : ℝ → ℝ} {d : ℝ} (h : BinarySurplus b)
    (hc : UpperControl windowError b W d) :
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)))
      atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (1:ℝ),
      tendsto_count_div_mainTerm.eventually (lt_mem_nhds ha)] with T ht hn
    have hN : Ncount 0 T ≤ actualCollision T := by
      rw [actualCollision_eq_count_add_excess]
      omega
    exact hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hN)
      (unfoldedLength_pos ht).le)
  · intro a ha
    let η := (a - 1) / 3
    have he : 0 < η := by unfold η; linarith
    have ht : Tendsto (fun n : ℕ => (1:ℝ) / 2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hl := (ht.pow 3).const_mul (Real.pi^2 / 18)
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero] at hl
    obtain ⟨n, hn⟩ := (hl.eventually_le_const he).exists
    let r := (1:ℝ) / 2^n
    have hr : 0 < r := by unfold r; positivity
    have hsmall : Real.pi^2 / 18 * r^3 ≤ η := hn
    filter_upwards [h.dyadic_upper hc n (r*η) (by positivity),
      eventually_gt_atTop (1:ℝ)] with T hu ht
    change windowError T r ≤ r*η at hu
    rw [windowError, unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr] at hu
    have hd := (mul_le_mul_iff_right₀ hr).mp hu
    have hv := (integratedGapDeficit_cubic ht hr).trans hsmall
    unfold η at hd hv
    linarith only [hd, hv, ha]

theorem BinarySurplus.counts {b W : ℝ → ℝ} {d : ℝ} (h : BinarySurplus b)
    (hc : UpperControl windowError b W d) : GLSSCountAsymptotics := by
  apply glss_counts_of_horizontal_multiplicity
  have hN := isEquivalent_of_tendsto_one (u := fun T : ℝ => (Ncount 0 T : ℝ))
    (v := fun T : ℝ => T * Real.log T / (2 * Real.pi)) tendsto_count_div_mainTerm
  have hC := isEquivalent_of_tendsto_one (u := fun T : ℝ => (actualCollision T : ℝ))
    (v := fun T : ℝ => T * Real.log T / (2 * Real.pi)) (h.collision_limit hc)
  simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
    hC.trans hN.symm

theorem counts_of_binary_surplus {b : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hf : FujiiArgumentIncrementUpper) (h : BinarySurplus (fun _ => b)) :
    GLSSCountAsymptotics := by
  obtain ⟨W, d, hc⟩ := log_control hf.windowLogBound hb hb'
  exact h.counts hc

theorem counts_of_binary_tail {b B : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (h : BinarySurplus (tailCoefficient B b)) : GLSSCountAsymptotics := by
  obtain ⟨W, d, hc⟩ := tail_control B hb hb'
  exact h.counts hc

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.counts_of_binary_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counts_of_binary_surplus

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.counts_of_binary_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counts_of_binary_tail

end RiemannResearch.Analysis.MontgomeryPrimeTrace
