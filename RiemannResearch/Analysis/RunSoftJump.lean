/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunJumpBias
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Continuous test for upward prime jumps

A second threshold controls the cost of replacing the unit non-jump
indicator by a continuous function. The comparison holds on every window.
The exceptional slopes for the limiting law have finite reciprocal sum.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def softJump (x : ℝ) : ℝ := 1 / max 1 x

theorem softJump_continuous : Continuous softJump := by
  unfold softJump
  exact continuous_const.div (continuous_const.max continuous_id)
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) x)).ne')

theorem softJump_bounds (x : ℝ) : 0 < softJump x ∧ softJump x ≤ 1 := by
  have h := le_max_left (1:ℝ) x
  unfold softJump
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h), by
    simpa using one_div_le_one_div_of_le zero_lt_one h⟩

def softReading (v r : ℕ) : ℝ := softJump (riseAt v r)

def softTotal (j k a N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, softReading (testValuation j k) (a+i)

def softError (v r : ℕ) : ℝ :=
  |softReading v r - (1 - jumpFlag v 0 r)|

/-- The error has a fixed sign. It dominates the distance product at the endpoints. -/
theorem softError_spec (v r : ℕ) :
    softError v r = softReading v r - (1 - jumpFlag v 0 r) ∧
    softReading v r * (1 - softReading v r) ≤ softError v r := by
  have hu : 0 < softReading v r := (softJump_bounds _).1
  unfold softError
  rw [jumpFlag, mul_zero, Real.exp_zero]
  split
  next =>
    rw [sub_self,sub_zero,abs_of_pos hu]
    exact ⟨rfl,by nlinarith only [sq_nonneg (softReading v r)]⟩
  next h =>
    have he : softReading v r = 1 := by
      rw [softReading, softJump, max_eq_left (le_of_not_gt h), div_one]
    simp [he]

theorem softError_le (v r : ℕ) (d : ℝ) :
    softError v r ≤ jumpFlag v 0 r - jumpFlag v d r +
      Real.exp (-(runCenter (runIndex v r) * d)) := by
  rw [(softError_spec v r).1]
  have hu : softReading v r ≤ 1 := (softJump_bounds _).2
  unfold jumpFlag
  by_cases h : Real.exp (runCenter (runIndex v r) * d) < riseAt v r
  · have hm := h.le.trans (le_max_right (1:ℝ) (riseAt v r))
    have hb : softReading v r ≤ Real.exp (-(runCenter (runIndex v r) * d)) := by
      rw [softReading,softJump,Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hm
    rw [if_pos h]
    linarith only [hb]
  · rw [if_neg h]
    linarith only [hu,Real.exp_pos (-(runCenter (runIndex v r) * d))]

private theorem center_decay_sum (v a N : ℕ) {d : ℝ} (hd : 0 < d) :
    (∑ i ∈ Finset.range N, Real.exp (-(runCenter (runIndex v (a+i)) * d))) ≤ 1/d := by
  suffices h : d * (∑ i ∈ Finset.range N,
      Real.exp (-(runCenter (runIndex v (a+i)) * d))) + Real.exp (-((N:ℝ)*d)) ≤ 1 by
    rw [le_div_iff₀ hd, mul_comm]
    linarith only [h,Real.exp_pos (-((N:ℝ)*d))]
  induction N with
  | zero => simp
  | succ n ih =>
    have hn : (n:ℝ)+1 ≤ runCenter (runIndex v (a+n)) := by
      refine le_trans ?_ (le_runCenter _)
      exact_mod_cast (show n+1 ≤ runIndex v (a+n) from
        le_trans (by omega : n+1 ≤ 2*(a+n)+1) (runIndex_lower v (a+n)))
    have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hn hd.le))) hd.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp d)
      (Real.exp_pos (-(((n:ℝ)+1)*d))).le
    rw [← Real.exp_add, show d + -(((n:ℝ)+1)*d) = -((n:ℝ)*d) by ring] at h₂
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,h₁,h₂]

/-- Finite comparison, including the full initial segment cost. -/
theorem softJump_window (j k a N : ℕ) {d : ℝ} (hd : 0 < d) :
    (∑ i ∈ Finset.range N, softError (testValuation j k) (a+i)) =
      softTotal j k a N - ((N:ℝ) - jumpCount j k 0 a N) ∧
    (∑ i ∈ Finset.range N, softError (testValuation j k) (a+i)) ≤
      jumpCount j k 0 a N - jumpCount j k d a N + 1/d := by
  constructor
  · have he (i : ℕ) := (softError_spec (testValuation j k) (a+i)).1
    unfold softTotal jumpCount
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one]
  · have h := Finset.sum_le_sum (s := Finset.range N)
      (fun i _ => softError_le (testValuation j k) (a+i) d)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
    exact h.trans (add_le_add le_rfl (center_decay_sum _ _ _ hd))

/-- Uniform in the start, with both mean absolute error and endpoint concentration. -/
def SoftLaw (j k : ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ,
    |softTotal j k a N - (1-c)*N| ≤ ε*N ∧
    (∑ i ∈ Finset.range N, softError (testValuation j k) (a+i)) ≤ ε*N ∧
    (∑ i ∈ Finset.range N, softReading (testValuation j k) (a+i) *
      (1-softReading (testValuation j k) (a+i))) ≤ ε*N

theorem softLaw_of_frequencies {j k : ℕ} {d c : ℝ} (hd : 0 < d)
    (h₀ : JumpFrequency j k 0 c) (h₁ : JumpFrequency j k d c) : SoftLaw j k c := by
  intro ε he
  have hp : 0 < ε/4 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((1/d)/(ε/4))
  filter_upwards [h₀ _ hp,h₁ _ hp,eventually_ge_atTop K] with N hn hn' hk
  intro a
  have hcost := (div_lt_iff₀ hp).mp (hK.trans_le (Nat.cast_le.mpr hk))
  have h0 := abs_le.mp (hn a)
  have h1 := abs_le.mp (hn' a)
  obtain ⟨heq,hub⟩ := softJump_window j k a N hd
  have hnn : 0 ≤ ∑ i ∈ Finset.range N, softError (testValuation j k) (a+i) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsmall : (∑ i ∈ Finset.range N, softError (testValuation j k) (a+i)) ≤ ε*N := by
    linarith only [hub,hcost,h0.2,h1.1,mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) N)]
  refine ⟨?_,hsmall,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [heq,hub,hnn,hcost,h0.1,h0.2,h1.1,
      mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) N)]
  · exact (Finset.sum_le_sum (s := Finset.range N) fun i _ =>
      (softError_spec (testValuation j k) (a+i)).2).trans
      hsmall

private theorem frequency_of_no_bias {j : ℕ} (hj : 4 ≤ j) {d : ℝ}
    (h : ¬ jumpBias d j) (k : ℕ) : JumpFrequency j k d (1/2) := by
  intro δ hδ
  by_contra hn
  apply h
  refine ⟨hj,k,δ,hδ,?_⟩
  intro he
  apply hn
  filter_upwards [he] with N hN
  intro a
  exact le_of_not_gt fun ha => hN ⟨a,ha⟩

open scoped Classical in
def jumpHarmonicWeight (P : ℕ → Prop) (j : ℕ) : ℝ :=
  if P j then (j:ℝ)^(-(1:ℝ)) else 0

def softException (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k : ℕ, ¬ SoftLaw j k (jumpLevel 0)

/-- No hypothesis on zeros. One exceptional set works for all fixed progressions. -/
theorem softException_summable : Summable (jumpHarmonicWeight softException) := by
  classical
  by_cases h : 0 < maximalDisplacement
  · obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h (by norm_num : (0:ℝ) < 1/2))
    obtain ⟨hD,hu⟩ := lt_min_iff.mp hb'
    have ht : 3*(1/2-b)/(3/2-b) < 1 := by
      rw [div_lt_iff₀ (by linarith : 0 < 3/2-b)]
      linarith
    have h₀ := biasWeight_summable (u := 0) le_rfl (d := fun _ => 0)
      tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hb hD hu ht
    have h₁ := biasWeight_summable (u := 0) le_rfl (d := fun j => 1/(j:ℝ))
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun _ => by positivity) hb hD hu ht
    refine Summable.of_nonneg_of_le ?_ ?_ (h₀.add h₁)
    · intro j
      unfold jumpHarmonicWeight
      split <;> positivity
    intro j
    change jumpHarmonicWeight softException j ≤ biasWeight 0 1 j + biasWeight (1/(j:ℝ)) 1 j
    unfold jumpHarmonicWeight
    split
    next hex =>
      obtain ⟨hj,k,hk⟩ := hex
      have hj' : 0 < j := by omega
      rw [jumpLevel,if_pos h] at hk
      by_cases ha : jumpBias 0 j
      · unfold biasWeight
        rw [if_pos ha]
        split <;> linarith [show (0:ℝ) ≤ (j:ℝ)^(-(1:ℝ)) by positivity]
      by_cases hbias : jumpBias (1/(j:ℝ)) j
      · unfold biasWeight
        rw [if_neg ha,if_pos hbias,zero_add]
      exact (hk (softLaw_of_frequencies (by positivity : 0 < 1/(j:ℝ))
        (frequency_of_no_bias hj ha k) (frequency_of_no_bias hj hbias k))).elim
    next =>
      unfold biasWeight
      split <;> split <;> positivity
  · have hn (j : ℕ) : ¬ softException j := by
      rintro ⟨hj,k,hk⟩
      rw [jumpLevel,if_neg h] at hk
      exact hk (softLaw_of_frequencies (d := 1) zero_lt_one
        (jumpFrequency_zero hj k (le_of_not_gt h))
        (jumpFrequency_zero hj k ((le_of_not_gt h).trans zero_le_one)))
    have he : jumpHarmonicWeight softException = fun _ => (0:ℝ) := by
      funext j
      simp only [jumpHarmonicWeight,if_neg (hn j)]
    rw [he]
    exact summable_zero

def softBias (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ a : ℕ,
    δ*N < |softTotal j k a N - (1/2)*N|

theorem harmonic_softBias_iff_RH :
    (¬ Summable (jumpHarmonicWeight softBias)) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hr
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (fun he => hr (maximalDisplacement_eq_zero_iff_RH.mp he)))
    apply h
    refine Summable.of_nonneg_of_le ?_ ?_ softException_summable
    · intro j
      unfold jumpHarmonicWeight
      split <;> positivity
    intro j
    unfold jumpHarmonicWeight
    split
    next hb =>
      have hx : softException j := by
        obtain ⟨hj,k,δ,hδ,hk⟩ := hb
        refine ⟨hj,k,?_⟩
        rw [jumpLevel,if_pos hd]
        intro hf
        obtain ⟨N,⟨a,ha⟩,hn⟩ := (hk.and_eventually (hf δ hδ)).exists
        have h' := (hn a).1
        rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at h'
        exact ha.not_ge h'
      rw [if_pos hx]
    next => split <;> positivity
  · intro hr hs
    have hd := (maximalDisplacement_eq_zero_iff_RH.mpr hr).le
    apply harmonic_jumpBias_iff_RH.mpr hr
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro j
      unfold biasWeight
      split <;> positivity
    intro j
    change biasWeight 0 1 j ≤ jumpHarmonicWeight softBias j
    unfold biasWeight jumpHarmonicWeight
    split
    next hb =>
      have hx : softBias j := by
        refine ⟨hb.1,0,1/4,by norm_num,Eventually.frequently ?_⟩
        have hf := softLaw_of_frequencies (d := 1) zero_lt_one
          (jumpFrequency_zero hb.1 0 hd) (jumpFrequency_zero hb.1 0 (hd.trans zero_le_one))
        filter_upwards [hf (1/8) (by norm_num),eventually_gt_atTop (0:ℕ)] with N hn hp
        refine ⟨0,lt_of_lt_of_le ?_ (le_abs_self _)⟩
        have hp' : (0:ℝ) < N := by exact_mod_cast hp
        linarith only [hp',(abs_le.mp (hn 0).1).1]
      rw [if_pos hx]
    next => split <;> positivity

#print axioms softJump_window
#print axioms softException_summable
#print axioms harmonic_softBias_iff_RH

end RiemannResearch.Analysis.PrimeRuns
