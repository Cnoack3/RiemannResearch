/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EndpointTransport
import RiemannResearch.Analysis.RunSoftJump
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Continuous thresholds on arithmetic progressions of prime readings

Source: user-provided argument for the two-threshold comparison.
We keep the exact stride and both ends of the geometric remainder.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open RiemannResearch.Analysis.EndpointTransport

def softAt (v : ℕ) (d : ℝ) (r : ℕ) : ℝ :=
  softJump (Real.exp (-(runCenter (runIndex v r) * d)) * riseAt v r)

theorem softAt_continuous (v r : ℕ) : Continuous (fun d => softAt v d r) :=
  softJump_continuous.comp
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul continuous_const)

theorem softAt_bounds (v : ℕ) (d : ℝ) (r : ℕ) : 0 < softAt v d r ∧ softAt v d r ≤ 1 :=
  softJump_bounds _

theorem softAt_one (v : ℕ) (d : ℝ) (r : ℕ)
    (h : riseAt v r ≤ Real.exp (runCenter (runIndex v r) * d)) :
    softAt v d r = 1 := by
  have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(runCenter (runIndex v r) * d))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  rw [softAt,softJump,max_eq_left he,div_one]

theorem softAt_lower (v : ℕ) (r : ℕ) {l d : ℝ} (hl : l ≤ d) :
    1 - jumpFlag v l r ≤ softAt v d r := by
  rw [jumpFlag]
  split
  · rw [sub_self]
    exact (softAt_bounds _ _ _).1.le
  next h =>
    have hc := (Nat.cast_nonneg _).trans (le_runCenter (runIndex v r))
    rw [softAt_one _ _ _ ((le_of_not_gt h).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hc))),sub_zero]

theorem softAt_upper (v : ℕ) (r : ℕ) (d h : ℝ) :
    softAt v d r ≤ 1 - jumpFlag v h r +
      Real.exp (-(runCenter (runIndex v r) * (h-d))) := by
  rw [jumpFlag]
  split
  next hr =>
    have hm := mul_le_mul_of_nonneg_left hr.le
      (Real.exp_pos (-(runCenter (runIndex v r) * d))).le
    rw [← Real.exp_add, show -(runCenter (runIndex v r) * d) +
      runCenter (runIndex v r) * h = runCenter (runIndex v r) * (h-d) by ring] at hm
    rw [sub_self,zero_add,softAt,softJump,Real.exp_neg (runCenter (runIndex v r) * (h-d)),
      ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (hm.trans (le_max_right _ _))
  · rw [sub_zero]
    exact (softAt_bounds _ _ _).2.trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem softAt_compare (v r : ℕ) (d η : ℝ) :
    0 ≤ softAt v d r - (1 - jumpFlag v d r) ∧
    softAt v d r - (1 - jumpFlag v d r) ≤ jumpFlag v d r - jumpFlag v (d+η) r +
      Real.exp (-(runCenter (runIndex v r) * η)) := by
  have h := softAt_upper v r d (d+η)
  rw [add_sub_cancel_left] at h
  exact ⟨sub_nonneg.mpr (softAt_lower v r le_rfl),by linarith only [h]⟩

def decayCost (v a N : ℕ) (η : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, Real.exp (-(runCenter (runIndex v (a+i)) * η))

private theorem decay_telescopes (x s : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, Real.exp (-(x + (i:ℝ)*s))) * (1 - Real.exp (-s)) =
      Real.exp (-x) - Real.exp (-(x + (N:ℝ)*s)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,Nat.cast_succ,
      show -(x + ((n:ℝ)+1)*s) = -(x + (n:ℝ)*s) + -s by ring,Real.exp_add]
    ring

theorem decayCost_exact (v a N : ℕ) {η : ℝ} (hη : 0 < η) :
    decayCost v a N η =
      (Real.exp (-(runCenter (runIndex v a) * η)) -
        Real.exp (-(runCenter (runIndex v (a+N)) * η))) / (1 - Real.exp (-(stride v * η))) := by
  have hp : 0 < 1 - Real.exp (-(stride v * η)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (stride_pos v) hη)))
  rw [eq_div_iff hp.ne',decayCost]
  have he (i : ℕ) : runCenter (runIndex v (a+i)) * η =
      runCenter (runIndex v a) * η + (i:ℝ) * (stride v * η) := by
    rw [runCenter_on,runCenter_on,Nat.cast_add]
    ring
  simp_rw [he]
  exact decay_telescopes _ _ _

theorem decayCost_le (v a N : ℕ) {η : ℝ} (hη : 0 < η) :
    decayCost v a N η ≤ Real.exp (-((2*(a:ℝ)+1)*η)) / (1 - Real.exp (-(2*η))) := by
  have hp : 0 < 1 - Real.exp (-(2*η)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [le_div_iff₀ hp,decayCost]
  have hl (i : ℕ) : 2*(a:ℝ)+1+2*i ≤ runCenter (runIndex v (a+i)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (runIndex_lower v (a+i))
    push_cast at h
    exact (le_of_eq (by ring : 2*(a:ℝ)+1+2*i = 2*((a:ℝ)+i)+1)).trans
      (h.trans (le_runCenter _))
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (s := Finset.range N)
    (g := fun i : ℕ => Real.exp (-((2*(a:ℝ)+1)*η + (i:ℝ)*(2*η)))) ?_) hp.le).trans ?_
  · intro i _
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    linarith only [mul_le_mul_of_nonneg_right (hl i) hη.le]
  · rw [decay_telescopes]
    exact sub_le_self _ (Real.exp_pos _).le

def softSample (j k a : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  softAt (testValuation j k) (d i) (a+i)

theorem softSample_bounds (j k a : ℕ) (d : ℕ → ℝ) (i : ℕ) :
    0 ≤ softSample j k a d i ∧ softSample j k a d i ≤ 1 :=
  ⟨(softAt_bounds _ _ _).1.le,(softAt_bounds _ _ _).2⟩

/-- The cost for the observed binary marginal has a sign. -/
theorem softSample_exact (j k a N : ℕ) {d : ℕ → ℝ} {l : ℝ} (hl : ∀ i, l ≤ d i) :
    (∑ i ∈ Finset.range N, |softSample j k a d i -
      (1 - jumpFlag (testValuation j k) l (a+i))|) =
      (∑ i ∈ Finset.range N, softSample j k a d i) - ((N:ℝ) - jumpCount j k l a N) := by
  have he (i : ℕ) : 0 ≤ softSample j k a d i -
      (1 - jumpFlag (testValuation j k) l (a+i)) := sub_nonneg.mpr (softAt_lower _ _ (hl i))
  simp_rw [fun i => abs_of_nonneg (he i)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    jumpCount]

/-- This allows the threshold to be chosen separately at each observation. -/
theorem softSample_window (j k a N : ℕ) {d : ℕ → ℝ} {u : ℝ} (hu : ∀ i, d i ≤ u)
    (l h : ℝ) :
    (∑ i ∈ Finset.range N, (softSample j k a d i -
      (1 - jumpFlag (testValuation j k) l (a+i)))) ≤
      jumpCount j k l a N - jumpCount j k h a N + decayCost (testValuation j k) a N (h-u) := by
  unfold jumpCount decayCost
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let v := testValuation j k
  have hc := (Nat.cast_nonneg _).trans (le_runCenter (runIndex v (a+i)))
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hu i) h) hc))
  unfold softSample
  dsimp [v] at he
  linarith only [softAt_upper (testValuation j k) (a+i) (d i) h,he]

/-- Coupling to the prescribed endpoint law, including mass correction. -/
theorem softSample_plan (j k a N : ℕ) {d : ℕ → ℝ} {l u c : ℝ} (hl : ∀ i, l ≤ d i)
    (hu : ∀ i, d i ≤ u) (h : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Plan (softSample j k a d) N c (jumpCount j k l a N - jumpCount j k h a N +
      decayCost (testValuation j k) a N (h-u) + |jumpCount j k l a N - c*N|) := by
  have hb := from_binary (softSample j k a d)
    (fun i => jumpFlag (testValuation j k) l (a+i)) N hc hc' (softSample_bounds _ _ _ _)
    (fun i => by unfold jumpFlag; split <;> simp) (fun i => softAt_lower _ _ (hl i))
  exact hb.mono (add_le_add (softSample_window j k a N hu l h) le_rfl)

/-- Both endpoints can be fixed before the window starts, even for data-dependent
threshold choices. This is a total-cost form of uniform W₁ convergence. -/
def SoftTransport (j k : ℕ) (l u c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ d : ℕ → ℝ,
    (∀ i, l ≤ d i) → (∀ i, d i ≤ u) → Plan (softSample j k a d) N c (ε*N)

theorem transport_of_frequencies {j k : ℕ} {l u h c : ℝ} (huh : u < h)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hl : JumpFrequency j k l c) (hh : JumpFrequency j k h c) :
    SoftTransport j k l u c := by
  intro ε he
  have hp : 0 < ε/4 := by positivity
  have hη := sub_pos.mpr huh
  have hg : 0 < 1 - Real.exp (-(2*(h-u))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨K,hK⟩ := exists_nat_gt ((1 / (1 - Real.exp (-(2*(h-u)))))/(ε/4))
  filter_upwards [hl _ hp,hh _ hp,eventually_ge_atTop K] with N hn hn' hk
  intro a d hd hd'
  have hcost := (decayCost_le (testValuation j k) a N hη).trans
    ((div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by positivity) hη.le))) hg.le).trans
        ((div_lt_iff₀ hp).mp (hK.trans_le (Nat.cast_le.mpr hk))).le)
  apply (softSample_plan j k a N hd hd' h hc hc').mono
  linarith only [hcost,hn a,(abs_le.mp (hn a)).2,(abs_le.mp (hn' a)).1]

theorem SoftTransport.uniform {j k : ℕ} {l u c : ℝ} (ht : SoftTransport j k l u c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ d : ℕ → ℝ, (∀ i, l ≤ d i) → (∀ i, d i ≤ u) →
      wasserstein (softSample j k a d) N c ≤ ε ∧
      (∑ i ∈ Finset.range N, softSample j k a d i * (1-softSample j k a d i)) ≤ ε*N ∧
      ∀ f : ℝ → ℝ, (∀ x y, |f x-f y| ≤ |x-y|) →
        |(∑ i ∈ Finset.range N, f (softSample j k a d i)) - (c*f 0 + (1-c)*f 1)*N| ≤ ε*N := by
  filter_upwards [ht _ he,eventually_gt_atTop (0:ℕ)] with N hn hp
  intro a d hl hu
  have hb := hn a d hl hu
  have hx := softSample_bounds j k a d
  exact ⟨(hb.wasserstein_le hx).trans_eq (mul_div_cancel_right₀ _ (by positivity)),
    hb.concentration hx,hb.test hx⟩

#print axioms decayCost_exact
#print axioms decayCost_le
#print axioms softAt_compare
#print axioms softSample_plan
#print axioms SoftTransport.uniform

end RiemannResearch.Analysis.PrimeRuns
