/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.FiniteEdgeMass
import RiemannResearch.Analysis.ActualEdgeReflection
import RiemannResearch.Analysis.ActualLewkoBellottiBand
import RiemannResearch.Analysis.ActualBellottiNearUnityEdge
import RiemannResearch.Analysis.ActualTTYEdgeShoulder
import RiemannResearch.Analysis.ActualZeroCountAsymptotics

/-!
# Localized horizontal moments at the Vinogradov–Korobov edge

The Laplace estimate is applied to individual zero occurrences. R = 0 gives
the entire fixed strip; for R > 0 only copies strictly farther than R from the
edge are retained. The same constant works for all localization radii at a
given sufficiently large height. Source for the finite layer cake and its
application to this edge coordinate: the user's argument, November 30, 2026.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A radius of zero includes the entire strip. A positive radius imposes a strict cutoff. -/
def edgeMomentTestAtCap (T A a R x : ℝ) : ℝ :=
  if R = 0 ∨ R < Real.log T * (A - x) then
    T ^ (a * (x - 1 / 2)) else 0

/-- Localize the tilted weight at Bellotti's cap. -/
def edgeMomentTest (T a R : ℝ) : ℝ → ℝ :=
  edgeMomentTestAtCap T (bellottiAbscissa T) a R

@[simp] theorem edgeMomentTest_zero (T a x : ℝ) :
    edgeMomentTest T a 0 x = T ^ (a * (x - 1 / 2)) := by simp [edgeMomentTest, edgeMomentTestAtCap]

private theorem copy_lt_cap {T A : ℝ} (hz : rightInclusiveCount T A = 0)
    (i : Copies T) : i.1.1.re < A := by
  classical
  let f := fun j : Copies T => if A ≤ j.1.1.re then (1 : ℝ) else 0
  have hsum : (∑ j, f j) = 0 := by
    simpa only [rightInclusiveCount, realSum_eq_copies, f] using hz
  have hi := Finset.single_le_sum (f := f)
    (fun j _ => show 0 ≤ f j by dsimp [f]; split_ifs <;> norm_num) (Finset.mem_univ i)
  rw [hsum] at hi
  by_contra! h
  norm_num [f, h] at hi

/-- Sharp unnormalized right-strip bound. The threshold max(b,A−t/L)
keeps the finite cumulative count estimate valid even for t beyond the strip. -/
theorem rightEdgeSum_edgeMoment_le {T A b a c C R : ℝ}
    (hT : 1 < T) (hb : b ≤ 1) (hA : A ≤ 1)
    (hz : rightInclusiveCount T A = 0)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hca : c < a) (hR : 0 ≤ R)
    (hbound : ∀ σ ∈ Icc b 1, rightInclusiveCount T σ ≤
      C * T ^ (c * (A - σ))) :
    rightEdgeSum T b (edgeMomentTestAtCap T A a R) ≤
      T ^ (a * (A - 1 / 2)) *
        (C * (a / (a - c)) * Real.exp (-(a - c)*R)) := by
  classical
  let L := Real.log T
  let y := fun i : Copies T => L * (A - i.1.1.re)
  let p := fun i : Copies T => b ≤ i.1.1.re ∧ (R = 0 ∨ R < y i)
  let s := Finset.univ.filter p
  have hLp : 0 < L := Real.log_pos hT
  have hTp : 0 < T := zero_lt_one.trans hT
  have hmem {i : Copies T} (hi : i ∈ s) : p i := (Finset.mem_filter.mp hi).2
  have hy (i : Copies T) (hi : i ∈ s) : R ≤ y i := by
    rcases (hmem hi).2 with he | he
    · rw [he]
      exact mul_nonneg hLp.le (sub_nonneg.mpr (copy_lt_cap hz i).le)
    · exact he.le
  have hcount (t : ℝ) (ht : R ≤ t) :
      (∑ i ∈ s, if y i ≤ t then (1 : ℝ) else 0) ≤ C * Real.exp (c*t) := by
    let σ := max b (A - t/L)
    have ht0 := hR.trans ht
    have hσ : σ ∈ Icc b 1 :=
      ⟨le_max_left _ _, max_le hb ((sub_le_self _ (div_nonneg ht0 hLp.le)).trans hA)⟩
    have hsub : (∑ i ∈ s, if y i ≤ t then (1 : ℝ) else 0) ≤ rightInclusiveCount T σ := by
      rw [rightInclusiveCount, realSum_eq_copies]
      simp only [s, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hp : p i
      · rw [if_pos hp]
        by_cases ht' : y i ≤ t
        · have hd : A - i.1.1.re ≤ t/L := (le_div_iff₀ hLp).mpr (by simpa [y, mul_comm] using ht')
          have hx : σ ≤ i.1.1.re := max_le hp.1 (by linarith only [hd])
          simp only [if_pos ht', if_pos hx, le_refl]
        · rw [if_neg ht']; split_ifs <;> norm_num
      · rw [if_neg hp]; split_ifs <;> norm_num
    have hd : A - σ ≤ t/L := by
      have hs : A - t/L ≤ σ := le_max_right _ _
      linarith only [hs]
    have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hLp).mp hd) hc
    have hpow : T ^ (c * (A - σ)) ≤ Real.exp (c*t) := by
      rw [Real.rpow_def_of_pos hTp]
      apply Real.exp_le_exp.mpr
      change L * (c * (A - σ)) ≤ c * t
      linarith only [hm]
    exact hsub.trans ((hbound σ hσ).trans (mul_le_mul_of_nonneg_left hpow hC))
  have hmass := FiniteEdgeMass.sum_exp_neg_le s y hc hca hC hy hcount
  have hrewrite (i : Copies T) :
      T ^ (a * (i.1.1.re - 1 / 2)) =
        T ^ (a * (A - 1 / 2)) * Real.exp (-a*y i) := by
    rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hTp, ← Real.exp_add]
    congr 1
    dsimp [y,L]; ring
  have hn : rightEdgeSum T b (edgeMomentTestAtCap T A a R) =
      T ^ (a * (A - 1 / 2)) * (∑ i ∈ s, Real.exp (-a*y i)) := by
    rw [rightEdgeSum, realSum_eq_copies, Finset.mul_sum]
    simp only [s, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hb' : b ≤ i.1.1.re
    · by_cases hr : R = 0 ∨ R < y i
      · have hp : p i := ⟨hb', hr⟩
        change R = 0 ∨ R < Real.log T * (A - i.1.1.re) at hr
        simp only [if_pos hb', edgeMomentTestAtCap, if_pos hr, if_pos hp]
        exact hrewrite i
      · have hp : ¬ p i := fun h => hr h.2
        change ¬(R = 0 ∨ R < Real.log T * (A - i.1.1.re)) at hr
        simp only [if_pos hb', edgeMomentTestAtCap, if_neg hr, if_neg hp]
    · have hp : ¬ p i := fun h => hb' h.1
      simp only [if_neg hb', if_neg hp]
  rw [hn]
  exact mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hTp.le _)

/-- At a fixed height, normalize the edge sum using any lower bound
`κ T log T ≤ N(T)`. The same coefficient works at every nonnegative radius. -/
theorem normalized_rightEdgeSum_le_of_density {T A b a c C κ : ℝ}
    (hT : 1 < T) (hb : b ≤ 1) (hA : A ≤ 1) (hz : rightInclusiveCount T A = 0)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hca : c < a) (hκ : 0 < κ)
    (hN : κ * T * Real.log T ≤ (Ncount 0 T : ℝ))
    (hd : ∀ σ ∈ Icc b 1, rightInclusiveCount T σ ≤ C * T ^ (c * (A - σ))) :
    ∀ R : ℝ, 0 ≤ R →
      rightEdgeSum T b (edgeMomentTestAtCap T A a R) / (Ncount 0 T : ℝ) ≤
        (C * (a / (a - c)) / κ) *
          (T ^ (a / 2 - 1) * Real.exp (-a * (1 - A) * Real.log T) /
            Real.log T * Real.exp (-(a - c) * R)) := by
  intro R hR
  have hTp : 0 < T := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  have hNpos := (mul_pos (mul_pos hκ hTp) hL).trans_le hN
  let B := T ^ (a / 2 - 1) * Real.exp (-a * (1 - A) * Real.log T) /
    Real.log T * Real.exp (-(a - c) * R)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ C * (a / (a - c)) / κ :=
    div_nonneg (mul_nonneg hC (div_nonneg (hc.trans hca.le) (sub_nonneg.mpr hca.le))) hκ.le
  have hfactor : T ^ (a * (A - 1/2)) =
      T ^ (a / 2 - 1) * Real.exp (-a * (1 - A) * Real.log T) * T := by
    rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hTp, ← Real.exp_add]
    calc
      _ = Real.exp ((Real.log T * (a / 2 - 1) + -a * (1 - A) * Real.log T) + Real.log T) := by
        congr 1 <;> ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hTp]
  apply (div_le_iff₀ hNpos).mpr
  calc
    _ ≤ _ := rightEdgeSum_edgeMoment_le hT hb hA hz hC hc hca hR hd
    _ = (C * (a / (a - c)) / κ) * B * (κ * T * Real.log T) := by
      rw [hfactor]
      dsimp only [B]
      field_simp [hκ.ne', hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (mul_nonneg hK hB)

/-- The one-sided and reflected normalized moments, simultaneously at all cutoffs. -/
def NormalizedBellottiEdgeMoments (b c a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ R : ℝ, 0 ≤ R →
    let B := T ^ (a / 2 - 1) * Real.exp (-a*(1-bellottiAbscissa T)*Real.log T) /
      Real.log T * Real.exp (-(a - c)*R)
    rightEdgeSum T b (edgeMomentTest T a R) / (Ncount 0 T : ℝ) ≤ K * B ∧
    absoluteEdgeSum T b (edgeMomentTest T a R) / (Ncount 0 T : ℝ) ≤ 2 * K * B

theorem normalized_edgeMoments_of_density {b c a : ℝ} (hb : b ∈ Ioc (1 / 2 : ℝ) 1)
    (hc : 0 ≤ c) (hca : c < a) (hv : BellottiKorobovVinogradovCount)
    (hd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (bellottiAbscissa T - σ))) :
    NormalizedBellottiEdgeMoments b c a := by
  obtain ⟨C,hC,hcount⟩ := hd
  let κ : ℝ := 1 / (16 * Real.pi)
  let K := C * (a / (a - c)) / κ
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hK : 0 < K := div_pos (mul_pos hC (div_pos (hc.trans_lt hca) (sub_pos.mpr hca))) hκ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hcount, hv, eventually_count_ge_log, eventually_loglog_le_bellottiWidth 1
    (by norm_num), eventually_gt_atTop (Real.exp 1)] with T hcountT hzero hN hw hT
  have hT1 : 1 < T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans_lt hT
  have hL1 : 1 < Real.log T := by simpa using Real.log_lt_log (Real.exp_pos _) hT
  have hA : bellottiAbscissa T ≤ 1 := by
    have h := (div_nonneg (mul_nonneg zero_le_one (Real.log_pos hL1).le) (Real.log_pos hT1).le).trans hw
    linarith only [h]
  intro R hR
  have hright := normalized_rightEdgeSum_le_of_density hT1 hb.2 hA hzero hC.le hc hca hκ hN hcountT R hR
  refine ⟨hright, ?_⟩
  rw [absoluteEdgeSum_eq_twice_rightEdgeSum T b hb.1, mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hright (by norm_num)

theorem normalized_edgeMoments_of_lewko {b c a : ℝ} (hb : b ∈ Ioo (3 / 4 : ℝ) 1)
    (hc : 3 / (2 * b) < c) (hca : c < a) (hLw : LewkoDensityHypothesis)
    (hH : HuxleyDensityHypothesis) (hw : BellottiBoundedEdgeCount)
    (hv : BellottiKorobovVinogradovCount) : NormalizedBellottiEdgeMoments b c a := by
  have hb0 : 0 < b := by linarith only [hb.1]
  exact normalized_edgeMoments_of_density ⟨by linarith only [hb.1], hb.2.le⟩
    ((by positivity : (0:ℝ) ≤ 3 / (2 * b)).trans hc.le) hca hv
    (rightInclusiveCount_lewko_full_bellotti_width hb hc hLw hH hw hv)

/-- Numerical endpoint using Ford's three-halves density exponent in 1−σ. -/
theorem normalized_edgeMoments_three_halves_of_ford
    (hN : NearUnityDensityHypothesis (9 / 10) (5805 / 100) 15)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    NormalizedBellottiEdgeMoments (9999 / 10000) 1 (3 / 2) :=
  normalized_edgeMoments_of_density (by constructor <;> norm_num) (by norm_num) (by norm_num)
    hv (rightInclusiveCount_ford_one_full_bellotti_width hN hw hv)

/-- Any fixed density slope strictly between the TTY coefficient and the tilt
gives the corresponding decay in the localization radius. -/
theorem normalized_edgeMoments_of_tty_ford {b c a : ℝ}
    (hb : b ∈ Ioo (7 / 10 : ℝ) 1) (hc : 3 / (10 * b - 7) < c) (hca : c < a)
    (hTTY : TaoTrudgianYangShoulderDensity)
    (hN : NearUnityDensityHypothesis (9 / 10) (5805 / 100) 15)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    NormalizedBellottiEdgeMoments b c a := by
  have hd : 0 < 10 * b - 7 := by linarith only [hb.1]
  exact normalized_edgeMoments_of_density ⟨by linarith only [hb.1], hb.2.le⟩
    ((div_pos (by norm_num) hd).trans hc).le hca hv
    (rightInclusiveCount_tty_ford_full_bellotti_width hb hc hTTY hN hw hv)

/-- On the domain of the TTY coefficient, a strict three-halves margin exists
exactly to the right of nine tenths. -/
theorem tty_three_halves_margin_iff {b : ℝ} (hb : 7 / 10 < b) :
    (∃ c : ℝ, 3 / (10 * b - 7) < c ∧ c < 3 / 2) ↔ 9 / 10 < b := by
  have hd : 0 < 10 * b - 7 := by linarith only [hb]
  constructor
  · rintro ⟨c, hqc, hca⟩
    have h := (div_lt_iff₀ hd).mp (hqc.trans hca)
    linarith only [h]
  · intro hb'
    exact exists_between ((div_lt_iff₀ hd).mpr (by linarith only [hb']))

/-- TTY on a fixed compact shoulder and Ford near unity reach the endpoint
on each fixed strip starting strictly beyond nine tenths. -/
theorem normalized_edgeMoments_three_halves_of_tty_ford {b : ℝ}
    (hb : b ∈ Ioo (9 / 10 : ℝ) 1) (hTTY : TaoTrudgianYangShoulderDensity)
    (hN : NearUnityDensityHypothesis (9 / 10) (5805 / 100) 15)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ c : ℝ, 0 < c ∧ c < 3 / 2 ∧ NormalizedBellottiEdgeMoments b c (3 / 2) := by
  have hb' : 7 / 10 < b := by linarith only [hb.1]
  obtain ⟨c, hqc, hca⟩ := (tty_three_halves_margin_iff hb').mpr hb.1
  have hd : 0 < 10 * b - 7 := by linarith only [hb.1]
  exact ⟨c, (div_pos (by norm_num) hd).trans hqc, hca,
    normalized_edgeMoments_of_tty_ford ⟨hb', hb.2⟩ hqc hca hTTY hN hw hv⟩

end RiemannResearch.Analysis.ActualZeroOrdinate
