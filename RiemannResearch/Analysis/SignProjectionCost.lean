import RiemannResearch.Analysis.SignCompression
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of projecting the critical vectors

Recenter the upper block diagonal at 2 + √2. The available coefficient
for the projected length is then 2(1 + √2). We retain every square.
This controls the loss in a one-sided test of the unprojected pair kernel.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.SignCompression

def projectionRate : ℝ := 1 + Real.sqrt 2

theorem projectionRate_pos : 0 < projectionRate := by unfold projectionRate; positivity

namespace Frame
variable {ι : Type*} [Fintype ι] {D : ℝ} (F : Frame ι D)

def projectedMass := ∑ i, F.a i

def rankSlack :=
  (3 + 2 * Real.sqrt 2) * (D - Fintype.card ι - 2 * F.r) +
    ∑ l, (F.b l - 2 - Real.sqrt 2)^2

theorem rankSlack_nonneg : 0 ≤ F.rankSlack := by
  have hr := sub_nonneg.mpr F.rank
  unfold rankSlack
  positivity

/-- Changing the center to 2+s permits any nonnegative test cost 1+s,
with a price proportional to the off-line count. -/
theorem variable_completion (s : ℝ) :
    F.remainder + (s^2 / 2) * (D - Fintype.card ι) =
      2 * s * F.projectedMass + (∑ i, F.a i ^ 2) +
      ((s + 2)^2 / 2) * (D - Fintype.card ι - 2 * F.r) +
        ∑ l, (F.b l - 2 - s)^2 := by
  have ht : (∑ l, F.b l) = D - Fintype.card ι + ∑ i, F.a i := F.trace
  have hs : (∑ l, (F.b l - 2 - s)^2) =
      (∑ l, (F.b l - 2)^2) - 2 * s * (∑ l, F.b l) +
        (F.r : ℝ) * (4 * s + s^2) := by
    have he (l : Fin F.r) : (F.b l - 2 - s)^2 =
        (F.b l - 2)^2 - 2 * s * F.b l + (4 * s + s^2) := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold remainder projectedMass
  rw [hs, ht]
  ring

theorem rank_completion :
    D - Fintype.card ι + F.remainder =
      2 * Real.sqrt 2 * F.projectedMass + (∑ i, F.a i ^ 2) + F.rankSlack := by
  have hc := F.variable_completion (Real.sqrt 2)
  have hp : (Real.sqrt 2 + 2)^2 / 2 = 3 + 2 * Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hp, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hc
  unfold rankSlack
  linarith only [hc]

theorem projectedMass_sq_le :
    F.projectedMass^2 ≤ D * ∑ i, F.a i ^ 2 := by
  have hc : (Fintype.card ι : ℝ) ≤ D := by
    linarith only [F.rank, Nat.cast_nonneg (α := ℝ) F.r]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) F.a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

variable [DecidableEq ι]

theorem energy_projection (x : ι → ℝ) (h : ℝ) :
    F.energy = D + F.far x h + 2 * projectionRate * F.projectedMass +
      (∑ i, F.a i ^ 2) + F.rankSlack +
        ∑ i, ∑ j ∈ near x h i, F.g i j := by
  have he := F.energy_eq x h
  simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have hc := F.rank_completion
  unfold projectionRate projectedMass
  unfold projectedMass at hc
  linarith only [he,hc]

/-- The test score may use unprojected entries if its total linear cost
in the fitted subspace is at most 2(1 + √2) times the projected mass. -/
theorem projectedMass_sq_of_score {x : ι → ℝ} {h S : ℝ}
    (hs : S ≤ F.far x h + 2 * projectionRate * F.projectedMass) :
    F.projectedMass^2 ≤ D * (F.energy - D - S) := by
  have hd : 0 ≤ D := by
    linarith only [F.rank, Nat.cast_nonneg (α := ℝ) F.r, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hn : 0 ≤ ∑ i, ∑ j ∈ near x h i, F.g i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine F.projectedMass_sq_le.trans (mul_le_mul_of_nonneg_left ?_ hd)
  linarith only [hs, F.energy_projection x h, hn, F.rankSlack_nonneg]

/-- If the test and the energy upper bound differ by at most δ² per
label, the actual far entries alone lose at most 2(1 + √2)δ per label. -/
theorem far_of_score {x : ι → ℝ} {h S δ : ℝ} (hd : 0 ≤ D) (hδ : 0 ≤ δ)
    (hs : S ≤ F.far x h + 2 * projectionRate * F.projectedMass)
    (he : F.energy - D - S ≤ δ ^ 2 * D) :
    S - 2 * projectionRate * δ * D ≤ F.far x h := by
  have hm : F.projectedMass ≤ δ * D := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (F.projectedMass_sq_of_score hs).trans
      ((mul_le_mul_of_nonneg_left he hd).trans_eq (by ring))
  linarith only [hs, mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * projectionRate from
    mul_nonneg (by norm_num) projectionRate_pos.le)]

/-- The separation loss after paying for the off-line rank is independent
of the size of the test norm. The original remainder is kept on the right. -/
theorem far_remainder_of_score {x : ι → ℝ} {h S δ s : ℝ} (hd : 0 ≤ D) (hδ : 0 ≤ δ)
    (hs : S ≤ F.far x h + 2 * (1 + s) * F.projectedMass -
      (s^2 / 2) * (D - Fintype.card ι))
    (he : F.energy - D - S ≤ δ ^ 2 * D) :
    S - 2 * δ * D ≤ F.far x h + F.remainder := by
  have hr := sub_nonneg.mpr F.rank
  have hc := F.variable_completion s
  have hsl : 0 ≤ ((s + 2)^2 / 2) * (D - Fintype.card ι - 2 * F.r) :=
    mul_nonneg (by positivity) hr
  have hb : 0 ≤ ∑ l, (F.b l - 2 - s)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : S + (∑ i, F.a i ^ 2) ≤ F.far x h + F.remainder + 2 * F.projectedMass := by
    linarith only [hs,hc,hsl,hb]
  have hn : 0 ≤ ∑ i, ∑ j ∈ near x h i, F.g i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE := F.energy_eq x h
  simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum] at hE
  have hO : 0 ≤ D - Fintype.card ι := (show (0:ℝ) ≤ 2 * F.r by positivity).trans F.rank
  have ha : (∑ i, F.a i ^ 2) ≤ δ ^ 2 * D := by
    unfold projectedMass at hl
    linarith only [hE,hn,hO,hl,he]
  have hm : F.projectedMass ≤ δ * D := by
    apply le_of_sq_le_sq _ (by positivity)
    exact F.projectedMass_sq_le.trans ((mul_le_mul_of_nonneg_left ha hd).trans_eq (by ring))
  have hp : 0 ≤ ∑ i, F.a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hl,hm,hp]

/-- info: 'RiemannResearch.Analysis.SignCompression.Frame.far_remainder_of_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_remainder_of_score

/-- info: 'RiemannResearch.Analysis.SignCompression.Frame.energy_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_projection

/-- info: 'RiemannResearch.Analysis.SignCompression.Frame.far_of_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_of_score

end Frame
end RiemannResearch.Analysis.SignCompression
