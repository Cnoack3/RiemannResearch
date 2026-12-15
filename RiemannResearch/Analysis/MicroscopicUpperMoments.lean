import RiemannResearch.Analysis.MicroscopicTailLayers
import RiemannResearch.Analysis.MicroscopicExponentialTails
import Mathlib.Tactic

/-!
# Polynomially weighted tails with the original exponential rate

All integer powers use the same height and decay rate. The prefactor
depends on the power and the compact width bound.
-/

noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.MicroscopicCountTail
open ActualZeroOrdinate ActualZeroWindowVariance ZeroDPPRankVacancy

def tailWeight (c : ℝ) (p j : ℕ) := ((j:ℝ)+1)^p * Real.exp (-c * (j:ℝ))

theorem tailWeight_summable {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable (tailWeight c p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul p hc)
  refine (h.mul_right (Real.exp c)).congr fun n => ?_
  simp only [tailWeight, Nat.cast_add, Nat.cast_one, mul_assoc, ← Real.exp_add,
    show -c*((n:ℝ)+1)+c = -c*(n:ℝ) by ring]

theorem upperMoment_bound {T h A c : ℝ} (ht : 0 < T) (ha : 0 ≤ A) (hc : 0 < c)
    (hx : ∀ j : ℕ, exceedanceMass T h j ≤ A * Real.exp (-c * (j:ℝ))) (J p : ℕ) :
    upperMoment T h J p ≤
      (A * ∑' j, tailWeight c p j) * ((J:ℝ)+1)^p * Real.exp (-c*(J:ℝ)) := by
  let W := A * ((J:ℝ)+1)^p * Real.exp (-c*(J:ℝ))
  have hw : 0 ≤ W := by unfold W; positivity
  rw [upperMoment_eq]
  refine le_trans (b := ∑ j ∈ Finset.range (Fintype.card (Copies T)), W * tailWeight c p j) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    have hm : 0 ≤ exceedanceMass T h (J+j+1) :=
      div_nonneg measureReal_nonneg ht.le
    have hs : ((J+j+1:ℕ):ℝ) ≤ ((J:ℝ)+1)*((j:ℝ)+1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) j]
    refine (mul_le_mul_of_nonneg_left
      ((sub_le_self _ hm).trans (hx (J+j))) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs p)
      (by positivity : 0 ≤ A * Real.exp (-c*((J+j:ℕ):ℝ)))).trans_eq ?_
    rw [mul_pow, Nat.cast_add, mul_add, Real.exp_add]
    unfold W tailWeight
    ring
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((tailWeight_summable hc p).sum_le_tsum _
    (fun i _ => by unfold tailWeight; positivity)) hw).trans_eq ?_
  unfold W
  ring

/-- The strike, moment order and width are simultaneous. No step of
the proof below changes the exponent from the given exceedance bound. -/
theorem uniform_upper_moments :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ b : ℝ, b ≤ B → ∀ J p : ℕ,
        upperMoment T (b / (Real.log T / (2 * Real.pi))) J p ≤
          (A * ∑' j, tailWeight c p j) * ((J:ℝ)+1)^p * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_exponential_counts
  refine ⟨c,hc,?_⟩
  intro B hB
  obtain ⟨A,hA,he⟩ := h B hB
  refine ⟨A,hA,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with T hl ht
  exact fun b hb J p => upperMoment_bound ht hA.le hc (hl b hb) J p

theorem uniform_square_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ b : ℝ, b ≤ B → ∀ J : ℕ,
        truncatedWindowSecondMoment T b J ≤ C * ((J:ℝ)+1)^2 * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_upper_moments
  refine ⟨c,hc,?_⟩
  intro B hB
  obtain ⟨A,hA,he⟩ := h B hB
  refine ⟨A * ∑' j, tailWeight c 2 j, mul_nonneg hA.le (tsum_nonneg fun j => ?_), ?_⟩
  · unfold tailWeight
    positivity
  exact he.mono fun _ hh b hb J => hh b hb J 2

/-- A single sufficiently large height threshold works for every
integer order and every smaller positive exponential rate. -/
theorem uniform_pure_moment_tails :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 ≤ B → ∃ H : ℝ, ∀ d : ℝ, 0 < d → d < c → ∀ p : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, H ≤ T → ∀ b : ℝ, b ≤ B → ∀ J : ℕ,
        upperMoment T (b / (Real.log T / (2 * Real.pi))) J p ≤ C * Real.exp (-d*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_upper_moments
  refine ⟨c,hc,?_⟩
  intro B hB
  obtain ⟨A,hA,he⟩ := h B hB
  obtain ⟨H,hH⟩ := eventually_atTop.mp he
  refine ⟨H,?_⟩
  intro d _ hd p
  have hn (x : ℝ) (j : ℕ) : 0 ≤ tailWeight x p j := by unfold tailWeight; positivity
  have hm : 0 ≤ A * ∑' j, tailWeight c p j := mul_nonneg hA.le (tsum_nonneg (hn c))
  refine ⟨(A * ∑' j, tailWeight c p j) * ∑' j, tailWeight (c-d) p j,
    mul_nonneg hm (tsum_nonneg (hn _)),?_⟩
  intro T ht b hb J
  refine (hH T ht b hb J p).trans ?_
  have hs := (tailWeight_summable (sub_pos.mpr hd) p).le_tsum J (fun j _ => hn _ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hm)
    (Real.exp_pos _).le)
  have hex : Real.exp (-c*(J:ℝ)) = Real.exp (-(c-d)*(J:ℝ)) * Real.exp (-d*(J:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hex, show tailWeight (c-d) p J =
    ((J:ℝ)+1)^p * Real.exp (-(c-d)*(J:ℝ)) from rfl]
  exact le_of_eq (by ring)

/-- info: 'RiemannResearch.Analysis.MicroscopicCountTail.uniform_upper_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_upper_moments

/-- info: 'RiemannResearch.Analysis.MicroscopicCountTail.uniform_pure_moment_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_pure_moment_tails

end RiemannResearch.Analysis.MicroscopicCountTail
