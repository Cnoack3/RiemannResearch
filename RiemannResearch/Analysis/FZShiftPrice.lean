import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZShiftPacket
import RiemannResearch.Analysis.FZEdgeHigh
import Mathlib.Tactic

/-!
# Integer costs for a signed polynomial on a reciprocal grid

For 1 ≤ k < m the triangular average is bounded by k/m, including
the two cells adjacent to the ends of the known interval. At all
other nodes the bound is m+1/(3m). Negative coefficients are kept
in the translation and may be discarded in the central cost.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CosinePacket

def tally (f : ℕ → ℤ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a::b, k => f k a + tally f b (k+1)

def total (b : List ℤ) := tally (fun _ z => z) b 0

def charge (m k : ℕ) (z : ℤ) :=
  max z 0 * (if 0 < k ∧ k < m then (3 : ℤ)*k else 3*(m : ℤ)^2+1)

def price (m : ℕ) (b : List ℤ) := tally (charge m) b 0

def grid (m : ℕ) := (1 : ℝ) / m

theorem grid_pos {m : ℕ} (hm : 0 < m) : 0 < grid m := by
  unfold grid
  positivity

theorem grid_le_one {m : ℕ} (hm : 0 < m) : grid m ≤ 1 :=
  (div_le_one (by positivity : 0 < (m : ℝ))).mpr (by exact_mod_cast (show 1 ≤ m from hm))

theorem lin_const (b : List ℤ) (x : ℝ) :
    lin b (fun _ => x) = (total b : ℝ)*x := by
  have aux (k : ℕ) : lin b (fun _ => x) = (tally (fun _ z => z) b k : ℝ)*x := by
    induction b generalizing k with
    | nil => simp [lin,tally]
    | cons a b ih =>
      rw [lin,tally,ih (k+1),Int.cast_add,add_mul]
  exact aux 0

end RiemannResearch.Analysis.CosinePacket

namespace RiemannResearch.Analysis.AnnularPairs
open CosinePacket

private theorem node_cost (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m)
    (k : ℕ) (z : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, z * (3*(m : ℝ) * shiftedPairs T (grid m) (k*grid m)) ≤
      (charge m k z : ℝ) + ε := by
  have hr := grid_pos hm
  have hm' : 0 < (m : ℝ) := by positivity
  rcases le_or_gt z 0 with hz|hz
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    rw [charge,max_eq_right hz,zero_mul,Int.cast_zero,zero_add]
    exact (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz)
      (mul_nonneg (by positivity) (shifted_nonneg ht hr _))).trans he.le
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  let δ := ε/(z*(3*(m : ℝ)))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (z : ℝ)*(3*m)*δ = ε := mul_div_cancel₀ _ (by positivity)
  by_cases hk : 0 < k ∧ k < m
  · have h₁ : grid m ≤ k*grid m :=
      le_mul_of_one_le_left hr.le (by exact_mod_cast (show 1 ≤ k from hk.1))
    have h₂ : k*grid m + grid m ≤ 1 := by
      rw [← add_one_mul,grid,mul_one_div,div_le_one hm']
      exact_mod_cast Nat.succ_le_of_lt hk.2
    filter_upwards [shifted_low_of_RH hRH hr h₁ h₂ hd] with T h
    rw [charge,max_eq_left hz.le,if_pos hk]
    push_cast
    have h₃ : (m : ℝ)*grid m = 1 := by unfold grid; field_simp
    linarith only [hδ,congrArg (fun y : ℝ => z*(3*(k : ℝ))*y) h₃,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (z : ℝ)*(3*m))]
  filter_upwards [translated_upper hRH hr (grid_le_one hm) hd] with T ht
  have h := ht ((k : ℝ)*grid m)
  rw [highTriangle_exact _ _ hr] at h
  rw [charge,max_eq_left hz.le,if_neg hk]
  push_cast
  have h₃ : (3*(m : ℝ))*(1/grid m+grid m/3) = 3*(m : ℝ)^2+1 := by
    unfold grid
    field_simp
  linarith only [hδ,he,congrArg (fun y : ℝ => (z : ℝ)*y) h₃,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (z : ℝ)*(3*m))]

theorem central_cost (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m)
    (b : List ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 3*(m : ℝ)*centralPacket b T (grid m) ≤ (price m b : ℝ) + ε := by
  have aux (k : ℕ) : ∀ᶠ T : ℝ in atTop,
      lin b (fun j => 3*(m : ℝ)*shiftedPairs T (grid m) ((k+j : ℕ)*grid m)) ≤
        (tally (charge m) b k : ℝ) + ε := by
    induction b generalizing k ε with
    | nil => exact Eventually.of_forall fun T => by simpa [lin,tally] using he.le
    | cons z b ih =>
      filter_upwards [node_cost hRH hm k z (half_pos he),
        ih (half_pos he) (k+1)] with T h h'
      rw [lin,tally,Int.cast_add,Nat.add_zero]
      have hs : (fun j : ℕ => 3*(m : ℝ)*shiftedPairs T (grid m) ((k+(j+1) : ℕ)*grid m)) =
          (fun j => 3*(m : ℝ)*shiftedPairs T (grid m) ((k+1+j : ℕ)*grid m)) := by
        funext j
        rw [show k+(j+1) = k+1+j by omega]
      rw [hs]
      linarith only [h,h']
  filter_upwards [aux 0] with T hT
  simpa only [Nat.zero_add,lin_scale,centralPacket,price] using hT

theorem shifted_packet_upper (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m)
    (a : List ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, (3*(m : ℝ))*shiftedPacket (lags a) T (grid m) c ≤
      2 * ((price m (lags a) : ℝ) + ε) := by
  filter_upwards [central_cost hRH hm (lags a) he,eventually_gt_atTop (1 : ℝ)] with T h ht
  intro c
  linarith only [h,mul_le_mul_of_nonneg_left (packet_dominance ht a (grid m) c)
    (by positivity : 0 ≤ 3 * (m : ℝ))]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_packet_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_packet_upper

end RiemannResearch.Analysis.AnnularPairs
