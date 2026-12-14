import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# From one microscopic window to the inverse-square kernel

Finite real-variable argument for the endpoint weight in RH/FZEndpointEstimates.md.
No separation of samples is required. Centers may lie across the cut at zero.
-/

noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.Analysis.FZInterval

def offset (x z : ℝ) := Int.fract (x - z + 1/2) - 1/2

def cell (L x z : ℝ) (w : ℝ) :=
  if L * |offset x z| ≤ 1/2 then w else 0

def soft (L x z : ℝ) (w : ℝ) := w / (1 + L * |offset x z|)^2

theorem offset_fract (x z : ℝ) : offset x (Int.fract z) = offset x z := by
  unfold offset
  rw [show x - Int.fract z + 1/2 = x-z+1/2 + (⌊z⌋ : ℝ) by rw [Int.fract]; ring,
    Int.fract_add_intCast]

theorem offset_shift {L x z v : ℝ} (hL : 1 < L)
    (hv : |L * offset x z - v| ≤ 1/2) :
    L * |offset x (z + v/L)| ≤ 1/2 := by
  have hl := zero_lt_one.trans hL
  have h : L * |offset x z - v/L| ≤ 1/2 := by
    rw [show L * |offset x z - v/L| = |L * (offset x z - v/L)| by rw [abs_mul,abs_of_pos hl],
      mul_sub,mul_div_cancel₀ _ hl.ne']
    exact hv
  have hh : |offset x z - v/L| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith
  obtain ⟨h1,h2⟩ := abs_lt.mp hh
  have he : offset x (z + v/L) = offset x z - v/L := by
    let j := ⌊x-z+1/2⌋
    have hq : x - (z + v/L) + 1/2 = (offset x z - v/L + 1/2) + (j : ℝ) := by
      rw [offset,Int.fract]
      dsimp only [j]
      ring
    change Int.fract (x - (z + v/L) + 1/2) - 1/2 = _
    rw [hq,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring
  rwa [he]

def coeff (n : ℕ) : ℝ := 2 * (1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+2))

theorem coeff_id (n : ℕ) : coeff n = 2 / (((n : ℝ)+1)*((n : ℝ)+2)) := by
  unfold coeff
  field_simp
  ring

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by rw [coeff_id]; positivity

theorem coeff_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n = 2 * (1 - 1 / ((N : ℝ)+1)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,coeff,Nat.cast_succ,add_assoc (n : ℝ) 1 1]
    norm_num
    ring

def shifted (L x z w : ℝ) (n : ℕ) :=
  cell L x (z + ((n : ℝ)+1/2)/L) w + cell L x (z + (-((n : ℝ)+1/2))/L) w

theorem cell_nonneg (L x z : ℝ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ cell L x z w := by
  unfold cell
  split <;> simp [hw]

theorem soft_majorant {L x z w : ℝ} (hL : 1 < L) (hw : 0 ≤ w) {N : ℕ}
    (hN : L < N) :
    soft L x z w ≤ ∑ n ∈ Finset.range N, coeff n * shifted L x z w n := by
  have hl := zero_lt_one.trans hL
  let t := L * |offset x z|
  have ht : 0 ≤ t := mul_nonneg hl.le (abs_nonneg _)
  let n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn' : t < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hnN : n ∈ Finset.range N := by
    have h : |offset x z| ≤ 1 := by
      unfold offset
      have h1 := Int.fract_nonneg (x-z+1/2)
      have h2 := Int.fract_lt_one (x-z+1/2)
      rw [abs_le]
      constructor <;> linarith
    rw [Finset.mem_range]
    exact_mod_cast (hn.trans (mul_le_of_le_one_right hl.le h)).trans_lt hN
  have hw' : w ≤ shifted L x z w n := by
    unfold shifted
    dsimp only [t] at hn hn'
    rcases le_total 0 (offset x z) with hp|hp
    · rw [abs_of_nonneg hp] at hn hn'
      have hk := offset_shift (x:=x) (z:=z) (v:=(n : ℝ)+1/2) hL
        (abs_le.mpr ⟨by linarith,by linarith⟩)
      apply le_add_of_le_of_nonneg _ (cell_nonneg _ _ _ hw)
      rw [cell,if_pos hk]
    · rw [abs_of_nonpos hp] at hn hn'
      have hk := offset_shift (x:=x) (z:=z) (v:=-((n : ℝ)+1/2)) hL
        (abs_le.mpr ⟨by linarith,by linarith⟩)
      apply le_add_of_nonneg_of_le (cell_nonneg _ _ _ hw)
      rw [cell,if_pos hk]
  refine le_trans ?_ (Finset.single_le_sum (f:=fun k => coeff k * shifted L x z w k)
    (fun k _ => mul_nonneg (coeff_nonneg k)
      (add_nonneg (cell_nonneg _ _ _ hw) (cell_nonneg _ _ _ hw))) hnN)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' (coeff_nonneg n))
  change w / (1 + t)^2 ≤ _
  rw [div_eq_mul_inv,mul_comm w,coeff_id]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 1 + (n : ℝ) by positivity)
    (add_le_add_right hn 1) 2]

theorem soft_of_cells {ι : Type*} [Fintype ι] (x w : ι → ℝ) {L A : ℝ}
    (hL : 1 < L) (hw : ∀ i, 0 ≤ w i) (hA : 0 ≤ A)
    (hc : ∀ z : ℝ, (∑ i, cell L (x i) z (w i)) ≤ A) (z : ℝ) :
    (∑ i, soft L (x i) z (w i)) ≤ 4*A := by
  obtain ⟨N,hN⟩ := exists_nat_gt L
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    soft_majorant (x:=x i) (z:=z) hL (hw i) hN).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ n ∈ Finset.range N, coeff n * (A+A) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (coeff_nonneg n)
      unfold shifted
      rw [Finset.sum_add_distrib]
      exact add_le_add (hc _) (hc _)
    _ ≤ 4*A := by
      rw [← Finset.sum_mul,coeff_sum]
      linarith [mul_nonneg (by positivity : 0 ≤ 1 / ((N : ℝ)+1)) hA]

theorem cell_le_soft {L x z w : ℝ} (hL : 0 ≤ L) (hw : 0 ≤ w) :
    cell L x z w ≤ (9/4) * soft L x z w := by
  unfold cell soft
  split
  · rename_i h
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (9/4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hw
    nlinarith [mul_nonneg hL (abs_nonneg (offset x z))]
  · positivity

end RiemannResearch.Analysis.FZInterval
