import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# Frequency cells for the maximal horizontal mean square

For a common envelope of the squared values and squared derivatives of all
prefixes, a bad cell of length `h` consumes at least `h * ε^2 / 2` of the
integral. The prefix and the point of failure can vary from cell to cell.
The grid can include one cell beyond the last frequency of interest.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace RiemannResearch.Analysis.HorizontalCellSquare

private theorem integral_square_mean_le {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in a..b, g t)^2 ≤ (b-a) * ∫ t in a..b, (g t)^2 := by
  let h := b - a
  let v := ∫ t in a..b, g t
  have hh : 0 < h := sub_pos.mpr hab
  have h₁ : Continuous (fun t => h^2 * (g t)^2) := continuous_const.mul (hg.pow 2)
  have h₂ : Continuous (fun t => (2*h*v) * g t) := continuous_const.mul hg
  have hid : (∫ t in a..b, (h*g t-v)^2) =
      h^2 * (∫ t in a..b, (g t)^2) - (2*h*v)*v + h*v^2 := by
    calc
      _ = ∫ t in a..b, (h^2*(g t)^2 - (2*h*v)*g t) + v^2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (f := fun t => h^2*(g t)^2 - (2*h*v)*g t)
          (g := fun _ => v^2) ((h₁.sub h₂).intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b),
          intervalIntegral.integral_sub (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun t => sq_nonneg (h*g t-v))
  rw [hid] at hp
  change v^2 ≤ h * ∫ t in a..b, (g t)^2
  apply (mul_le_mul_iff_of_pos_left hh).mp
  nlinarith only [hp]

private theorem ordered_variation {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {a b x y : ℝ} (hay : a ≤ y) (hyx : y ≤ x) (hxb : x ≤ b) :
    ‖f x - f y‖ ≤ ∫ t in a..b, ‖f' t‖ := by
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
    (fun t _ => hf t) (hf'.intervalIntegrable y x)
  calc
    ‖f x - f y‖ = ‖∫ t in y..x, f' t‖ := by rw [hid]
    _ ≤ ∫ t in y..x, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hyx
    _ ≤ ∫ t in a..b, ‖f' t‖ := intervalIntegral.integral_mono_interval hay hyx hxb
      (ae_of_all _ fun _ => norm_nonneg _) (hf'.norm.intervalIntegrable a b)

/-- The one-dimensional cell inequality. Its constant is independent of the
interval and the function. Both endpoints are included. -/
theorem cell_value_sq {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (b-a) * ‖f x‖^2 ≤ 2 * ((∫ t in a..b, ‖f t‖^2) +
      (b-a)^2 * ∫ t in a..b, ‖f' t‖^2) := by
  let v := ∫ t in a..b, ‖f' t‖
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have h₁ : Continuous (fun t => 2 * ‖f t‖^2) := continuous_const.mul (hc.norm.pow 2)
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) : ‖f x‖^2 ≤ 2 * ‖f y‖^2 + 2*v^2 := by
    have hd : ‖f x - f y‖ ≤ v := by
      rcases le_total y x with h | h
      · exact ordered_variation hf hf' hy.1 h hx.2
      · rw [norm_sub_rev]
        exact ordered_variation hf hf' hx.1 h hy.2
    have hval : ‖f x‖ ≤ ‖f y‖ + v := by
      calc
        ‖f x‖ = ‖(f x - f y) + f y‖ := by rw [sub_add_cancel]
        _ ≤ ‖f x - f y‖ + ‖f y‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hs := pow_le_pow_left₀ (norm_nonneg (f x)) hval 2
    nlinarith only [hs, sq_nonneg (‖f y‖-v)]
  have havg := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (f := fun _ : ℝ => ‖f x‖^2) (g := fun y => 2 * ‖f y‖^2 + 2*v^2)
    (continuous_const.intervalIntegrable a b) ((h₁.add continuous_const).intervalIntegrable a b)
    hpoint
  simp only [intervalIntegral.integral_add (h₁.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at havg
  have hv : v^2 ≤ (b-a) * ∫ t in a..b, ‖f' t‖^2 := integral_square_mean_le hab hf'.norm
  nlinarith only [havg, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hab.le)]

/-- Grid endpoints at a fixed positive width. -/
def gridEdge (h : ℝ) (i : ℕ) : ℝ := (i : ℝ)*h

/-- Every point of a closed grid cell, including both ends, is tested. -/
def gridCell (h : ℝ) (i : ℕ) : Set ℝ := Icc (gridEdge h i) (gridEdge h (i+1))

private theorem grid_width (h : ℝ) (i : ℕ) : gridEdge h (i+1) - gridEdge h i = h := by
  simp [gridEdge, add_mul]

/-- If `W` majorizes the combined square of each prefix and its derivative,
then a common integral budget bounds the number of cells bad for any prefix.
The point and prefix witnessing a bad cell can both depend on the cell. -/
theorem maximal_bad_cell_count {M : Type*} (f f' : M → ℝ → ℂ)
    (hf : ∀ m t, HasDerivAt (f m) (f' m t) t) (hf' : ∀ m, Continuous (f' m))
    {h ε B : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) {N : ℕ} (bad : Finset ℕ)
    (hbad : bad ⊆ Finset.range N) (W : ℝ → ℝ) (hW : Continuous W)
    (hnn : ∀ t, 0 ≤ W t) (hdom : ∀ m t, ‖f m t‖^2 + h^2*‖f' m t‖^2 ≤ W t)
    (hbudget : (∫ t in 0..gridEdge h N, W t) ≤ B)
    (hwitness : ∀ i ∈ bad, ∃ m x, x ∈ gridCell h i ∧ ε ≤ ‖f m x‖) :
    (bad.card : ℝ) * h * ε^2 ≤ 2 * B := by
  let energy (i : ℕ) := ∫ t in (gridEdge h i)..(gridEdge h (i+1)), W t
  have horder (i : ℕ) : gridEdge h i < gridEdge h (i+1) := by
    linarith only [grid_width h i, hh]
  have hcell (i : ℕ) (hi : i ∈ bad) : h * ε^2 ≤ 2 * energy i := by
    obtain ⟨m, x, hx, hlarge⟩ := hwitness i hi
    have hc : Continuous (f m) := continuous_iff_continuousAt.mpr fun t => (hf m t).continuousAt
    have hd₁ : Continuous (fun t => ‖f m t‖^2) := hc.norm.pow 2
    have hd₂ : Continuous (fun t => h^2 * ‖f' m t‖^2) :=
      continuous_const.mul ((hf' m).norm.pow 2)
    have hlocal := cell_value_sq (hf m) (hf' m) (horder i) hx
    rw [grid_width] at hlocal
    have hcmp := intervalIntegral.integral_mono (μ := volume) (horder i).le
      ((hd₁.add hd₂).intervalIntegrable _ _) (hW.intervalIntegrable _ _)
      (fun t => hdom m t)
    change (∫ t in (gridEdge h i)..(gridEdge h (i+1)), ‖f m t‖^2 + h^2*‖f' m t‖^2) ≤
      (∫ t in (gridEdge h i)..(gridEdge h (i+1)), W t) at hcmp
    rw [intervalIntegral.integral_add (hd₁.intervalIntegrable _ _) (hd₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hcmp
    change h * ε^2 ≤ 2 * ∫ t in (gridEdge h i)..(gridEdge h (i+1)), W t
    calc
      _ ≤ h * ‖f m x‖^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hlarge 2) hh.le
      _ ≤ _ := hlocal.trans (by linarith only [hcmp])
  have hsum : (∑ i ∈ bad, energy i) ≤ B := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, energy i := Finset.sum_le_sum_of_subset_of_nonneg hbad
        (fun i _ _ => intervalIntegral.integral_nonneg_of_forall (horder i).le hnn)
      _ = ∫ t in (gridEdge h 0)..(gridEdge h N), W t :=
        intervalIntegral.sum_integral_adjacent_intervals (a := gridEdge h)
          (fun k _ => hW.intervalIntegrable _ _)
      _ ≤ B := by simpa [gridEdge] using hbudget
  calc
    _ = ∑ _i ∈ bad, h * ε^2 := by simp [mul_assoc]
    _ ≤ ∑ i ∈ bad, 2 * energy i := Finset.sum_le_sum hcell
    _ = 2 * ∑ i ∈ bad, energy i := (Finset.mul_sum ..).symm
    _ ≤ 2*B := by linarith only [hsum]

/-! ## From interval square estimates to a simultaneous prefix envelope -/

/-- Sum of a consecutive block of labels in an ordered, zero-padded list. -/
def blockSum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (a n : ℕ) : A :=
  ∑ i ∈ Finset.range n, f (a+i)

private theorem blockSum_add {A : Type*} [AddCommMonoid A] (f : ℕ → A) (a n m : ℕ) :
    blockSum f a (n+m) = blockSum f a n + blockSum f (a+n) m := by
  simp only [blockSum, Finset.sum_range_add, Nat.add_assoc]

/-- Sum of the squared block sums over the whole binary tree above an interval
of length `2^k`. Each level partitions the ambient interval. -/
def binaryEnergy (f : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, a => ‖blockSum f a 1‖^2
  | k+1, a => ‖blockSum f a (2^(k+1))‖^2 + binaryEnergy f k a + binaryEnergy f k (a+2^k)

private theorem binaryEnergy_nonneg (f : ℕ → ℂ) (k a : ℕ) : 0 ≤ binaryEnergy f k a := by
  induction k generalizing a with
  | zero => exact sq_nonneg _
  | succ k ih => exact add_nonneg (add_nonneg (sq_nonneg _) (ih a)) (ih _)

private theorem root_le_binaryEnergy (f : ℕ → ℂ) (k a : ℕ) :
    ‖blockSum f a (2^k)‖^2 ≤ binaryEnergy f k a := by
  cases k with
  | zero => simp [binaryEnergy]
  | succ k =>
    change _ ≤ ‖blockSum f a (2^(k+1))‖^2 + binaryEnergy f k a + binaryEnergy f k (a+2^k)
    linarith only [binaryEnergy_nonneg f k a, binaryEnergy_nonneg f k (a+2^k)]

private theorem prefix_step {n u v e : ℝ} (hn : 0 < n) (h : v^2 ≤ n*e) :
    (u+v)^2 ≤ (n+1)*(u^2+e) := by
  apply (mul_le_mul_iff_of_pos_left hn).mp
  nlinarith only [sq_nonneg (n*u-v), mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ n+1)]

/-- A maximal inequality for every prefix of a binary interval. No separation
of ordinates or choice of a maximizing prefix is needed. -/
theorem prefix_sq_le_binaryEnergy (f : ℕ → ℂ) (k a m : ℕ) (hm : m ≤ 2^k) :
    ‖blockSum f a m‖^2 ≤ ((k : ℝ)+1)*binaryEnergy f k a := by
  induction k generalizing a m with
  | zero =>
    have hm' : m = 0 ∨ m = 1 := by norm_num at hm; omega
    rcases hm' with rfl | rfl <;> simp [blockSum, binaryEnergy, sq_nonneg]
  | succ k ih =>
    let q : ℕ := 2^k
    have hm' : m ≤ q+q := by simpa [q, pow_succ, Nat.mul_two] using hm
    have hnext : ((k+1 : ℕ) : ℝ)+1 = ((k : ℝ)+1)+1 := by push_cast; ring
    rw [hnext]
    have hn : 0 < (k : ℝ)+1 := by positivity
    have hchildren : binaryEnergy f k a + binaryEnergy f k (a+q) ≤
        binaryEnergy f (k+1) a := by
      change _ ≤ ‖blockSum f a (2^(k+1))‖^2 + _ + _
      linarith only [sq_nonneg ‖blockSum f a (2^(k+1))‖]
    by_cases small : m ≤ q
    · have h₁ := ih a m small
      have h₂ : binaryEnergy f k a ≤ binaryEnergy f (k+1) a := by
        linarith only [hchildren, binaryEnergy_nonneg f k (a+q)]
      calc
        _ ≤ ((k : ℝ)+1)*binaryEnergy f k a := h₁
        _ ≤ ((k : ℝ)+1)*binaryEnergy f (k+1) a := mul_le_mul_of_nonneg_left h₂ hn.le
        _ ≤ _ := by nlinarith only [binaryEnergy_nonneg f (k+1) a]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ m by omega)
      have hl : l ≤ q := by omega
      have hright := ih (a+q) l hl
      have hleft := root_le_binaryEnergy f k a
      have hwhole : ‖blockSum f a q‖^2 + binaryEnergy f k (a+q) ≤ binaryEnergy f (k+1) a := by
        exact (add_le_add hleft le_rfl).trans hchildren
      rw [blockSum_add]
      calc
        _ ≤ (‖blockSum f a q‖ + ‖blockSum f (a+q) l‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ (((k : ℝ)+1)+1)*(‖blockSum f a q‖^2 + binaryEnergy f k (a+q)) :=
          prefix_step hn hright
        _ ≤ _ := mul_le_mul_of_nonneg_left hwhole (by positivity)

private theorem continuous_block (f : ℕ → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (a m : ℕ) :
    Continuous (fun t => blockSum (fun i => f i t) a m) :=
  continuous_finsetSum _ (fun i _ => hf (a+i))

private theorem continuous_binaryEnergy (f : ℕ → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (k a : ℕ) :
    Continuous (fun t => binaryEnergy (fun i => f i t) k a) := by
  induction k generalizing a with
  | zero => exact (continuous_block f hf a 1).norm.pow 2
  | succ k ih => exact (((continuous_block f hf a _).norm.pow 2).add (ih a)).add (ih _)

/-- Integrating the binary tree costs one factor `k+1`: every level uses the
same diagonal budget because the two child weight sums add to the parent. -/
theorem integral_binaryEnergy_le (f : ℕ → ℝ → ℂ) (hf : ∀ i, Continuous (f i))
    (w : ℕ → ℝ) (C V : ℝ)
    (hblock : ∀ a k : ℕ, (∫ t in 0..V, ‖blockSum (fun i => f i t) a (2^k)‖^2) ≤
      C * blockSum w a (2^k)) (k a : ℕ) :
    (∫ t in 0..V, binaryEnergy (fun i => f i t) k a) ≤
      ((k : ℝ)+1) * C * blockSum w a (2^k) := by
  induction k generalizing a with
  | zero => simpa [binaryEnergy] using hblock a 0
  | succ k ih =>
    let q : ℕ := 2^k
    have he : blockSum w a (2^(k+1)) = blockSum w a q + blockSum w (a+q) q := by
      simp only [pow_succ, Nat.mul_two, blockSum_add, q]
    have hroot := hblock a (k+1)
    rw [he] at hroot ⊢
    have hleft := ih a
    have hright := ih (a+q)
    have c₀ : Continuous (fun t => ‖blockSum (fun i => f i t) a (2^(k+1))‖^2) :=
      (continuous_block f hf a (2^(k+1))).norm.pow 2
    have c₁ := continuous_binaryEnergy f hf k a
    have c₂ := continuous_binaryEnergy f hf k (a+q)
    have csum : Continuous (fun t => ‖blockSum (fun i => f i t) a (2^(k+1))‖^2 +
      binaryEnergy (fun i => f i t) k a) := c₀.add c₁
    let rootF := fun t : ℝ => ‖blockSum (fun i => f i t) a (2^(k+1))‖^2
    let leftF := fun t : ℝ => binaryEnergy (fun i => f i t) k a
    let rightF := fun t : ℝ => binaryEnergy (fun i => f i t) k (a+q)
    calc
      _ = (∫ t in 0..V, rootF t + leftF t) + (∫ t in 0..V, rightF t) :=
        intervalIntegral.integral_add (f := fun t => rootF t + leftF t) (g := rightF)
          (csum.intervalIntegrable 0 V) (c₂.intervalIntegrable 0 V)
      _ = ((∫ t in 0..V, rootF t) + (∫ t in 0..V, leftF t)) + (∫ t in 0..V, rightF t) :=
        congrArg (fun x : ℝ => x + (∫ t in 0..V, rightF t))
          (intervalIntegral.integral_add (f := rootF) (g := leftF)
            (c₀.intervalIntegrable 0 V) (c₁.intervalIntegrable 0 V))
      _ ≤ _ := (add_le_add (add_le_add hroot hleft) hright).trans_eq (by push_cast; ring)

/-- A shared continuous envelope for *all* prefixes, with an explicit integrated
cost in the padded length. Separate block estimates for value and derivative
acquire only a squared logarithm of that length. -/
theorem maximal_square_of_block_bounds (f g : ℕ → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (w : ℕ → ℝ) (A B h V : ℝ) (k : ℕ)
    (hfblock : ∀ a l : ℕ, (∫ t in 0..V, ‖blockSum (fun i => f i t) a (2^l)‖^2) ≤
      A * blockSum w a (2^l))
    (hgblock : ∀ a l : ℕ, (∫ t in 0..V, ‖blockSum (fun i => g i t) a (2^l)‖^2) ≤
      B * blockSum w a (2^l)) :
    ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 ≤ W t) ∧
      (∀ m ≤ 2^k, ∀ t, ‖blockSum (fun i => f i t) 0 m‖^2 +
        h^2*‖blockSum (fun i => g i t) 0 m‖^2 ≤ W t) ∧
      (∫ t in 0..V, W t) ≤ ((k : ℝ)+1)^2 * (A+h^2*B) * blockSum w 0 (2^k) := by
  let W₁ := fun t => binaryEnergy (fun i => f i t) k 0
  let W₂ := fun t => binaryEnergy (fun i => g i t) k 0
  let L := (k : ℝ)+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have c₁ : Continuous W₁ := continuous_binaryEnergy f hf k 0
  have c₂ : Continuous W₂ := continuous_binaryEnergy g hg k 0
  refine ⟨fun t => L*(W₁ t + h^2*W₂ t), continuous_const.mul (c₁.add (continuous_const.mul c₂)),
    fun t => mul_nonneg hL (add_nonneg (binaryEnergy_nonneg _ _ _)
      (mul_nonneg (sq_nonneg _) (binaryEnergy_nonneg _ _ _))), ?_, ?_⟩
  · intro m hm t
    have h₁ : ‖blockSum (fun i => f i t) 0 m‖^2 ≤ L*W₁ t := prefix_sq_le_binaryEnergy _ k 0 m hm
    have h₂ : ‖blockSum (fun i => g i t) 0 m‖^2 ≤ L*W₂ t := prefix_sq_le_binaryEnergy _ k 0 m hm
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)]
  · have h₁ : (∫ t in 0..V, W₁ t) ≤ L*A*blockSum w 0 (2^k) :=
      integral_binaryEnergy_le f hf w A V hfblock k 0
    have h₂ : (∫ t in 0..V, W₂ t) ≤ L*B*blockSum w 0 (2^k) :=
      integral_binaryEnergy_le g hg w B V hgblock k 0
    have cscaled : Continuous (fun t => h^2 * W₂ t) := continuous_const.mul c₂
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (c₁.intervalIntegrable 0 V)
        (cscaled.intervalIntegrable 0 V), intervalIntegral.integral_const_mul]
    change _ ≤ L^2*(A+h^2*B)*blockSum w 0 (2^k)
    have hh₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ hh₂) hL]

open Filter
open scoped ENNReal NNReal

/-- If the grid count is eventually `O((2^d)^j)` for each strict exponent
`d > D`, all strict Hausdorff costs are summable even after accounting for
`(j+1)^2` eligible positive and negative harmonics in block `j`. -/
theorem dyadic_cost_of_count (count : ℕ → ℕ) {D : ℝ≥0}
    (hc : ∀ d : ℝ, (D : ℝ) < d → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ j : ℕ in atTop, (count j : ℝ) ≤ C * ((2 : ℝ)^d)^j)
    (s : ℝ≥0) (hs : D < s) :
    (∑' j : ℕ, (((j+1)^2 : ℕ) : ℝ≥0∞) * (count j : ℝ≥0∞) *
      (ENNReal.ofReal ((1/2 : ℝ)^j))^(s : ℝ)) ≠ ∞ := by
  let d : ℝ := ((D : ℝ) + (s : ℝ))/2
  have hDs : (D : ℝ) < (s : ℝ) := hs
  have hd : (D : ℝ) < d := by dsimp [d]; linarith
  have hds : d < (s : ℝ) := by dsimp [d]; linarith
  obtain ⟨C, hC, hbound⟩ := hc d hd
  let r := (2 : ℝ)^(d - (s : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hds)
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr1
  have hratio : (2 : ℝ)^d * ((1/2 : ℝ)^(s : ℝ)) = r := by
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),
      ← div_eq_mul_inv, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  have hpoly : Summable (fun j : ℕ => ((j : ℝ)+1)^2 * r^j) := by
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h₀ := summable_geometric_of_norm_lt_one hnorm
    apply ((h₂.add (h₁.mul_left 2)).add h₀).congr
    intro j
    change ((j : ℝ)^2 * r^j + 2 * ((j : ℝ)^1 * r^j)) + r^j = ((j : ℝ) + 1)^2 * r^j
    ring
  let content (j : ℕ) : ℝ := ((j : ℝ)+1)^2 * (count j : ℝ) *
    (((1/2 : ℝ)^j)^(s : ℝ))
  have hsum : Summable content := by
    apply Summable.of_norm_bounded_eventually_nat (hpoly.mul_left C)
    filter_upwards [hbound] with j hj
    have hnon : 0 ≤ content j := by dsimp [content]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    change ((j : ℝ)+1)^2 * (count j : ℝ) * (((1/2 : ℝ)^j)^(s : ℝ)) ≤
      C * (((j : ℝ)+1)^2 * r^j)
    calc
      _ ≤ ((j : ℝ)+1)^2 * (C*((2 : ℝ)^d)^j) * (((1/2 : ℝ)^j)^(s : ℝ)) := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1/2) (s : ℝ) j, ← hratio, mul_pow]
        ring
  have heq (j : ℕ) : (((j+1)^2 : ℕ) : ℝ≥0∞) * (count j : ℝ≥0∞) *
      (ENNReal.ofReal ((1/2 : ℝ)^j))^(s : ℝ) = ENNReal.ofReal (content j) := by
    have hcast : ((j : ℝ)+1)^2 = (((j+1)^2 : ℕ) : ℝ) := by push_cast; rfl
    dsimp only [content]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (1/2 : ℝ)^j),
      ENNReal.ofReal_mul (show 0 ≤ ((j : ℝ)+1)^2 * (count j : ℝ) by positivity),
      ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [hcast, ENNReal.ofReal_natCast]
  simp_rw [heq]
  exact hsum.tsum_ofReal_ne_top

end RiemannResearch.Analysis.HorizontalCellSquare
