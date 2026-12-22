import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scale-independent bound on the number of large grid values

The sampled row is the signed prime series of PrimeMultiplicity. All
estimates here use the actual zeros under RH. The bound permits exceptional
nodes. See ORDINARY_PRIME_GRID.md for the separate ordinary-prime transfer.
-/
noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.PrimeMultiplicity

def scale (n : ℕ) := Real.sqrt ((n : ℝ) + 1)

def node (n k : ℕ) : ℝ := (k : ℝ) / scale n

def nodes (n : ℕ) (H : ℝ) := Finset.range (⌈H * scale n⌉₊ + 1)

theorem scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

theorem scale_one (n : ℕ) : 1 ≤ scale n := by
  have hp : 0 ≤ scale n := Real.sqrt_nonneg _
  nlinarith [scale_sq n, Nat.cast_nonneg (α := ℝ) n]

theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)

theorem node_bounds {n k : ℕ} {H : ℝ} (hh : 0 ≤ H) (hk : k ∈ nodes n H) :
    0 ≤ node n k ∧ node n k ≤ H + 1 := by
  have hs := scale_pos n
  have hc : (k : ℝ) ≤ (⌈H * scale n⌉₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have ht := Nat.ceil_lt_add_one (mul_nonneg hh hs.le)
  rw [node, div_le_iff₀ hs]
  exact ⟨by positivity, by linarith [scale_one n]⟩

theorem mesh_cover (n : ℕ) {x H : ℝ} (hx : 0 ≤ x) (hh : x ≤ H) :
    ∃ k ∈ nodes n H, ((n : ℝ) + 1) * (node n k - x) ^ 2 ≤ 1 / 4 := by
  have hs := scale_pos n
  let k : ℕ := ⌊x * scale n + 1 / 2⌋₊
  have hu : (k : ℝ) ≤ x * scale n + 1 / 2 := Nat.floor_le (by positivity)
  have hl : x * scale n + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ ⌈H * scale n⌉₊ := by
    by_contra! h
    have h' : (⌈H * scale n⌉₊ : ℝ) + 1 ≤ k := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [Nat.le_ceil (H * scale n), mul_le_mul_of_nonneg_right hh hs.le]
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
  rw [← scale_sq n, ← mul_pow, node, mul_sub, mul_div_cancel₀ _ hs.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl.le)]

private def step (x : ℝ) := x / (1 + |x|)

private theorem step_bounds (x : ℝ) : -1 ≤ step x ∧ step x ≤ 1 := by
  have hp : 0 < 1 + |x| := by positivity
  rw [step, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [le_abs_self x, neg_le_abs x]

private theorem step_cost (x : ℝ) :
    8 / (8 + x ^ 2) ≤ 11 * (step (x + 1) - step x) := by
  have ha : 0 < 1 + |x| := by positivity
  have hb : 0 < 1 + |x + 1| := by positivity
  have h₁ : (1 + |x|) * (1 + |x + 1|) ≤ (1 + |x|) * (2 + |x|) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_add_le x 1, abs_one (α := ℝ)]) ha.le
  have h₂ : 0 ≤ (x + 1) * |x| - x * |x + 1| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      linarith
    rw [abs_of_nonpos h]
    rcases le_total 0 (x + 1) with g|g
    · rw [abs_of_nonneg g]
      nlinarith
    rw [abs_of_nonpos g]
    linarith
  have h₃ : 1 / ((1 + |x|) * (1 + |x + 1|)) ≤ step (x + 1) - step x := by
    unfold step
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 11))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h₁, sq_nonneg (|x| - 4), sq_abs x]

private theorem step_sum (M : ℕ) (v : ℝ) :
    ∑ k ∈ Finset.range M, (8 : ℝ) / (8 + ((k : ℝ) - v) ^ 2) ≤ 22 := by
  let f (k : ℕ) := step ((k : ℝ) - v)
  have h : ∑ k ∈ Finset.range M, (8 : ℝ) / (8 + ((k : ℝ) - v) ^ 2) ≤
      11 * ∑ k ∈ Finset.range M, (f (k + 1) - f k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [f, Nat.cast_add, Nat.cast_one, sub_add_eq_add_sub] using step_cost ((k : ℝ) - v)
  rw [Finset.sum_range_sub f] at h
  have ht : f M - f 0 ≤ 1 - (-1) :=
    sub_le_sub (step_bounds _).2 (step_bounds _).1
  exact h.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 11)).trans
    (by norm_num))

private theorem window_decay (n : ℕ) (d : ℝ) :
    0 ≤ window n d ∧ window n d * (4 + (n : ℝ) * d ^ 2) ≤ 4 := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    have hw := width_bounds (n + 1)
    have hp : 0 < width (n + 1) := by linarith
    have hq : width (n + 1) ^ 2 ≤ 4 := by nlinarith [hw.2]
    have hk : kernel (width (n + 1)) d * (4 + ((n : ℝ) + 1) * d ^ 2) ≤
        4 + (n : ℝ) * d ^ 2 := by
      rw [kernel, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg d),
        mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (d ^ 2))]
    rw [window, Nat.cast_add, Nat.cast_one, mul_assoc]
    exact ⟨mul_nonneg ih.1 (kernel_nonneg _ _),
      (mul_le_mul_of_nonneg_left hk ih.1).trans ih.2⟩

private theorem node_decay {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℝ) :
    window n (node n k - x) ≤ 8 / (8 + ((k : ℝ) - scale n * x) ^ 2) := by
  have hs := scale_pos n
  have he : (k : ℝ) - scale n * x = scale n * (node n k - x) := by
    rw [node, mul_sub, mul_div_cancel₀ _ hs.ne']
  rw [he, mul_pow, scale_sq, le_div_iff₀ (by positivity)]
  have hw := window_decay n (node n k - x)
  have hc : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hw.2, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (sq_nonneg (node n k - x))) hw.1]

private theorem translate_bound {y A : ℝ} (ha : 1 ≤ A) (hy : 0 ≤ y) (hu : y ≤ A) (x : ℝ) :
    kernel 1 (y - x) ≤ 3 * kernel A (0 - x) := by
  have hp : 0 < A := by linarith
  have h₁ : x ^ 2 ≤ 2 * (y - x) ^ 2 + 2 * A ^ 2 := by
    nlinarith [sq_nonneg (x - 2 * y), pow_le_pow_left₀ hy hu 2]
  have h₂ := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ A ^ 2 by nlinarith) (sq_nonneg (y - x))
  rw [kernel, kernel, zero_sub, neg_sq, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁, h₂, sq_nonneg (y - x)]

private theorem single_sum {H : ℝ} (hh : 0 ≤ H) {n : ℕ} (hn : 1 ≤ n)
    (ρ : NontrivialZero) :
    ∑ k ∈ nodes n H, term n 1 (node n k) ρ ≤
      66 * ((zeroMult ρ.val : ℝ) * kernel (H + 1) (0 - ρ.val.im)) := by
  let c := (zeroMult ρ.val : ℝ) * (3 * kernel (H + 1) (0 - ρ.val.im))
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (kernel_nonneg _ _))
  calc
    _ ≤ ∑ k ∈ nodes n H, c * (8 / (8 + ((k : ℝ) - scale n * ρ.val.im) ^ 2)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hy := node_bounds hh hk
      rw [term, mul_right_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (translate_bound (by linarith : 1 ≤ H + 1) hy.1 hy.2 ρ.val.im)
        (Nat.cast_nonneg _)) (node_decay hn k ρ.val.im) (window_decay _ _).1 hc
    _ ≤ c * 22 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (step_sum _ _) hc
    _ = _ := by unfold c; ring

theorem grid_mass (rh : RiemannHypothesis) {H : ℝ} (hh : 0 ≤ H) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ nodes n H, row n 1 (node n k) ≤ 66 * prime (H + 1) 0 := by
  have ht (k : ℕ) := row_sum rh n (by norm_num : (1 : ℝ) / 2 < 1) (width_bounds n).1 (node n k)
  have hs : HasSum (fun ρ : NontrivialZero => ∑ k ∈ nodes n H, term n 1 (node n k) ρ)
      (∑ k ∈ nodes n H, row n 1 (node n k)) := by
    exact hasSum_sum fun k _ => ht k
  have hu := (prime_sum rh (by linarith : 1 / 2 < H + 1) 0).mul_left 66
  rw [← hs.tsum_eq, ← hu.tsum_eq]
  exact hs.summable.tsum_le_tsum (single_sum hh hn) hu.summable

theorem row_nonneg (rh : RiemannHypothesis) (n : ℕ) (y : ℝ) : 0 ≤ row n 1 y := by
  rw [← (row_sum rh n (by norm_num) (width_bounds n).1 y).tsum_eq]
  exact tsum_nonneg (term_nonneg _ _ _)

def exceptions (G : ℕ → ℝ → ℝ) (n : ℕ) (H : ℝ) : Finset ℕ :=
  (nodes n H).filter fun k => 3 / 2 ≤ G n (node n k)

def GridError (G : ℕ → ℝ → ℝ) (n : ℕ) (H δ : ℝ) : Prop :=
  ∀ k ∈ nodes n H, |G n (node n k) - row n 1 (node n k)| ≤ δ

theorem exceptions_bound (rh : RiemannHypothesis) {G : ℕ → ℝ → ℝ} {H δ : ℝ}
    (hh : 0 ≤ H) {n : ℕ} (hn : 1 ≤ n) (he : GridError G n H δ) :
    (exceptions G n H).card * (3 / 2 - δ) ≤ 66 * prime (H + 1) 0 := by
  calc
    _ = ∑ _k ∈ exceptions G n H, (3 / 2 - δ) := by simp [mul_sub]
    _ ≤ ∑ k ∈ exceptions G n H, row n 1 (node n k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hk
      linarith [(abs_le.mp (he k hm)).2]
    _ ≤ ∑ k ∈ nodes n H, row n 1 (node n k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ => row_nonneg rh n _)
    _ ≤ _ := grid_mass rh hh hn

theorem row_exceptions_bound (rh : RiemannHypothesis) {H : ℝ} (hh : 0 ≤ H)
    {n : ℕ} (hn : 1 ≤ n) :
    ((exceptions (fun i => row i 1) n H).card : ℝ) ≤ 44 * prime (H + 1) 0 := by
  have he : GridError (fun i => row i 1) n H 0 := by intro k _; simp
  linarith [exceptions_bound rh hh hn he]

private theorem kernel_exp {a : ℝ} (ha : 1 ≤ a) (d : ℝ) :
    Real.exp (-(d ^ 2)) ≤ kernel a d := by
  have hp : 0 < a := by linarith
  rw [Real.exp_neg, ← one_div, kernel, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 1 ≤ a ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d ^ 2)) (sq_nonneg a),
    mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

private theorem window_exp (n : ℕ) (d : ℝ) : Real.exp (-(d ^ 2)) ^ n ≤ window n d := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [pow_succ, window]
    exact mul_le_mul ih (kernel_exp (width_bounds _).1.le d) (Real.exp_pos _).le
      (window_decay _ _).1

theorem mesh_floor (rh : RiemannHypothesis) (n : ℕ) (y : ℝ) (ρ : NontrivialZero)
    (hd : ((n : ℝ) + 1) * (y - ρ.val.im) ^ 2 ≤ 1 / 4)
    (hm : 2 ≤ zeroMult ρ.val) : 49 / 32 ≤ row n 1 y := by
  let d := y - ρ.val.im
  have hw : 49 / 64 ≤ window n d * kernel 1 d := by
    refine le_trans ?_ (mul_le_mul (window_exp n d) (kernel_exp le_rfl d)
      (Real.exp_pos _).le (window_decay n d).1)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hl : (7 : ℝ) / 8 ≤ Real.exp (-(1 / 8)) := by linarith [Real.add_one_le_exp (-(1 / 8))]
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (show -(1 / 8) + -(1 / 8) ≤ (n : ℝ) * -(d ^ 2) + -(d ^ 2) by dsimp [d]; linarith))
    rw [Real.exp_add]
    nlinarith
  have hs := row_sum rh n (by norm_num : (1 : ℝ) / 2 < 1) (width_bounds n).1 y
  rw [← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.le_tsum ρ (fun σ _ => term_nonneg _ _ _ _))
  rw [term, mul_assoc]
  have hm' : (2 : ℝ) ≤ zeroMult ρ.val := by exact_mod_cast hm
  exact le_trans (by norm_num : (49 : ℝ) / 32 ≤ 2 * (49 / 64))
    (mul_le_mul hm' hw (by norm_num) (Nat.cast_nonneg _))

/-- Even a non-strict cap at 3/2 suffices, with room for error on the whole mesh. -/
theorem repeated_hit (rh : RiemannHypothesis) {G : ℕ → ℝ → ℝ} {n : ℕ} {H : ℝ}
    (he : GridError G n H (1 / 64)) (ρ : NontrivialZero)
    (hp : 0 ≤ ρ.val.im) (hh : ρ.val.im ≤ H) (hm : 2 ≤ zeroMult ρ.val) :
    ∃ k ∈ nodes n H, 97 / 64 ≤ G n (node n k) := by
  obtain ⟨k, hk, hd⟩ := mesh_cover n hp hh
  exact ⟨k, hk, by linarith [mesh_floor rh n (node n k) ρ hd hm, (abs_le.mp (he k hk)).1]⟩

end RiemannResearch.Analysis.PrimeMultiplicity
