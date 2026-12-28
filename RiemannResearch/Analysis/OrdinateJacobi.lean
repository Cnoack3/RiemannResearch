import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Finite occurrence measures and their tridiagonal recurrences

Source: user's question on tridiagonal zeta zeros and consecutive primes.
Use the monic three-term recurrence with counting measure on copies.
The zero convention for division permits exact breakdown. There is no
assumption that distinct copies of an ordinate have distinct values.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.OrdinateJacobi

variable {ι : Type} [Fintype ι]

def dot (u v : ι → ℝ) : ℝ := ∑ i, u i * v i

theorem dot_comm (u v : ι → ℝ) : dot u v = dot v u := by
  unfold dot
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_zero {u : ι → ℝ} (h : dot u u = 0) (i : ι) : u i = 0 := by
  have he := (sum_eq_zero_iff_of_nonneg (s := (univ : Finset ι))
    (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)).mp h i (mem_univ i)
  exact mul_self_eq_zero.mp he

variable (x : ι → ℝ)

def mixed (u v : ι → ℝ) := ∑ i, x i * u i * v i
def diagonal (v : ι → ℝ) := mixed x v v / dot v v
def below (u v : ι → ℝ) := dot v v / dot u u

def step (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (p.2, fun i => (x i - diagonal x p.2) * p.2 i - below p.1 p.2 * p.1 i)

def state : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => ((fun _ => 0), (fun _ => 1))
  | j+1 => step x (state j)

def v (j : ℕ) := (state x j).2
def d (j : ℕ) := dot (v x j) (v x j)

structure Data where
  a : ℕ → ℝ
  b : ℕ → ℝ

/-- Row j has subdiagonal b j, diagonal a j and superdiagonal one. -/
def jacobi : Data where
  a j := diagonal x (v x j)
  b j := if j = 0 then 0 else d x j / d x (j-1)

theorem row (j : ℕ) (i : ι) :
    v x (j+1) i = (x i - (jacobi x).a j) * v x j i -
      (jacobi x).b j * v x (j-1) i := by
  cases j with
  | zero => simp [v,state,step,jacobi,below,d,dot]
  | succ j =>
    simp only [jacobi, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, d]
    rfl

theorem d_nonneg (j : ℕ) : 0 ≤ d x j := sum_nonneg fun _ _ => mul_self_nonneg _

theorem b_nonneg (j : ℕ) : 0 ≤ (jacobi x).b j := by
  simp only [jacobi]
  split
  · exact le_rfl
  · exact div_nonneg (d_nonneg x _) (d_nonneg x _)

theorem breakdown {j : ℕ} (h : d x j = 0) : d x (j+1) = 0 := by
  have hb : (jacobi x).b j = 0 := by simp [jacobi,h]
  have hv : ∀ i, v x (j+1) i = 0 := fun i => by
    rw [row,hb,dot_zero (u := v x j) h]
    ring
  simp [d,dot,hv]

theorem b_balance (j : ℕ) : (jacobi x).b (j+1) * d x j = d x (j+1) := by
  by_cases h : d x j = 0
  · rw [h,mul_zero,breakdown x h]
  · simp [jacobi,div_mul_cancel₀ _ h]

theorem a_balance (j : ℕ) :
    (jacobi x).a j * d x j = mixed x (v x j) (v x j) := by
  by_cases h : d x j = 0
  · have hv := dot_zero (u := v x j) h
    simp [h,mixed,hv]
  · exact div_mul_cancel₀ _ h

theorem dot_row (j : ℕ) (w : ι → ℝ) :
    dot (v x (j+1)) w = mixed x (v x j) w -
      (jacobi x).a j * dot (v x j) w - (jacobi x).b j * dot (v x (j-1)) w := by
  unfold mixed dot
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [row]
  ring

theorem mixed_comm (u w : ι → ℝ) : mixed x u w = mixed x w u := by
  exact sum_congr rfl fun i _ => mul_right_comm (x i) (u i) (w i)

theorem orthogonal (j : ℕ) : ∀ i < j, dot (v x j) (v x i) = 0 := by
  induction j using Nat.strong_induction_on with
  | h n prev =>
    cases n with
    | zero => exact fun _ h => by omega
    | succ j =>
      have ih := prev j (Nat.lt_succ_self j)
      intro i hi
      rw [dot_row]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq|hlt
      · subst j
        have he : (jacobi x).b i * dot (v x (i-1)) (v x i) = 0 := by
          by_cases h : i = 0
          · simp [jacobi,h]
          · rw [dot_comm,ih _ (by omega),mul_zero]
        rw [he,← a_balance]
        change (jacobi x).a i * d x i - (jacobi x).a i * d x i - 0 = 0
        ring
      · have ht := dot_row x i (v x j)
        rw [dot_comm _ (v x j), dot_comm (v x i) (v x j),
          dot_comm (v x (i-1)) (v x j), ih i hlt, ih (i-1) (by omega)] at ht
        rw [mixed_comm,ih i hlt]
        by_cases h : j = i+1
        · subst j
          rw [Nat.add_sub_cancel,show dot (v x i) (v x i) = d x i from rfl,b_balance]
          change d x (i+1) = _ at ht
          linarith only [ht]
        · rw [ih (i+1) (by omega)] at ht
          have hh : dot (v x (j-1)) (v x i) = 0 := by
            exact prev (j-1) (by omega) i (by omega)
          rw [hh]
          linarith only [ht]

/-- Recurrence for the zeroth column of the kth power of a tridiagonal.
Each evaluation has finite depth and accesses only the indicated rows. -/
def walk (J : Data) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then N else 0
  | k+1, j => walk J N k (j+1) + J.a j * walk J N k j + J.b j * walk J N k (j-1)

theorem walk_moment (k : ℕ) (j : ℕ) :
    walk (jacobi x) (Fintype.card ι) k j = ∑ i, x i ^ k * v x j i := by
  induction k generalizing j with
  | zero =>
    by_cases h : j = 0
    · simp [walk,h,v,state]
    have hh := orthogonal x j 0 (Nat.pos_of_ne_zero h)
    have e (i : ι) : v x 0 i = 1 := rfl
    simpa only [walk,if_neg h,pow_zero,one_mul,dot,e,mul_one] using hh.symm
  | succ k ih =>
    rw [walk,ih,ih,ih,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [row,pow_succ]
    ring

theorem moments (k : ℕ) :
    walk (jacobi x) (Fintype.card ι) k 0 = ∑ i, x i ^ k := by
  have e (i : ι) : v x 0 i = 1 := rfl
  simp only [walk_moment,e,mul_one]

theorem outside (J : Data) (N k j : ℕ) (h : k < j) : walk J N k j = 0 := by
  induction k generalizing j with
  | zero => simp [walk,show j ≠ 0 by omega]
  | succ k ih =>
    rw [walk,ih (j+1) (by omega),ih j (by omega),ih (j-1) (by omega)]
    ring

/-- Every return to the root in fewer than 2m steps stays in m rows. -/
theorem walk_eq {J K : Data} {m : ℕ} (h : ∀ j < m, J.a j = K.a j ∧ J.b j = K.b j)
    (N k j : ℕ) (hk : j + k < 2 * m) : walk J N k j = walk K N k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    by_cases he : k+1 < j
    · rw [outside _ _ _ _ he, outside _ _ _ _ he]
    rw [walk,walk, (h j (by omega)).1, (h j (by omega)).2,
      ih (j+1) (by omega), ih j (by omega), ih (j-1) (by omega)]

/-- The edge j−1 to j has weight sqrt(b j) in both directions. -/
def symmetricWalk (J : Data) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then N else 0
  | k+1, j => Real.sqrt (J.b (j+1)) * symmetricWalk J N k (j+1) +
      J.a j * symmetricWalk J N k j + Real.sqrt (J.b j) * symmetricWalk J N k (j-1)

def scale (J : Data) : ℕ → ℝ
  | 0 => 1
  | j+1 => scale J j * Real.sqrt (J.b (j+1))

/-- Symmetrization at the root remains valid at breakdown.
There is no division by a vanishing off-diagonal. -/
theorem symmetric_root (J : Data) (h0 : J.b 0 = 0) (hb : ∀ j, 0 ≤ J.b j) (N k : ℕ) :
    symmetricWalk J N k 0 = walk J N k 0 := by
  have h (j : ℕ) : J.b j * scale J (j-1) = scale J j * Real.sqrt (J.b j) := by
    cases j with
    | zero => simp [h0]
    | succ j =>
      rw [Nat.add_sub_cancel,scale, mul_assoc,Real.mul_self_sqrt (hb _),mul_comm]
  have he : ∀ m j, walk J N m j = scale J j * symmetricWalk J N m j := by
    intro m
    induction m with
    | zero =>
      intro j
      by_cases hj : j = 0 <;> simp [walk,symmetricWalk,hj,scale]
    | succ m ih =>
      intro j
      rw [walk,symmetricWalk,ih (j+1),ih j,ih (j-1),scale,
        ← mul_assoc (J.b j),h j]
      ring
  simpa only [scale,one_mul] using (he k 0).symm

/-- Finite moment matching preserves sums of arbitrary functions, including
discontinuous tests. The two sums retain the multiplicities of the inputs. -/
theorem sum_of_moments {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ)
    (h : ∀ k : ℕ, k < Fintype.card ι + Fintype.card κ →
      (∑ i, x i ^ k) = ∑ j, y j ^ k)
    (f : ℝ → ℝ) : (∑ i, f (x i)) = ∑ j, f (y j) := by
  classical
  let N := Fintype.card ι + Fintype.card κ
  have hp : ∀ s : Finset ℝ, ∀ k : ℕ, k + s.card < N →
      (∑ i, x i ^ k * ∏ a ∈ s, (x i - a)) =
        ∑ j, y j ^ k * ∏ a ∈ s, (y j - a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k hk
      simpa using h k (by simpa [N] using hk)
    | @insert a s ha ih =>
      intro k hk
      rw [card_insert_of_notMem ha] at hk
      have step (z : ℝ) :
          z ^ k * (∏ b ∈ insert a s, (z - b)) =
            z ^ (k + 1) * (∏ b ∈ s, (z - b)) -
              (z ^ k * (∏ b ∈ s, (z - b))) * a := by
        rw [prod_insert ha, pow_succ]
        ring
      simp only [step, sum_sub_distrib, ← sum_mul]
      rw [ih (k + 1) (by omega), ih k (by omega)]
  let U := univ.image x ∪ univ.image y
  have hu : U.card ≤ N := by
    unfold U N
    refine (card_union_le _ _).trans ?_
    simp only [Fintype.card]
    exact Nat.add_le_add card_image_le card_image_le
  let w (t z : ℝ) := ∏ a ∈ U.erase t, (z - a)
  have hw (t : ℝ) (ht : t ∈ U) :
      (∑ i, w t (x i)) = ∑ j, w t (y j) := by
    have hd : 0 + (U.erase t).card < N := by
      rw [Nat.zero_add]
      exact (card_erase_lt_of_mem ht).trans_le hu
    simpa only [pow_zero, one_mul, w] using hp (U.erase t) 0 hd
  let c (t : ℝ) := f t / w t t
  have interpolate (z : ℝ) (hz : z ∈ U) :
      f z = ∑ t ∈ U, c t * w t z := by
    rw [sum_eq_single_of_mem z hz]
    · have hn : w z z ≠ 0 := by
        unfold w
        exact prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (mem_erase.mp ha).1.symm
      exact (div_mul_cancel₀ (f z) hn).symm
    · intro t _ ht
      have he : w t z = 0 := by
        unfold w
        apply prod_eq_zero (show z ∈ U.erase t from mem_erase.mpr ⟨ht.symm, hz⟩)
        exact sub_self z
      rw [he, mul_zero]
  calc
    _ = ∑ i, ∑ t ∈ U, c t * w t (x i) := by
      refine sum_congr rfl fun i _ => interpolate _ ?_
      exact mem_union.mpr (Or.inl (mem_image_of_mem x (mem_univ i)))
    _ = ∑ t ∈ U, ∑ i, c t * w t (x i) := by rw [sum_comm]
    _ = ∑ t ∈ U, ∑ j, c t * w t (y j) := by
      refine sum_congr rfl fun t ht => ?_
      rw [← mul_sum, ← mul_sum, hw t ht]
    _ = ∑ j, ∑ t ∈ U, c t * w t (y j) := by rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun j _ => (interpolate _ ?_).symm
      exact mem_union.mpr (Or.inr (mem_image_of_mem y (mem_univ j)))

/-- The two finite samples need not be ordered, and may have repetitions. -/
theorem same_rows {κ : Type} [Fintype κ] (y : κ → ℝ) (hc : Fintype.card ι = Fintype.card κ)
    (h : ∀ j < Fintype.card ι,
      (jacobi x).a j = (jacobi y).a j ∧ (jacobi x).b j = (jacobi y).b j)
    (f : ℝ → ℝ) : (∑ i, f (x i)) = ∑ j, f (y j) := by
  apply sum_of_moments x y _ f
  intro k hk
  rw [← moments,← moments,walk_eq h _ _ _ (by omega),hc]

run_cmd do
  for decl in [``b_nonneg,
      ``breakdown,
      ``b_balance,
      ``a_balance,
      ``orthogonal,
      ``walk_moment,
      ``moments,
      ``outside, ``walk_eq, ``symmetric_root,
      ``sum_of_moments,
      ``same_rows] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end
