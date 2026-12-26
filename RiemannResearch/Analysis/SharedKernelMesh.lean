import RiemannResearch.Analysis.SharedKernelSamples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded variation and signed CY scores on an arbitrary finite mesh

Source: user-provided cell decomposition and ZS-02 papers 213, 1114, 1209
and 2006 (finite algebra). No simplicity, spacing or zeta assumption is used.
All terminal samples refer to the last finite node, before the infinite tail.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.SharedKernelSamples

/-- The two smallest endpoint factors give the two signed contributions. -/
theorem product_difference_inner (a b c d : ℝ) :
    b * d - a * c = b * (d - c) - c * (a - b) := by ring

theorem product_variation_inner (a b c d : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (hcd : c ≤ d) :
    |b * d - a * c| ≤ b * (d - c) + c * (a - b) := by
  rw [product_difference_inner, abs_le]
  have hp := mul_nonneg hb (sub_nonneg.mpr hcd)
  have hm := mul_nonneg hc (sub_nonneg.mpr hba)
  constructor <;> linarith only [hp, hm]

theorem product_saving (a b c d : ℝ) :
    (a - b) * d + a * (d - c) - (b * (d - c) + c * (a - b)) =
      2 * (a - b) * (d - c) := by ring

theorem product_drop (a b c d : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (hcd : c ≤ d) :
    max (a * c - b * d) 0 ≤ (a - b) * c := by
  refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hba) hc)
  linarith only [product_difference_inner a b c d, mul_nonneg hb (sub_nonneg.mpr hcd)]

/-- Total variation from node zero through node n. -/
def variation (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, |w (i + 1) - w i|

/-- The left sum against the decreases of a. -/
def dropCost (n : ℕ) (a c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, c i * (a i - a (i + 1))

/-- Only the first n cells are constrained. No extension past n is needed. -/
structure Opposed (n : ℕ) (a c : ℕ → ℝ) : Prop where
  down : ∀ i < n, a (i + 1) ≤ a i
  up : ∀ i < n, c i ≤ c (i + 1)
  left : ∀ i < n, 0 ≤ c i
  right : ∀ i < n, 0 ≤ a (i + 1)

/-- The inner estimate telescopes with its signed increment intact. -/
theorem product_bv_inner (n : ℕ) (a c : ℕ → ℝ) (h : Opposed n a c) :
    variation n (fun i => a i * c i) ≤
      a n * c n - a 0 * c 0 + 2 * dropCost n a c := by
  unfold variation dropCost
  have he := sum_range_sub (fun i => a i * c i) n
  rw [← he, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hj := mem_range.mp hi
  have hp := product_variation_inner _ _ _ _ (h.right i hj) (h.down i hj)
    (h.left i hj) (h.up i hj)
  linarith only [hp]

/-- Exact gain over the coarse endpoint certificate, including changes in
later cells. Only the bound on the variation itself can lose cancellation. -/
theorem product_bv_balance (n : ℕ) (a c : ℕ → ℝ) :
    c n * (a 0 - a n) + a 0 * (c n - c 0) -
      (a n * c n - a 0 * c 0 + 2 * dropCost n a c) =
    2 * (∑ i ∈ range n, (c n - c i) * (a i - a (i + 1))) := by
  induction n with
  | zero => simp [dropCost]
  | succ n ih =>
    have he : (∑ i ∈ range n, (c (n + 1) - c i) * (a i - a (i + 1))) =
        (∑ i ∈ range n, (c n - c i) * (a i - a (i + 1))) -
          (c (n + 1) - c n) * (a n - a 0) := by
      rw [← sum_range_sub a n, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    unfold dropCost at ih ⊢
    rw [sum_range_succ, sum_range_succ, he]
    linear_combination ih

theorem product_bv (n : ℕ) (a c : ℕ → ℝ) (h : Opposed n a c) :
    variation n (fun i => a i * c i) ≤
      c n * (a 0 - a n) + a 0 * (c n - c 0) := by
  have hm : ∀ j ≤ n, ∀ i ≤ j, c i ≤ c j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      rw [Nat.eq_zero_of_le_zero hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · exact le_rfl
      · exact (ih (Nat.le_of_succ_le hj) i (Nat.le_of_lt_succ hi')).trans (h.up j hj)
  apply (product_bv_inner n a c h).trans
  rw [← sub_nonneg, product_bv_balance]
  refine mul_nonneg zero_le_two (sum_nonneg fun i hi => ?_)
  have hj := mem_range.mp hi
  exact mul_nonneg (sub_nonneg.mpr (hm n le_rfl i hj.le)) (sub_nonneg.mpr (h.down i hj))

/-- Subtract the increasing magnitude of the negative part, for instance
(bᵢ − 1/2)₊ / Cᵢ. The split need not introduce a new cell at a zero. -/
theorem signed_product_bv (n : ℕ) (a c v : ℕ → ℝ) (h : Opposed n a c)
    (hv : ∀ i < n, v i ≤ v (i + 1)) :
    variation n (fun i => a i * c i - v i) ≤
      a n * c n - a 0 * c 0 + 2 * dropCost n a c + (v n - v 0) := by
  refine le_trans ?_ (add_le_add (product_bv_inner n a c h) (le_refl (v n - v 0)))
  unfold variation
  rw [← sum_range_sub v n, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hd := hv i (mem_range.mp hi)
  have ha := abs_le.mp (le_refl |a (i + 1) * c (i + 1) - a i * c i|)
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hd]

/-- Include the entire final ray at the last sampled coefficient. -/
def signedScore (n : ℕ) (w D : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, w i * (D i - D (i + 1))) + w n * D n

/-- Abel form of the signed score. The last jump includes the tail weight. -/
theorem signedScore_eq (n : ℕ) (w D : ℕ → ℝ) :
    signedScore n w D = w 0 * D 0 + ∑ i ∈ range n, (w (i + 1) - w i) * D (i + 1) := by
  cases n with
  | zero => simp [signedScore]
  | succ n =>
    have h := signed_endpoint_tail n w D (-(w (n + 1)))
    have hn : (∑ i ∈ range n, (w i - w (i + 1)) * D (i + 1)) =
        -(∑ i ∈ range n, (w (i + 1) - w i) * D (i + 1)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hn] at h
    unfold signedScore
    conv_rhs => rw [sum_range_succ]
    linear_combination -h

/-- Nonuniform observation errors. No independent errors are charged to the
two appearances of a shared node. -/
theorem signedScore_error (n : ℕ) (w D F δ : ℕ → ℝ)
    (he : ∀ i ≤ n, |F i - D i| ≤ δ i) :
    |signedScore n w F - signedScore n w D| ≤
      |w 0| * δ 0 + ∑ i ∈ range n, |w (i + 1) - w i| * δ (i + 1) := by
  rw [signedScore_eq, signedScore_eq, add_sub_add_comm, ← mul_sub, ← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he 0 (Nat.zero_le _)) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he (i + 1) (mem_range.mp hi)) (abs_nonneg _)

/-- On the CY grid a=(1/2-b)₊, c is the shifted reciprocal kernel and
v=(b-1/2)₊/C. The uniform surcharge retains the left sum, even at B=1/2. -/
theorem signedScore_budget (n : ℕ) (a c v D F : ℕ → ℝ) (δ : ℝ)
    (h : Opposed n a c) (hv : ∀ i < n, v i ≤ v (i + 1))
    (ha : a n = 0) (hv0 : v 0 = 0) (h0 : 0 ≤ a 0 * c 0)
    (he : ∀ i ≤ n, |F i - D i| ≤ δ) :
    |signedScore n (fun i => a i * c i - v i) F -
      signedScore n (fun i => a i * c i - v i) D| ≤
      (2 * dropCost n a c + v n) * δ := by
  apply (signedScore_error n _ D F (fun _ => δ) he).trans
  rw [← sum_mul, ← add_mul]
  have hd := (abs_nonneg _).trans (he 0 (Nat.zero_le n))
  apply mul_le_mul_of_nonneg_right _ hd
  have ht := signed_product_bv n a c v h hv
  unfold variation at ht
  rw [ha, hv0] at ht
  rw [hv0, sub_zero, abs_of_nonneg h0]
  linarith only [ht]

/-- Error weight for downward steps. It can be bounded using the *unweighted*
tail integrals in CY, even when C is very small. -/
def downMass (n : ℕ) (a c v D : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (c i * (a i - a (i + 1)) + (v (i + 1) - v i)) * D (i + 1)

theorem signedScore_relative (n : ℕ) (a c v D F : ℕ → ℝ) (ε : ℝ)
    (h : Opposed n a c) (hv : ∀ i < n, v i ≤ v (i + 1))
    (h0 : 0 ≤ a 0 * c 0 - v 0) (hd : ∀ i ≤ n, 0 ≤ D i) (hε : 0 ≤ ε)
    (he : ∀ i ≤ n, |F i - D i| ≤ ε * D i) :
    let w := fun i => a i * c i - v i
    |signedScore n w F - signedScore n w D| ≤
      ε * (signedScore n w D + 2 * downMass n a c v D) := by
  intro w
  refine (signedScore_error n w D F (fun i => ε * D i) he).trans ?_
  have hw : 0 ≤ w 0 := h0
  rw [signedScore_eq, abs_of_nonneg hw]
  unfold downMass
  rw [mul_sum, add_assoc, ← sum_add_distrib, mul_add, mul_sum]
  refine add_le_add (le_of_eq (by ring)) (sum_le_sum fun i hi => ?_)
  have hj := mem_range.mp hi
  have hi' : |w (i + 1) - w i| ≤
      w (i + 1) - w i + 2 * (c i * (a i - a (i + 1)) + (v (i + 1) - v i)) := by
    rw [abs_le]
    have hp := product_drop _ _ _ _ (h.right i hj) (h.down i hj) (h.left i hj) (h.up i hj)
    have hx := (le_max_left _ _).trans hp
    have hy := (le_max_right _ _).trans hp
    dsimp [w]
    constructor <;> linarith only [hx, hy, hv i hj]
  refine (mul_le_mul_of_nonneg_right hi' (mul_nonneg hε (hd (i + 1) hj))).trans ?_
  exact le_of_eq (by ring)

/-- Finite quadrature of the moment, with the tail moment in the last
entry. m stores the cell masses, q their first moments, and D the weighted
tails (before differencing). -/
def slab (n : ℕ) (D : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = n then D n else D i - D (i + 1)

theorem signedScore_slabs (n : ℕ) (w D : ℕ → ℝ) :
    signedScore n w D = ∑ i ∈ range (n + 1), w i * slab n D i := by
  rw [sum_range_succ]
  unfold signedScore
  simp only [slab, if_true]
  congr 1
  exact sum_congr rfl fun i hi => by rw [if_neg (mem_range.mp hi).ne]

/-- Exact horizontal and kernel errors, including the last slab. -/
theorem signedScore_gap (n : ℕ) (w b m q D : ℕ → ℝ) (L R : ℝ)
    (hm : ∑ i ∈ range (n + 1), m i = 2 * L)
    (hq : ∑ i ∈ range (n + 1), q i = R) :
    signedScore n w D - (L - R) =
      ∑ i ∈ range (n + 1), (q i - b i * m i +
        (w i * slab n D i - (1 / 2 - b i) * m i)) := by
  rw [signedScore_slabs, show L = (1 / 2) * ∑ i ∈ range (n + 1), m i by rw [hm]; ring,
    ← hq, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem signedScore_strict (n : ℕ) (w b m q D : ℕ → ℝ) (L R : ℝ)
    (hm : ∑ i ∈ range (n + 1), m i = 2 * L)
    (hq : ∑ i ∈ range (n + 1), q i = R)
    (hy : ∀ i ≤ n, b i * m i ≤ q i) (ht : b n * m n < q n)
    (hw : ∀ i ≤ n, (1 / 2 - b i) * m i ≤ w i * slab n D i) :
    L - R < signedScore n w D := by
  rw [← sub_pos, signedScore_gap n w b m q D L R hm hq]
  refine sum_pos' (fun i hi => ?_) ⟨n, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  · have hj := Nat.le_of_lt_succ (mem_range.mp hi)
    exact add_nonneg (sub_nonneg.mpr (hy i hj)) (sub_nonneg.mpr (hw i hj))
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (sub_nonneg.mpr (hw n le_rfl))

/-- Take Pᵢ = bᵢ/Cᵢ. Its increments dominate the one-sided cost and its
weighted cell masses are at most the corresponding first moments. -/
theorem downMass_le (n : ℕ) (a c v D P q : ℕ → ℝ) (R : ℝ)
    (hd : ∀ i ≤ n, 0 ≤ D i) (hp : P 0 = 0)
    (hstep : ∀ i < n, c i * (a i - a (i + 1)) + (v (i + 1) - v i) ≤ P (i + 1) - P i)
    (hcell : ∀ i ≤ n, P i * slab n D i ≤ q i)
    (hq : ∑ i ∈ range (n + 1), q i = R) :
    downMass n a c v D ≤ R := by
  apply le_trans (b := signedScore n P D)
  · rw [signedScore_eq, hp, zero_mul, zero_add]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hstep i (mem_range.mp hi)) (hd (i + 1) (mem_range.mp hi))
  · rw [signedScore_slabs, ← hq]
    exact sum_le_sum fun i hi => hcell i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- Relative observation errors for exact kernel samples. The scale 2εL
does not involve the endpoint, the minimum kernel or the number of cells. -/
theorem relative_deficit (n : ℕ) (a c v D F : ℕ → ℝ) (ε L R : ℝ)
    (h : Opposed n a c) (hv : ∀ i < n, v i ≤ v (i + 1))
    (h0 : 0 ≤ a 0 * c 0 - v 0) (hd : ∀ i ≤ n, 0 ≤ D i)
    (hε : 0 ≤ ε) (hsmall : ε < 1) (he : ∀ i ≤ n, |F i - D i| ≤ ε * D i)
    (hm : downMass n a c v D ≤ R)
    (hg : L - R < signedScore n (fun i => a i * c i - v i) D) :
    (1 + ε) * (L - R) < signedScore n (fun i => a i * c i - v i) F + 2 * ε * L := by
  have herr := (abs_le.mp (signedScore_relative n a c v D F ε h hv h0 hd hε he)).1
  linarith only [herr, mul_le_mul_of_nonneg_left hm hε,
    mul_lt_mul_of_pos_left hg (sub_pos.mpr hsmall)]

/-- Local mesh and kernel bounds on the compact cells only. The remaining
signed expression is exact on the unbounded final slab. -/
theorem signedScore_truncation (n : ℕ) (w b m q D η : ℕ → ℝ) (L R : ℝ)
    (hm : ∑ i ∈ range (n + 1), m i = 2 * L)
    (hq : ∑ i ∈ range (n + 1), q i = R)
    (hy : ∀ i < n, q i ≤ b (i + 1) * m i)
    (hw : ∀ i < n, w i * slab n D i - (1 / 2 - b i) * m i ≤ η i) :
    signedScore n w D - (L - R) ≤
      (∑ i ∈ range n, ((b (i + 1) - b i) * m i + η i)) +
        (q n - m n / 2 + w n * D n) := by
  rw [signedScore_gap n w b m q D L R hm hq, sum_range_succ]
  refine add_le_add (sum_le_sum fun i hi => ?_) ?_
  · have hj := mem_range.mp hi
    linarith only [hy i hj, hw i hj]
  · rw [show slab n D n = D n by simp [slab]]
    exact le_of_eq (by ring)

/-- CY lower trial with inverse increments h, shifted log increments J and
tail masses T. The final term is present even with a single cell. -/
def trial (n : ℕ) (h z J t T : ℕ → ℝ) (B : ℝ) : ℝ :=
  (∑ i ∈ range n, (2 * h i * z i - J i * z i ^ 2)) + B * T n -
    ∑ i ∈ range n, t i * (T i - T (i + 1))

/-- ξ is the common node displacement, r the extra change from using
different shifts at that node. F is the observed tail vector. -/
def boundary (n : ℕ) (z t T F ξ : ℕ → ℝ) (B : ℝ) : ℝ :=
  z 0 ^ 2 * ξ 0 - z n ^ 2 * ξ n - t 0 * (F 0 - T 0) +
    (t n + B) * (F n - T n)

theorem trial_change (n : ℕ) (h z J K t T F ξ r : ℕ → ℝ) (B : ℝ)
    (hk : ∀ i < n, K i - J i = ξ (i + 1) - ξ i + r i) :
    trial n h z K t F B - trial n h z J t T B - boundary n z t T F ξ B =
      ∑ i ∈ range n, ((z (i + 1) ^ 2 - z i ^ 2) * ξ (i + 1) -
        (t (i + 1) - t i) * (F (i + 1) - T (i + 1)) - z i ^ 2 * r i) := by
  induction n with
  | zero =>
    simp [trial, boundary]
    ring
  | succ n ih =>
    specialize ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    unfold trial boundary at ih ⊢
    simp only [sum_range_succ]
    linear_combination ih - z n ^ 2 * hk n (Nat.lt_succ_self n)

/-- Nonuniform node and tail radii. The correction for a moving shift is
charged separately and vanishes identically for a common shift. -/
theorem trial_box (n : ℕ) (h z J K t T F ξ r u δ σ : ℕ → ℝ) (B : ℝ)
    (hk : ∀ i < n, K i - J i = ξ (i + 1) - ξ i + r i)
    (hx : ∀ i < n, |ξ (i + 1)| ≤ u (i + 1))
    (hf : ∀ i < n, |F (i + 1) - T (i + 1)| ≤ δ (i + 1))
    (hr : ∀ i < n, |z i ^ 2 * r i| ≤ σ i) :
    |trial n h z K t F B - trial n h z J t T B - boundary n z t T F ξ B| ≤
      (∑ i ∈ range n, |z (i + 1) ^ 2 - z i ^ 2| * u (i + 1)) +
      ∑ i ∈ range n, (|t (i + 1) - t i| * δ (i + 1) + σ i) := by
  rw [trial_change n h z J K t T F ξ r B hk, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hj := mem_range.mp hi
  rw [← add_assoc]
  refine (abs_sub _ _).trans (add_le_add ?_ (hr i hj))
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i hj) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf i hj) (abs_nonneg _)

/-- The exact shared-width accounting, including both endpoints even for
inexact initial data or a nonzero final trial. -/
theorem trial_width (n : ℕ) (h z J K t T F ξ r u δ σ : ℕ → ℝ) (B ε : ℝ)
    (hk : ∀ i < n, K i - J i = ξ (i + 1) - ξ i + r i)
    (hx : ∀ i < n, |ξ (i + 1)| ≤ u (i + 1))
    (hf : ∀ i < n, |F (i + 1) - T (i + 1)| ≤ δ (i + 1))
    (hr : ∀ i < n, |z i ^ 2 * r i| ≤ σ i) :
    |trial n h z K t F B - trial n h z J t T B - boundary n z t T F ξ B| +
      (∑ i ∈ range n, ((ε * J i - u i - u (i + 1)) * z i ^ 2 +
        (z i ^ 2 + z (i + 1) ^ 2 - |z (i + 1) ^ 2 - z i ^ 2|) * u (i + 1))) ≤
      ε * (∑ i ∈ range n, J i * z i ^ 2) - u 0 * z 0 ^ 2 + u n * z n ^ 2 +
        ∑ i ∈ range n, (|t (i + 1) - t i| * δ (i + 1) + σ i) := by
  rw [← width_balance n ε u J z]
  linarith only [trial_box n h z J K t T F ξ r u δ σ B hk hx hf hr]

theorem trial_budget (n : ℕ) (h z J K t T F ξ r u : ℕ → ℝ) (B ε δ κ : ℝ)
    (hk : ∀ i < n, K i - J i = ξ (i + 1) - ξ i + r i)
    (hx : ∀ i < n, |ξ (i + 1)| ≤ u (i + 1))
    (hf : ∀ i < n, |F (i + 1) - T (i + 1)| ≤ δ)
    (hr : ∀ i < n, |z i ^ 2 * r i| ≤ |t (i + 1) - t i| * κ)
    (hu : u 0 = 0) (hz : z n = 0)
    (hb : ∀ i < n, u i + u (i + 1) ≤ ε * J i) :
    |trial n h z K t F B - trial n h z J t T B - boundary n z t T F ξ B| ≤
      ε * (∑ i ∈ range n, J i * z i ^ 2) + variation n t * (δ + κ) := by
  apply (trial_box n h z J K t T F ξ r u (fun _ => δ)
    (fun i => |t (i + 1) - t i| * κ) B hk hx hf hr).trans
  refine add_le_add (width_budget n ε u J z hu hz
    (fun i hi => (abs_nonneg _).trans (hx i hi)) hb) ?_
  unfold variation
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_add])

/-- The cell remainders are integrals of weighted squares in CY. -/
theorem trial_gap (n : ℕ) (h z J t T q : ℕ → ℝ) (B R : ℝ)
    (hq : ∑ i ∈ range (n + 1), q i = R) :
    R - trial n h z J t T B =
      (∑ i ∈ range n, (q i + t i * (T i - T (i + 1)) -
        (2 * h i * z i - J i * z i ^ 2))) + (q n - B * T n) := by
  unfold trial
  rw [← hq, sum_range_succ]
  conv_rhs => rw [sum_sub_distrib, sum_add_distrib]
  ring

end RiemannResearch.Analysis.SharedKernelSamples

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_variation_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_variation_inner

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_bv_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_bv_inner

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_bv_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_bv_balance

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_bv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_bv

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.signedScore_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.signedScore_budget

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.signedScore_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.signedScore_truncation

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.relative_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.relative_deficit

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.trial_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.trial_budget

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.trial_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.trial_width
