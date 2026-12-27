import RiemannResearch.Analysis.MellinWindowMajority
import RiemannResearch.Analysis.MellinInverseSquare
import RiemannResearch.Analysis.MellinWindowChebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Collected Fourier synthesis in a Mellin window

Source: user-provided derivative argument, Mixed paper-328 and
`MELLIN_WINDOW_MAJORITY.md`, sections 3–4. The errors below are absolute
errors on separate power integrals, before applying the signed weights.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

private theorem majority_one (x : ℝ) : majority 1 x = x := by
  norm_num [majority, Finset.sum_range_succ]

private theorem majority_zero (k : ℕ) : majority (2*k+1) 0 = 0 := by
  induction k with
  | zero => exact majority_one 0
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    have h := majority_two_trial_increment k 0
    simpa [ih] using h

private theorem central_succ (k : ℕ) :
    ((2*(k+1)).choose (k+1) : ℝ) = 2 * ((2*k+1).choose k : ℝ) := by
  have hc : (2*k+1).choose (k+1) = (2*k+1).choose k := by
    simpa [show 2*k+1-k=k+1 by omega] using
      (Nat.choose_symm (show k ≤ 2*k+1 by omega))
  rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ, hc, Nat.cast_add]
  ring

private theorem odd_center (k : ℕ) :
    ((k:ℝ)+1) * ((2*k+1).choose k : ℝ) =
      (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [central_succ, show 2*(k+1)+1 = 2*k+3 by omega]
    push_cast
    linarith only [odd_choose_step k]

private theorem odd_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (majority (2*k+1))
      (((k:ℝ)+1) * ((2*k+1).choose k : ℝ) * (x*(1-x))^k) x := by
  induction k with
  | zero =>
    simpa [show majority 1 = fun y => y from funext majority_one] using hasDerivAt_id' x
  | succ k ih =>
    have he : majority (2*(k+1)+1) = fun y => majority (2*k+1) y +
        ((2*k+1).choose k : ℝ) * (2*y-1) * (y*(1-y))^(k+1) := by
      funext y
      rw [show 2*(k+1)+1 = 2*k+3 by omega]
      linarith only [majority_two_trial_increment k y]
    have hi := hasDerivAt_id' x
    have ha := ((hi.const_mul 2).sub_const 1).const_mul ((2*k+1).choose k : ℝ)
    have hb := (hi.mul (hi.const_sub 1)).pow (k+1)
    rw [he, show 2*(k+1)+1 = 2*k+3 by omega]
    have h := ih.add (ha.mul hb)
    have eq : (((k+1 : ℕ) : ℝ)+1) * ((2*k+3).choose (k+1) : ℝ) * (x*(1-x))^(k+1) =
        ((k:ℝ)+1) * ((2*k+1).choose k : ℝ) * (x*(1-x))^k +
        ((((2*k+1).choose k : ℝ) * (2*1)) * (x*(1-x))^(k+1) +
        ((2*k+1).choose k : ℝ) * (2*x-1) *
          (((k+1 : ℕ) : ℝ) * (x*(1-x))^(k+1-1) * (1*(1-x)+x*(-1)))) := by
      rw [Nat.add_sub_cancel, pow_succ (x*(1-x)) k]
      push_cast
      linear_combination (x*(1-x))^k * (x*(1-x)) * odd_choose_step k
    rw [eq]
    exact h

theorem majority_derivative (k : ℕ) (x : ℝ) :
    HasDerivAt (majority (2*k+1))
      ((2*(k:ℝ)+1) * ((2*k).choose k : ℝ) * (x*(1-x))^k) x := by
  rw [← odd_center]
  exact odd_deriv k x

/-- Coefficient at exponent k+1+j for 0 ≤ j ≤ k. -/
def majorityCoeff (k j : ℕ) : ℝ :=
  (-1:ℝ)^j * (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) * (k.choose j : ℝ) /
    ((k:ℝ)+1+j)

def collectedLift (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), majorityCoeff k j * f (k+1+j)

def collectedMass (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), |majorityCoeff k j|

private theorem collected_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => collectedLift k (fun i => t^i))
      ((2*(k:ℝ)+1) * ((2*k).choose k : ℝ) * (x*(1-x))^k) x := by
  have eq : (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) * (x*(1-x))^k =
      ∑ j ∈ Finset.range (k+1), majorityCoeff k j *
        (((k+1+j : ℕ) : ℝ) * x^(k+1+j-1)) := by
    rw [mul_pow, show 1-x = -x+1 by ring, add_pow, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k+1+j-1 = k+j by omega, pow_add x k j, neg_eq_neg_one_mul x, mul_pow,
      one_pow, majorityCoeff]
    push_cast
    field_simp
  rw [eq]
  unfold collectedLift
  exact HasDerivAt.fun_sum (A := fun j (t : ℝ) => majorityCoeff k j * t^(k+1+j))
    (fun j _ => (hasDerivAt_pow (k+1+j) x).const_mul (majorityCoeff k j))

/-- Collected identity at every real argument, including the signed evaluation at −1. -/
theorem collected_powers (k : ℕ) (x : ℝ) :
    collectedLift k (fun i => x^i) = majority (2*k+1) x := by
  let f := fun t : ℝ => collectedLift k (fun i => t^i) - majority (2*k+1) t
  have h (t : ℝ) : HasDerivAt f 0 t := by
    have ht := (collected_deriv k t).sub (majority_derivative k t)
    rw [sub_self] at ht
    exact ht
  have h0 : f 0 = 0 := by
    simp [f, majority_zero, collectedLift, pow_add]
  exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero
    (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0).trans h0)

theorem collectedMass_eq (k : ℕ) :
    collectedMass k = (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) / ((k:ℝ)+1+j) := by
  unfold collectedMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [majorityCoeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, abs_of_nonneg (show 0 ≤ 2*(k:ℝ)+1 by positivity),
    abs_of_nonneg (show 0 ≤ (k:ℝ)+1+j by positivity)]
  ring

theorem collectedMass_eval (k : ℕ) :
    majority (2*k+1) (-1) = (-1:ℝ)^(k+1) * collectedMass k := by
  rw [← collected_powers, collectedMass_eq]
  unfold collectedLift
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [majorityCoeff, pow_add (-1:ℝ) (k+1) j]
  have hs : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm j, pow_mul]; norm_num
  linear_combination ((-1:ℝ)^(k+1) * (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) *
    (k.choose j : ℝ) / ((k:ℝ)+1+j)) * hs

theorem collectedMass_step (k : ℕ) :
    collectedMass (k+1) + collectedMass k =
      6 * (2:ℝ)^k * ((2*k+1).choose k : ℝ) := by
  have h := majority_two_trial_increment k (-1)
  rw [show 2*k+3 = 2*(k+1)+1 by omega, collectedMass_eval, collectedMass_eval,
    pow_succ (-1:ℝ) (k+1), show (-1:ℝ)*(1 - -1) = (-1)*2 by norm_num,
    mul_pow, pow_succ (2:ℝ)] at h
  apply mul_left_cancel₀ (show (-1:ℝ)^(k+1) ≠ 0 by exact pow_ne_zero _ (by norm_num))
  linarith only [h]

/-- The two bounds have the same limiting constant after division by
2^k times the central binomial coefficient. -/
theorem collectedMass_bounds (k : ℕ) :
    2 * (2:ℝ)^k * ((2*k+1).choose k : ℝ) ≤ 3 * collectedMass k ∧
    3 * collectedMass k ≤ 4 * (2:ℝ)^k * ((2*k).choose k : ℝ) := by
  induction k with
  | zero => norm_num [collectedMass, majorityCoeff]
  | succ k ih =>
    have h := collectedMass_step k
    rw [central_succ, pow_succ, show 2*(k+1)+1 = 2*k+3 by omega]
    constructor
    · have hx : 4 * ((2*k+3).choose (k+1) : ℝ) + 4 * ((2*k).choose k : ℝ) ≤
          18 * ((2*k+1).choose k : ℝ) := by
        apply le_of_mul_le_mul_left _ (show 0 < ((k:ℝ)+2)*(2*k+1) by positivity)
        have hp : 0 ≤ (14*(k:ℝ)+4) * ((2*k+1).choose k : ℝ) := by positivity
        linear_combination 4*(2*(k:ℝ)+1) * odd_choose_step k -
          4*((k:ℝ)+2) * odd_center k + hp
      linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (2:ℝ)^k by positivity), h, ih.2]
    · linarith only [h, ih.1]

theorem central_square_bound (k : ℕ) :
    (3*(k:ℝ)+1) * ((2*k).choose k : ℝ)^2 ≤ 16^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [central_succ, pow_succ (16:ℝ)]
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < ((k:ℝ)+1)^2 by positivity)
    have h := congrArg (fun t : ℝ => t^2) (odd_center k)
    have hp : 0 ≤ 4*(k:ℝ) * ((2*k).choose k : ℝ)^2 := by positivity
    linear_combination 4*(3*(k:ℝ)+4) * h + 16*((k:ℝ)+1)^2 * ih + hp

theorem collectedMass_square (k : ℕ) :
    (3*(k:ℝ)+1) * (3 * collectedMass k)^2 ≤ 16 * 64^k := by
  have h₀ : 0 ≤ collectedMass k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he := pow_le_pow_left₀ (by positivity) (collectedMass_bounds k).2 2
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*(k:ℝ)+1)).trans ?_
  have h := mul_le_mul_of_nonneg_left (central_square_bound k)
    (by positivity : 0 ≤ 16*((2:ℝ)^k)^2)
  have hp : (64:ℝ)^k = ((2:ℝ)^k)^2 * 16^k := by
    rw [show (64:ℝ) = 2^2*16 by norm_num, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
  rw [hp]
  linarith only [h]

/-- Endpoint comparison uses the exact derivative, so it also applies when
the response is only bounded by the stated tolerance. -/
theorem majority_endpoint (k : ℕ) {x b : ℝ} (hx : 0 ≤ x) (h : x ≤ b) (hb : b ≤ 1) :
    majority (2*k+1) x ≤ majority (2*k+1) b := by
  have hm : MonotoneOn (majority (2*k+1)) (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (majority_derivative k t).continuousAt.continuousWithinAt
    · exact fun t _ => (majority_derivative k t).differentiableAt.differentiableWithinAt
    intro t ht
    have h₁ := (interior_subset ht).1
    have h₂ := sub_nonneg.mpr (interior_subset ht).2
    rw [(majority_derivative k t).deriv]
    positivity
  exact hm ⟨hx,h.trans hb⟩ ⟨hx.trans h,hb⟩ h

theorem majority_tail_bounds (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b < 1 / 3) :
    majority (2*k+1) b ≤ b * (4*(b*(1-b)))^k ∧
    (1-2*b) * majority (2*k+1) b ≤ ((2*k+1).choose k : ℝ) * (b*(1-b))^(k+1) := by
  constructor
  · induction k with
    | zero => simp [majority_one]
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+3 by omega, pow_succ]
      refine (majority_contraction hb hu k).trans ?_
      have hs : 0 ≤ 1-b := by linarith
      exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 4*(b*(1-b)))).trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ (show 0 < 1-2*b by linarith)
    linarith only [majority_contraction hb hu k, majority_two_trial_increment k b]

theorem majority_uniform (k : ℕ) {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : a = 0 ∨ a = 1) (he : |r - a| ≤ 7 / 64) :
    |majority (2*k+1) r - a| ≤ majority (2*k+1) (7 / 64) := by
  rcases ha with rfl | rfl
  · rw [sub_zero, abs_of_nonneg (majority_tilt hr hr' _).1]
    rw [sub_zero, abs_of_nonneg hr] at he
    exact majority_endpoint k hr he (by norm_num)
  · have h := sub_nonneg.mpr hr'
    rw [show majority (2*k+1) r - 1 = -majority (2*k+1) (1-r) by
      linarith only [majority_complement (show Odd (2*k+1) from ⟨k,rfl⟩) r],
      abs_neg, abs_of_nonneg (majority_tilt h (by linarith) _).1]
    rw [abs_sub_comm, abs_of_nonneg h] at he
    exact majority_endpoint k h he (by norm_num)

theorem majority_399 (k : ℕ) :
    majority (2*k+1) (7 / 64) ≤ 7 / 64 * (399/1024 : ℝ)^k := by
  have h := (majority_tail_bounds k (by norm_num : (0:ℝ) ≤ 7 / 64) (by norm_num)).1
  rw [show (4:ℝ)*(7 / 64*(1-7 / 64)) = 399/1024 by norm_num] at h
  exact h

theorem majorityEnergy_endpoint {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 8) (k : ℕ) :
    |majorityEnergy P X (2*k+1) - twinMass P| ≤ mass P ^ 2 * majority (2*k+1) (7 / 64) := by
  have hx' : 0 < X := by linarith
  have hl (p : ℕ) (hp : p ∈ P) := Real.log_nonneg
    ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  have ho (p : ℕ) (hp : p ∈ P) : Odd p := by
    apply (hw p hp).1.odd_of_ne_two
    intro h
    have ha := (hw p hp).2.1
    rw [h,Nat.cast_ofNat] at ha
    linarith
  rw [majorityEnergy_error_identity]
  unfold mass
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hl p hp) (hl q hq))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hl p hp) (hl q hq))
  apply majority_uniform k (response_nonneg _) (response_le_one _) (by split <;> simp)
  split
  · rename_i h
    subst q
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (response_le_one _))]
    have hs := twin_loss hw hx' hp hq
    unfold pairValue at hs
    nlinarith only [hs, pow_le_pow_left₀ hη he 2]
  · rename_i h
    rw [sub_zero, abs_of_nonneg (response_nonneg _)]
    have hq' := pair_le hx' hη (by linarith : η ≤ 1/4) (hw p hp).2.1 (hw p hp).2.2
      (hw q hq).2.1 (hw q hq).2.2 (ho p hp) (ho q hq) h
    unfold pairValue at hq'
    linarith only [hq',pow_le_pow_left₀ (by positivity : 0 ≤ 4*η)
      (by linarith : 4*η ≤ 1/2) 4]

/-- The m-th box integral in the same normalization as majority_box_integral. -/
def boxMoment (P : Finset ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q *
    boxCos (4*m) 0 (Real.pi / 2 * (X * (Real.log q - Real.log p) - 2))

theorem collected_box (P : Finset ℕ) (X : ℝ) (k : ℕ) :
    collectedLift k (boxMoment P X) = majorityEnergy P X (2*k+1) := by
  unfold collectedLift boxMoment majorityEnergy
  simp only [boxCos_eval, Real.cos_zero, one_mul, pow_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← collected_powers, collectedLift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pairValue response
  ring

theorem collected_stability (k : ℕ) {f g : ℕ → ℝ} {ε : ℝ}
    (h : ∀ m, k + 1 ≤ m → m ≤ 2 * k + 1 → |f m - g m| ≤ ε) :
    |collectedLift k f - collectedLift k g| ≤ collectedMass k * ε := by
  unfold collectedLift collectedMass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul]
  have hj' := Finset.mem_range.mp hj
  exact mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) (abs_nonneg _)

/-- Exact finite budgets for truncation and synthesis. -/
theorem joint_budget {P : Finset ℕ} {X η ε : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 8) (k : ℕ) (f : ℕ → ℝ)
    (h : ∀ m, k + 1 ≤ m → m ≤ 2 * k + 1 → |f m - boxMoment P X m| ≤ ε) :
    |collectedLift k f - twinMass P| ≤
      collectedMass k * ε + mass P ^ 2 * majority (2*k+1) (7 / 64) := by
  have hs := collected_stability k h
  rw [collected_box] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hs (majorityEnergy_endpoint hw hx hη he k))

/-- At least a factor of three separates consecutive costs. -/
theorem collectedMass_growth (k : ℕ) :
    3 * collectedMass k ≤ collectedMass (k+1) := by
  have hm : ((2*k).choose k : ℝ) ≤ ((2*k+1).choose k : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith only [odd_center k, (by positivity : 0 ≤ (k:ℝ)*((2*k).choose k : ℝ))]
  have hp := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^k by positivity)
  linarith only [hp, (collectedMass_bounds k).2, collectedMass_step k,
    (by positivity : 0 ≤ (2:ℝ)^k * ((2*k+1).choose k : ℝ))]

/-- Cost for total weight W and per-integral uncertainty ε. -/
def majorityCost (W ε b : ℝ) (k : ℕ) : ℝ :=
  collectedMass k * ε + W * majority (2*k+1) b

theorem majorityCost_convex {W ε b : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hb : 0 ≤ b) (hu : b < 1 / 3) :
    Monotone (fun k : ℕ => majorityCost W ε b (k+1) - majorityCost W ε b k) := by
  apply monotone_nat_of_le_succ
  intro k
  have hm : 0 ≤ collectedMass k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hm' : 0 ≤ collectedMass (k+1) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht : 2 * collectedMass (k+1) ≤ collectedMass (k+1+1) + collectedMass k := by
    linarith only [collectedMass_growth (k+1), hm, hm']
  have hc : 0 ≤ majority (2*k+1) b - majority (2*k+3) b := by
    rw [← neg_sub (majority (2*k+3) b), majority_two_trial_increment]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
      (pow_nonneg (mul_nonneg hb (by linarith)) _))
  have hd : 2 * majority (2*k+3) b ≤ majority (2*k+5) b + majority (2*k+1) b := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+2 by positivity)
    have hp : 0 ≤ ((k:ℝ)+2 - (4*k+6)*(b*(1-b))) := by
      nlinarith only [sq_nonneg (1-2*b), mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)
        (sq_nonneg (1-2*b))]
    linarith only [majority_deficit_step k b, mul_nonneg hp hc]
  unfold majorityCost
  rw [show 2*(k+1)+1 = 2*k+3 by omega, show 2*(k+1+1)+1 = 2*k+5 by omega]
  linarith only [mul_le_mul_of_nonneg_right ht hε, mul_le_mul_of_nonneg_left hd hW]

/-- Checking the two adjacent degrees certifies the global optimum over
all odd degrees, including the boundary k = 0. -/
theorem majorityCost_min {W ε b : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hb : 0 ≤ b) (hu : b < 1 / 3) (k : ℕ)
    (left : ∀ i, i + 1 = k → majorityCost W ε b k ≤ majorityCost W ε b i)
    (right : majorityCost W ε b k ≤ majorityCost W ε b (k + 1)) (j : ℕ) :
    majorityCost W ε b k ≤ majorityCost W ε b j := by
  have hm := majorityCost_convex hW hε hb hu
  rcases le_total k j with hj | hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h := hm hn
      dsimp only at h
      linarith
  · suffices ∀ n, j ≤ n → n ≤ k → majorityCost W ε b n ≤ majorityCost W ε b j from
      this k hj le_rfl
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih =>
      intro hnk
      obtain ⟨i,hi⟩ : ∃ i, i + 1 = k := ⟨k-1, by omega⟩
      have h := hm (show n ≤ i by omega)
      dsimp only at h
      rw [hi] at h
      linarith only [left i hi, h, ih (by omega)]

theorem nontwin_response_cap {X : ℝ} (hx : 2 < X) {p q : ℕ}
    (hp : p ∈ fullWindow X (X / 8)) (hq : q ∈ fullWindow X (X / 8))
    (hn : q ≠ p + 2) {a : ℝ} (ha : 1 / 625 ≤ a) (ha₄ : response (32 / 9) ≤ a) :
    pairValue X p q ≤ a := by
  have hx' : 0 < X := by linarith
  obtain ⟨hp₀,hp₁,hp₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
  obtain ⟨hq₀,hq₁,hq₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq
  have ho : Odd p := hp₀.odd_of_ne_two (by rintro rfl; norm_num at hp₁; linarith)
  have ho' : Odd q := hq₀.odd_of_ne_two (by rintro rfl; norm_num at hq₁; linarith)
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := ho'
  by_cases h4 : q = p + 4
  · have he : (q:ℝ) = p + 4 := by exact_mod_cast h4
    have hg := relative_coordinates hx' hp₁ (by linarith : (p:ℝ) ≤ q) hq₂
    let u := X * (Real.log q - Real.log p)
    let v := Real.pi / 2 * (u-2)
    let v₀ := Real.pi / 2 * (32/9-2)
    have h₀ : Real.pi / 2 ≤ v₀ := by unfold v₀; linarith [Real.pi_pos]
    have hv : v₀ ≤ v := by
      apply mul_le_mul_of_nonneg_left _ (half_pos Real.pi_pos).le
      dsimp [u]
      linarith
    have hv' : v ≤ Real.pi := by
      dsimp [v,u]
      linarith only [mul_le_mul_of_nonneg_left (show X * (Real.log q - Real.log p) ≤ 4
        by linarith) Real.pi_pos.le]
    have hs : Real.sin v ≤ Real.sin v₀ := by
      have h : Real.sin (Real.pi - v) ≤ Real.sin (Real.pi - v₀) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      simpa only [Real.sin_pi_sub] using h
    have hv₀ := lt_of_lt_of_le (half_pos Real.pi_pos) h₀
    have hpv := hv₀.trans_le hv
    refine le_trans ?_ ha₄
    change Real.sinc v ^ 4 ≤ Real.sinc v₀ ^ 4
    rw [Real.sinc_of_ne_zero hpv.ne', Real.sinc_of_ne_zero hv₀.ne']
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hpv.le hv'
    exact pow_le_pow_left₀ (div_nonneg hsn hpv.le)
      ((div_le_div_of_nonneg_right hs hpv.le).trans
        (div_le_div_of_nonneg_left (hsn.trans hs) hv₀ hv)) 4
  · by_cases he : p = q
    · rw [← he]
      have hz : pairValue X p p = 0 := by
        unfold pairValue response
        rw [sub_self, mul_zero, show Real.pi / 2 * (0-2) = -Real.pi by ring,
          Real.sinc_of_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero), Real.sin_neg,
          Real.sin_pi]
        norm_num
      rw [hz]
      linarith
    apply le_trans _ ha
    have far {u : ℝ} (hu : 10 / 3 ≤ |u-2|) : response u ≤ 1 / 625 := by
      let v := Real.pi / 2 * (u-2)
      have hv : 5 ≤ |v| := by
        unfold v
        rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]
        linarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le]
      have hpv : 0 < |v| := by linarith
      have hs : |Real.sinc v| ≤ 1 / 5 := by
        rw [Real.sinc_of_ne_zero (abs_pos.mp hpv), abs_div, div_le_iff₀ hpv]
        linarith only [Real.abs_sin_le_one v,hv]
      have h := pow_le_pow_left₀ (abs_nonneg _) hs 4
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc v ^ 4)] at h
      change Real.sinc v ^ 4 ≤ 1 / 625
      linarith
    unfold pairValue
    apply far
    rcases lt_or_gt_of_ne he with h|h
    · have h6 : (p:ℝ) + 6 ≤ q := by exact_mod_cast (show p + 6 ≤ q by omega)
      have hg := relative_coordinates hx' hp₁ (by linarith : (p:ℝ) ≤ q) hq₂
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : (q:ℝ) + 2 ≤ p := by exact_mod_cast (show q + 2 ≤ p by omega)
      have hg := relative_coordinates hx' hq₁ (by linarith : (q:ℝ) ≤ p) hp₂
      exact le_trans (by linarith) (neg_le_abs _)

theorem majority_hit_lower {X : ℝ} (hx : 2 < X) (k : ℕ)
    {p : ℕ} (hp : p ∈ fullWindow X (X / 8)) (hq : p + 2 ∈ fullWindow X (X / 8)) :
    Real.log X ^ 2 * (57 / 64) ≤ majorityEnergy (fullWindow X (X / 8)) X (2*k+1) := by
  let P := fullWindow X (X / 8)
  have hx' : 0 < X := by linarith
  have hw : PrimeWindow X (1 / 8) P := by
    intro n hn
    rw [show X * (1 + 1/8) = X + X / 8 by ring]
    exact (mem_fullWindow (by positivity)).mp hn
  have hl := Real.log_nonneg (by linarith : 1 ≤ X)
  have hlog (n : ℕ) (hn : n ∈ P) := Real.log_le_log hx' (hw n hn).2.1
  have hb : 57 / 64 ≤ majority (2*k+1) (pairValue X p (p + 2)) := by
    have ha := majority_uniform k (r := pairValue X p (p + 2)) (a := 1)
      (response_nonneg _) (response_le_one _) (Or.inr rfl) (by
        have h1 : pairValue X p (p + 2) ≤ 1 := response_le_one _
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith only [twin_loss hw hx' hp hq])
    have hc : (399/1024 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [(abs_le.mp ha).1, majority_399 k, hc]
  have hn (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) :
      0 ≤ Real.log i * Real.log j * majority (2*k+1) (pairValue X i j) :=
    mul_nonneg (mul_nonneg (hl.trans (hlog i hi)) (hl.trans (hlog j hj)))
      (majority_tilt (response_nonneg _) (response_le_one _) (2*k+1)).1
  unfold majorityEnergy
  refine le_trans ?_ (Finset.single_le_sum (fun i hi => Finset.sum_nonneg (hn i hi)) hp)
  refine le_trans ?_ (Finset.single_le_sum (hn p hp) hq)
  rw [sq]
  exact mul_le_mul (mul_le_mul (hlog p hp) (hlog _ hq) hl (hl.trans (hlog p hp)))
    hb (by norm_num) (mul_nonneg (hl.trans (hlog p hp)) (hl.trans (hlog _ hq)))

/-- A small response gives a bound linear in the first raw moment. -/
theorem majority_row_bound {r a : ℝ} (hr : 0 ≤ r) (hl : r ≤ a)
    (hu : a < 1 / 3) (k : ℕ) :
    (1-2*a) * majority (2*k+1) r ≤ ((2*k+1).choose k : ℝ) * (a*(1-a))^k * r := by
  have h := (majority_tail_bounds k hr (hl.trans_lt hu)).2
  have he := (majority_tilt hr (by linarith) (2*k+1)).1
  have hg : r*(1-r) ≤ a*(1-a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-r-a by linarith)]
  have hp : 0 ≤ r*(1-r) := mul_nonneg hr (by linarith)
  have hp' := mul_le_mul (pow_le_pow_left₀ hp hg k) (show r*(1-r) ≤ r by nlinarith)
    hp (pow_nonneg (hp.trans hg) k)
  rw [pow_succ] at h
  linarith only [h, mul_le_mul_of_nonneg_right hl he,
    mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg ((2*k+1).choose k) : (0:ℝ) ≤ _)]

theorem majority_empty_bound {X a : ℝ} (hx : 2 < X)
    (ha : 1 / 625 ≤ a) (ha₄ : response (32 / 9) ≤ a) (hu : a < 1 / 3)
    (k : ℕ) (hn : ¬ ∃ p ∈ fullWindow X (X / 8), p + 2 ∈ fullWindow X (X / 8)) :
    (1-2*a) * majorityEnergy (fullWindow X (X / 8)) X (2*k+1) ≤
      ((2*k+1).choose k : ℝ) * (a*(1-a))^k * boxMoment (fullWindow X (X / 8)) X 1 := by
  have hl (p : ℕ) (hp : p ∈ fullWindow X (X / 8)) : 0 ≤ Real.log p := by
    have hx' : 0 < X := by linarith
    have h := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
    exact Real.log_nonneg (by linarith [h.2.1])
  unfold majorityEnergy boxMoment
  simp only [boxCos_eval, Real.cos_zero, one_mul, mul_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
  have h := nontwin_response_cap hx hp hq (by rintro rfl; exact hn ⟨p,hp,hq⟩) ha ha₄
  have ht := mul_le_mul_of_nonneg_left (majority_row_bound (response_nonneg _) h hu k)
    (mul_nonneg (hl p hp) (hl q hq))
  unfold pairValue response at ht ⊢
  linarith only [ht]

/-- Detection on the actual window with errors on separate finite integrals.
The budgets require only an upper bound on the first moment. -/
theorem collected_detection {X a ε : ℝ} (hx : 2 < X)
    (ha : 1 / 625 ≤ a) (ha₄ : response (32 / 9) ≤ a) (hu : a < 1 / 3)
    (k : ℕ) (f : ℕ → ℝ)
    (h : ∀ m, k + 1 ≤ m → m ≤ 2 * k + 1 →
      |f m - boxMoment (fullWindow X (X / 8)) X m| ≤ ε)
    (he : collectedMass k * ε ≤ Real.log X ^ 2 / 4)
    (hb : ((2 * k + 1).choose k : ℝ) * (a * (1 - a)) ^ k * boxMoment (fullWindow X (X / 8)) X 1 ≤
      (1 - 2 * a) * (Real.log X ^ 2 / 4)) :
    Real.log X ^ 2 / 2 < collectedLift k f ↔
      ∃ p ∈ fullWindow X (X / 8), p + 2 ∈ fullWindow X (X / 8) := by
  have hs := (collected_stability k h).trans he
  rw [collected_box] at hs
  constructor
  · intro ht
    by_contra hn
    have hN := le_of_mul_le_mul_left ((majority_empty_bound hx ha ha₄ hu k hn).trans hb)
      (show 0 < 1-2*a by linarith)
    linarith only [ht, hN, (abs_le.mp hs).2]
  · rintro ⟨p,hp,hq⟩
    have hl := Real.log_pos (by linarith : 1 < X)
    linarith only [majority_hit_lower hx k hp hq, (abs_le.mp hs).1, pow_pos hl 2]


/-- The common alternating perturbation attains the entire adjacent cost. -/
theorem adjacent_extremizer (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    |collectedLift (k+1) (fun i => (-1:ℝ)^i) - θ * collectedLift k (fun i => (-1:ℝ)^i)| =
      collectedMass (k+1) + θ * collectedMass k := by
  have hn (i : ℕ) : 0 ≤ collectedMass i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [collected_powers, collected_powers, collectedMass_eval, collectedMass_eval,
    pow_succ (-1:ℝ) (k+1)]
  rw [show (-1:ℝ)^(k+1) * -1 * collectedMass (k+1) - θ * ((-1:ℝ)^(k+1) * collectedMass k) =
    -((-1:ℝ)^(k+1)) * (collectedMass (k+1) + θ * collectedMass k) by ring,
    abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (add_nonneg (hn _) (mul_nonneg hθ (hn _)))]

open Filter in
/-- The reverse comparison follows from the increasing deficit ratio
in Mixed paper-328. No division by the response or by a tail is needed. -/
theorem majority_contraction_lower {r : ℝ} (hr : 0 ≤ r) (hu : r < 1 / 3) (k : ℕ) :
    (4*(k:ℝ)+6) * (r*(1-r)) * majority (2*k+1) r ≤
      ((k:ℝ)+2) * majority (2*k+3) r := by
  let M : ℕ → ℝ := fun n => majority (2*n+1) r
  let A : ℕ → ℝ := fun n =>
    (4*(k:ℝ)+6) * (r*(1-r)) * M n - ((k:ℝ)+2) * M (n+1)
  have hlim : Tendsto M atTop (nhds 0) := by
    have hp : 0 ≤ 4*(r*(1-r)) := by
      have : 0 ≤ 1-r := by linarith
      positivity
    have ht : 4*(r*(1-r)) < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1-2*r by linarith)]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp ht).const_mul r
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (majority_tilt hr (by linarith) (2*n+1)).1)
      (fun n => (majority_tail_bounds n hr hu).1)
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ n+1 by dsimp; omega) tendsto_id
  have hA : Tendsto A atTop (nhds 0) := by
    simpa [A, Function.comp_def] using
      (hlim.const_mul ((4*(k:ℝ)+6)*(r*(1-r)))).sub ((hlim.comp hs).const_mul ((k:ℝ)+2))
  have step (n : ℕ) (hn : k ≤ n) : A n ≤ A (n+1) := by
    have hd : 0 ≤ majority (2*n+1) r - majority (2*n+3) r := by
      rw [← neg_sub (majority (2*n+3) r), majority_two_trial_increment]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
        (pow_nonneg (mul_nonneg hr (by linarith)) _))
    have hp := mul_nonneg (sub_nonneg.mpr (show (k:ℝ) ≤ n by exact_mod_cast hn))
      (mul_nonneg (mul_nonneg hr (show 0 ≤ 1-r by linarith)) hd)
    dsimp [A,M]
    rw [show 2*(n+1)+1 = 2*n+3 by omega, show 2*(n+1+1)+1 = 2*n+5 by omega]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+2 by positivity)
    linarith only [hp, congrArg (fun t : ℝ => ((k:ℝ)+2)*t) (majority_deficit_step n r)]
  have hk : A k ≤ 0 := by
    apply ge_of_tendsto hA
    refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (step i hi)
  dsimp [A,M] at hk
  rw [show 2*(k+1)+1 = 2*k+3 by omega] at hk
  exact sub_nonpos.mp hk

/-- The signed adjacent-degree test saves another inverse power of
the degree. Here k = m + h and θ is an upper bound for 4r(1−r). -/
theorem majority_adjacent_gain {r θ : ℝ} (hr : 0 ≤ r) (hu : r < 1 / 3)
    (ht : 4 * (r * (1 - r)) ≤ θ) (m h : ℕ) :
    let k := m + h
    0 ≤ θ * majority (2*k+1) r - majority (2*k+3) r ∧
    ((h:ℝ)+1) * (θ * majority (2*k+1) r - majority (2*k+3) r) ≤
      2 * θ^(h+1) * majority (2*m+1) r := by
  let k := m+h
  let y := 4*(r*(1-r))
  have hy : 0 ≤ y := by
    have : 0 ≤ 1-r := by linarith
    unfold y
    positivity
  have hM (i : ℕ) := (majority_tilt hr (by linarith) (2*i+1)).1
  have iter (j : ℕ) : majority (2*(m+j)+1) r ≤ y^j * majority (2*m+1) r := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(m+(j+1))+1 = 2*(m+j)+3 by omega, pow_succ]
      refine (majority_contraction hr hu (m+j)).trans ?_
      exact (mul_le_mul_of_nonneg_left ih hy).trans_eq (by ring)
  have hN : 0 ≤ y * majority (2*k+1) r - majority (2*k+3) r :=
    sub_nonneg.mpr (majority_contraction hr hu k)
  have hle : (h:ℝ)+1 ≤ (k:ℝ)+2 := by
    have hh : (h:ℝ) ≤ k := by exact_mod_cast (show h ≤ k by unfold k; omega)
    linarith
  have h₁ : ((h:ℝ)+1) * (y * majority (2*k+1) r - majority (2*k+3) r) ≤
      y * majority (2*k+1) r := by
    refine (mul_le_mul_of_nonneg_right hle hN).trans ?_
    have hp := mul_nonneg hy (hM k)
    unfold y at hp ⊢
    linarith only [hp, majority_contraction_lower hr hu k]
  have h₂ := mul_le_mul_of_nonneg_right (MixedTP06Mellin.power_margin_le h hy ht) (hM m)
  have h₃ := mul_le_mul_of_nonneg_left (iter h)
    (mul_nonneg (by positivity : 0 ≤ (h:ℝ)+1) (sub_nonneg.mpr ht))
  have h₄ := mul_le_mul_of_nonneg_left (iter h) hy
  change 0 ≤ θ * majority (2*k+1) r - majority (2*k+3) r ∧
    ((h:ℝ)+1) * (θ * majority (2*k+1) r - majority (2*k+3) r) ≤ _
  constructor
  · exact sub_nonneg.mpr ((majority_contraction hr hu k).trans
      (mul_le_mul_of_nonneg_right ht (hM k)))
  · change y ≤ θ at ht
    change ((h:ℝ)+1) * (θ-y) * majority (2*k+1) r ≤
      ((h:ℝ)+1) * (θ-y) * (y^h * majority (2*m+1) r) at h₃
    change y * majority (2*k+1) r ≤ y * (y^h * majority (2*m+1) r) at h₄
    rw [pow_succ y] at h₂
    push_cast at h₂
    linarith only [h₁,h₂,h₃,h₄, mul_nonneg (pow_nonneg (hy.trans ht) (h+1)) (hM m)]

run_cmd do
  for decl in [``majority_derivative, ``collected_powers, ``collectedMass_eq,
      ``collectedMass_eval, ``collectedMass_step, ``collectedMass_bounds,
      ``central_square_bound, ``collectedMass_square, ``majority_tail_bounds,
      ``majority_399, ``joint_budget, ``majorityCost_min,
      ``collected_detection, ``adjacent_extremizer, ``majority_adjacent_gain] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinMellinWindow
end
