import RiemannResearch.Analysis.OneOrdinateTwinCriterion

/-!
# One-sided lag-two certificates
All tests are finite and deterministic. Frequent surplus is an additional
hypothesis. In particular a Reading need not come from a zeta zero.
-/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

def primeRows (x : ℝ) := (window x).filter Nat.Prime

def excess (y : ℕ → ℝ) (p : ℕ) := max (y p - primeBit (p+2)) 0

def cost (x : ℝ) (y : ℕ → ℝ) := ∑ p ∈ primeRows x, excess y p

def energy (x : ℝ) (y : ℕ → ℝ) := ∑ p ∈ primeRows x, (excess y p) ^ 2

def credit (x : ℝ) (y : ℕ → ℝ) := ∑ p ∈ primeRows x, y p

theorem surplus_exact (x : ℝ) (y : ℕ → ℝ) :
    credit x y - cost x y = ∑ p ∈ primeRows x, min (y p) (primeBit (p+2)) := by
  unfold credit cost
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold excess
  rcases le_total (y p) (primeBit (p+2)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    ring

theorem surplus_le_block {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ) :
    credit x y - cost x y ≤ twins (2*x) - twins x := by
  rw [surplus_exact, block_exact hx, primeRows, sum_filter]
  apply sum_le_sum
  intro p _
  by_cases hp : p.Prime
  · rw [if_pos hp, show primeBit p = 1 by simp [primeBit, hp], one_mul]
    exact min_le_right _ _
  · simp [primeBit, hp]

theorem cost_sq (x : ℝ) (y : ℕ → ℝ) :
    cost x y ^ 2 ≤ ((primeRows x).card : ℝ) * energy x y := by
  simpa [cost, energy] using
    (Finset.sum_mul_sq_le_sq_mul_sq (primeRows x) (fun _ => (1:ℝ)) (excess y))

theorem edge_cost (x : ℝ) (y : ℕ → ℝ) (edge : Finset ℕ) (δ C : ℝ)
    (h : ∀ p ∈ primeRows x, excess y p ≤ δ + if p ∈ edge then C else 0) :
    cost x y ≤ ((primeRows x).card : ℝ) * δ +
      (((primeRows x).filter (· ∈ edge)).card : ℝ) * C := by
  unfold cost
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem frequent_surplus (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, cost x (y x) < credit x (y x)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  intro N
  obtain ⟨x,hs,hx⟩ := (h.and_eventually (eventually_ge_atTop (N:ℝ))).exists
  have ht := sub_pos.mpr hs
  rw [surplus_exact] at ht
  by_contra hn
  apply (not_le.mpr ht)
  apply sum_nonpos
  intro p hp
  obtain ⟨hw,hp'⟩ := mem_filter.mp hp
  have hg := lt_of_le_of_lt (Nat.le_floor hx) (mem_Ioc.mp hw).1
  have hq : ¬ (p+2).Prime := fun hq => hn ⟨p,hg,hp',hq⟩
  exact (min_le_right _ _).trans (by simp [primeBit,hq])

theorem frequent_energy (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, 0 < credit x (y x) ∧
      ((primeRows x).card : ℝ) * energy x (y x) < credit x (y x) ^ 2) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply frequent_surplus y
  apply h.mono
  intro x hx
  nlinarith [hx.1, (cost_sq x (y x)).trans_lt hx.2]

def readRow (b : Experiment) (labels : ℝ → Finset ℕ) (x : ℝ) (p : ℕ) :=
  ∑ i ∈ labels x, (b x i).rowValue p

theorem credit_eq_moment (b : Experiment) (labels : ℝ → Finset ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) :
    credit x (readRow b labels x) = moment b labels x := by
  have h := moment_exact b labels hx hw
  rw [block_exact hx, sub_eq_iff_eq_add] at h
  rw [h, ← sum_add_distrib, credit, primeRows, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [readRow, rowError, primeBit, hp]

theorem cosine_surplus (b : Experiment) (labels : ℝ → Finset ℕ)
    (h : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      cost x (readRow b labels x) < moment b labels x) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply frequent_surplus (readRow b labels)
  apply (h.and_eventually (eventually_ge_atTop (0:ℝ))).mono
  intro x hx
  rw [credit_eq_moment b labels hx.2 hx.1.1]
  exact hx.1.2

/-- Capping only above preserves all negative cancellation. -/
def capRow (y : ℕ → ℝ) (p : ℕ) := min (y p) 1

theorem cap_energy (x : ℝ) (y : ℕ → ℝ) :
    energy x (capRow y) =
      ∑ p ∈ (primeRows x).filter (fun p => ¬ (p+2).Prime), (max (capRow y p) 0) ^ 2 := by
  rw [energy, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : (p+2).Prime
  · have he : capRow y p - 1 ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
    simp [excess, primeBit, hp, max_eq_right he]
  · simp [excess, primeBit, hp]

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Signed residual, normalized only after inversion. -/
def signedTail (f : ℕ → ℕ → ℝ) (a : ℕ) :=
  (∑ k ∈ Icc 1 (towerDepth a), (μ k : ℝ) *
    (f a k - towerCenter (towerDepth a) a k)) / Real.log a

theorem signedTail_eq (f : ℕ → ℕ → ℝ) {a : ℕ} (ha : 1 < a) :
    signedTail f a = towerReading f a - primeBit a := by
  have hk : 1 ≤ towerDepth a := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have hl := log_pos (show (1:ℝ) < a by exact_mod_cast ha)
  rw [towerReading, signedTail, ← towerResidual hk ha (f a), sub_div, mul_div_cancel_right₀ _ hl.ne']

/-- Allow a different split of the signed error on every row. -/
theorem tower_energy (x : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    energy x y ≤ ∑ p ∈ primeRows x,
      (max (y p - towerReading f (p+2) + t p) 0 +
        max (signedTail f (p+2) - t p) 0) ^ 2 := by
  apply sum_le_sum
  intro p _
  rw [signedTail_eq f (by omega : 1 < p+2)]
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le
  · exact le_trans (by linarith :
      y p - primeBit (p+2) ≤ (y p - towerReading f (p+2) + t p) +
        (towerReading f (p+2) - primeBit (p+2) - t p))
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- Drop rows without a tower witness and bound the retained weights by one. -/
def screened (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) (p : ℕ) :=
  if t < towerReading f (p+2) then max (capRow y p) 0 else 0

def leaks (x : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) :=
  (primeRows x).filter fun p => 0 < y p ∧ t < signedTail f (p+2)

theorem screened_bound (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) (p : ℕ) :
    excess (screened y f t) p ≤
      if 0 < y p ∧ t < signedTail f (p+2) then 1 else 0 := by
  have hu : screened y f t p ≤ 1 := by
    unfold screened
    split
    · exact max_le (min_le_right _ _) zero_le_one
    · exact zero_le_one
  unfold excess
  by_cases hp : (p+2).Prime
  · rw [primeBit, if_pos hp, max_eq_right (sub_nonpos.mpr hu)]
    split <;> norm_num
  rw [signedTail_eq f (by omega : 1 < p+2), primeBit, if_neg hp, sub_zero, sub_zero]
  by_cases h : t < towerReading f (p+2)
  · by_cases hy : 0 < y p
    · rw [if_pos ⟨hy,h⟩]
      exact max_le hu zero_le_one
    · have hz : capRow y p ≤ 0 := (min_le_left _ _).trans (le_of_not_gt hy)
      simp [screened, h, hy, max_eq_right hz]
  · simp [screened, h]

theorem screened_budgets (x : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    energy x (screened y f t) ≤ cost x (screened y f t) ∧
    cost x (screened y f t) ≤ ((leaks x y f t).card : ℝ) := by
  constructor
  · apply sum_le_sum
    intro p _
    have hu : excess (screened y f t) p ≤ 1 :=
      (screened_bound y f t p).trans (by split <;> norm_num)
    have hz : 0 ≤ excess (screened y f t) p := le_max_right _ _
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hu)]
  · unfold cost leaks
    rw [← sum_boole]
    exact sum_le_sum fun p _ => screened_bound y f t p

theorem screened_twins (y : ℝ → ℕ → ℝ) (f : ℝ → ℕ → ℕ → ℝ) (t : ℝ → ℝ)
    (h : ∃ᶠ x in atTop, ((leaks x (y x) (f x) (t x)).card : ℝ) <
      credit x (screened (y x) (f x) (t x))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply frequent_surplus (fun x => screened (y x) (f x) (t x))
  exact h.mono fun x hx => (screened_budgets x _ _ _).2.trans_lt hx

/-- Weight a centered cross moment on the upper-prime columns and read it
at the shifted lower row. The correction is the real part of the product
of the two marginal means when the inputs are complex phase marks. -/
def centeredCrossRow (Q : Finset ℕ) (K G C : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ q ∈ Q, K (p + 2) q * (G (p + 2) q - C (p + 2) q)

/-- A unit-diagonal contraction preserves the diagonal bit. Raw Gram error
and the centering correction are charged separately, on the given rows. -/
theorem centeredCrossRow_error (Q : Finset ℕ) (K G C : ℕ → ℕ → ℝ) (p : ℕ)
    (hd : K (p + 2) (p + 2) = 1) (hk : ∀ q ∈ Q, |K (p + 2) q| ≤ 1) :
    |centeredCrossRow Q K G C p - (if p + 2 ∈ Q then 1 else 0)| ≤
      ∑ q ∈ Q, (|G (p + 2) q - (if q = p + 2 then 1 else 0)| + |C (p + 2) q|) := by
  classical
  have hdiag : (∑ q ∈ Q, K (p + 2) q * (if q = p + 2 then 1 else 0)) =
      (if p + 2 ∈ Q then (1:ℝ) else 0) := by
    simp [mul_ite, hd]
  unfold centeredCrossRow
  rw [← hdiag, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hk q hq) (abs_nonneg _)).trans ?_
  rw [one_mul, sub_right_comm]
  simpa only [sub_eq_add_neg, abs_neg] using
    (abs_add_le (G (p + 2) q - (if q = p + 2 then 1 else 0)) (-C (p + 2) q))

theorem centeredCrossRow_cost (x : ℝ) (Q : Finset ℕ) (K G C : ℕ → ℕ → ℝ)
    (hq : ∀ p ∈ primeRows x, (p + 2 ∈ Q ↔ (p + 2).Prime))
    (hd : ∀ p ∈ primeRows x, K (p + 2) (p + 2) = 1)
    (hk : ∀ p ∈ primeRows x, ∀ q ∈ Q, |K (p + 2) q| ≤ 1) :
    cost x (centeredCrossRow Q K G C) ≤ ∑ p ∈ primeRows x,
      ∑ q ∈ Q, (|G (p + 2) q - (if q = p + 2 then 1 else 0)| + |C (p + 2) q|) := by
  unfold cost excess
  refine sum_le_sum fun p hp => ?_
  have h := centeredCrossRow_error Q K G C p (hd p hp) (hk p hp)
  simp only [hq p hp] at h
  change max (_ - (if (p + 2).Prime then 1 else 0)) 0 ≤ _
  exact max_le ((le_abs_self _).trans h) ((abs_nonneg _).trans h)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.centeredCrossRow_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centeredCrossRow_error

/--
info: 'RiemannResearch.Analysis.OneOrdinate.centeredCrossRow_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centeredCrossRow_cost

end RiemannResearch.Analysis.OneOrdinate
