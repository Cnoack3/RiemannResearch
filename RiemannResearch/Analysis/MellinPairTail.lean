import RiemannResearch.Analysis.MellinLocalFactors
import RiemannResearch.Analysis.MellinWheel
import RiemannResearch.Analysis.MellinTruncation

/-!
# Truncation of the double wheel density

The two discarded regions are disjoint after restricting the first coordinate
of the second region. The cost of the unrestricted coordinate is at most
the inverse square of the wheel density. The proof also accounts for the
normalization by this same square.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.CompositeMellinTransfer

def pairKept (X : ℕ) := (wheelPrimes X).powerset.filter (fun A : Finset ℕ =>
  (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X))

def pairPartial (X : ℕ) (f : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ pairKept X, ∑ B ∈ pairKept X, f A B

private def mass (A : Finset ℕ) : ℝ := ∏ p ∈ A, (2 : ℝ) / p

private theorem mass_nonneg (A : Finset ℕ) : 0 ≤ mass A :=
  prod_nonneg fun _ _ => by positivity

private theorem split_wheel (X : ℕ) (g : Finset ℕ → ℝ) :
    (∑ A ∈ pairKept X, g A) + (∑ A ∈ omitted X, g A) =
      ∑ A ∈ (wheelPrimes X).powerset, g A := by
  simpa only [pairKept, omitted, not_le] using sum_filter_add_sum_filter_not
    (wheelPrimes X).powerset (fun A : Finset ℕ =>
      (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)) g

variable (f : Finset ℕ → Finset ℕ → ℝ)
    (hf : ∀ A B, |f A B| ≤ (∏ p ∈ A, (2 : ℝ) / p) * ∏ p ∈ B, (2 : ℝ) / p)

include hf in
private theorem rectangle_bound (S T : Finset (Finset ℕ)) :
    |∑ A ∈ S, ∑ B ∈ T, f A B| ≤ (∑ A ∈ S, mass A) * ∑ B ∈ T, mass B := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => hf A B)

include hf in
private theorem cut_pair (X : ℕ) :
    |pairPartial X f - ∑ A ∈ (wheelPrimes X).powerset,
      ∑ B ∈ (wheelPrimes X).powerset, f A B| ≤
      2 * discarded X * ∑ A ∈ (wheelPrimes X).powerset, mass A := by
  let U := (wheelPrimes X).powerset
  have eq : (∑ A ∈ U, ∑ B ∈ U, f A B) =
      pairPartial X f + (∑ A ∈ pairKept X, ∑ B ∈ omitted X, f A B) +
      ∑ A ∈ omitted X, ∑ B ∈ U, f A B := by
    refine (split_wheel X (fun A => ∑ B ∈ U, f A B)).symm.trans ?_
    unfold pairPartial
    rw [← sum_add_distrib]
    exact congrArg (· + ∑ A ∈ omitted X, ∑ B ∈ U, f A B)
      (sum_congr rfl fun A _ => (split_wheel X (f A)).symm)
  have h : (∑ A ∈ pairKept X, mass A) ≤ ∑ A ∈ U, mass A :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ => mass_nonneg A)
  have hd : 0 ≤ ∑ B ∈ omitted X, mass B := sum_nonneg fun B _ => mass_nonneg B
  rw [abs_sub_comm, eq, add_assoc, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ((add_le_add (rectangle_bound f hf _ _)
    (rectangle_bound f hf _ _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_right h hd) le_rfl).trans_eq ?_
  change _ = 2 * (∑ B ∈ omitted X, mass B) * ∑ A ∈ U, mass A
  ring

open MellinLocalFactors in
theorem pair_wheel_lower : ∀ᶠ X : ℕ in atTop,
    0 < V (wheelPrimes X) ∧ 1 ≤ V (wheelPrimes X) * Real.log X := by
  filter_upwards [wheel_lower] with X hx
  let W := wheel X (zetaCut X)
  have hW : 0 < W := by
    change 0 < ∏ p ∈ wheelPrimes X, p
    exact Finset.prod_pos (fun p h => (mem_filter.mp h).2.1.pos)
  have he : W.primeFactors = wheelPrimes X :=
    Nat.primeFactors_prod (s := wheelPrimes X) (fun p h => (mem_filter.mp h).2.1)
  have htot : (Nat.totient W : ℝ) / (W : ℝ) = V (wheelPrimes X) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ (by positivity), he]
    simp only [V, single, one_div]
  rw [← htot]
  exact hx

open MellinLocalFactors in
private theorem full_mass {X : ℕ} (hv : 0 < V (wheelPrimes X))
    (hl : 1 ≤ V (wheelPrimes X) * Real.log X) :
    ∑ A ∈ (wheelPrimes X).powerset, mass A ≤ Real.log X ^ 2 := by
  have h : (V (wheelPrimes X))⁻¹ ≤ Real.log X := by
    rwa [← inv_mul_le_iff₀ hv, mul_one] at hl
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  unfold mass V single
  rw [← prod_one_add, ← prod_inv_distrib, ← prod_pow]
  refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.one_lt
  have h₀ : 0 < (p : ℝ) := by linarith
  have h₁ : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one h₀).mpr hp')
  have hx : 1 + 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← one_div (1 - 1 / (p : ℝ)), le_div_iff₀ h₁]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx 2)
  nlinarith [sq_nonneg (1 / (p : ℝ)), show 2 / (p : ℝ) = 2 * (1 / p) by ring]

include hf in
theorem pair_tail_bound : ∀ᶠ X : ℕ in atTop,
    |pairPartial X f - ∑ A ∈ (wheelPrimes X).powerset,
      ∑ B ∈ (wheelPrimes X).powerset, f A B| ≤
      2 * discarded X * Real.log X ^ 2 := by
  filter_upwards [pair_wheel_lower] with X hx
  have hd : 0 ≤ discarded X := by
    unfold discarded tail
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  exact (cut_pair f hf X).trans
    (mul_le_mul_of_nonneg_left (full_mass hx.1 hx.2) (by positivity))

open MellinLocalFactors in
include hf in
theorem pair_tail_rapid : Rapid fun X =>
    (pairPartial X f - ∑ A ∈ (wheelPrimes X).powerset,
      ∑ B ∈ (wheelPrimes X).powerset, f A B) / V (wheelPrimes X) ^ 2 := by
  intro k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim := (discarded_rapid (k + 4)).const_mul (2 : ℝ)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [pair_tail_bound f hf, pair_wheel_lower,
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X h hv hx
  change 0 < Real.log X at hx
  have h₁ : (V (wheelPrimes X))⁻¹ ≤ Real.log X := by
    have h₂ := hv.2
    rwa [← inv_mul_le_iff₀ hv.1, mul_one] at h₂
  have hp := hv.1
  have hd : 0 ≤ discarded X := by
    unfold discarded tail
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _),
    abs_div, abs_of_pos (pow_pos hp 2), div_eq_mul_inv, ← inv_pow, abs_of_pos hx]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity) (by positivity))
    (show 0 ≤ Real.log X ^ k by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end RiemannResearch.Analysis.CompositeMellinTransfer
