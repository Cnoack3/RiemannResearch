import RiemannResearch.Analysis.MellinLocalFactors
import RiemannResearch.Analysis.MellinTruncation
import RiemannResearch.Analysis.MellinWheel

/-!
# The conditional wheel density for the two mixed comparisons

The shifted prime lies in a reduced class only for odd wheel divisors.
Each kept odd subset contributes its inclusion-exclusion sign divided
by the totient of its product. The absolute error is bounded by the
same divisor tail as in the physical truncation.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open RiemannResearch.Analysis.MellinLocalFactors

def mixedWeight (A : Finset ℕ) : ℝ := ∏ p ∈ A, (-1 : ℝ) / (p - (1 : ℝ))

def mixedWheel (X : ℕ) : ℝ :=
  ∑ A ∈ ((wheelPrimes X).erase 2).powerset.filter (fun A : Finset ℕ =>
    (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)), mixedWeight A

theorem mixedWeight_totient (A : Finset ℕ) (hp : ∀ p ∈ A, Nat.Prime p) :
    mixedWeight A = (-1 : ℝ) ^ A.card / Nat.totient (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => simp [mixedWeight]
  | @insert p T hn ih =>
    have pp := hp p (mem_insert_self _ _)
    have rest : ∀ q ∈ T, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have cp : p.Coprime (∏ q ∈ T, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes pp (rest q hq)).mpr (by rintro rfl; contradiction)
    unfold mixedWeight at ih ⊢
    rw [prod_insert hn, ih rest, prod_insert hn, Nat.totient_mul cp, Nat.totient_prime pp,
      Nat.cast_mul, Nat.cast_sub pp.one_le, Nat.cast_one, card_insert_of_notMem hn,
      pow_succ', div_mul_div_comm]

theorem mixed_full (P : Finset ℕ) :
    ∑ A ∈ (P.erase 2).powerset, mixedWeight A = V₁ P := by
  unfold V₁ mixedWeight
  rw [← prod_one_add (f := fun p : ℕ => (-1 : ℝ) / (p - (1 : ℝ)))]
  simp only [conditional, neg_div, sub_eq_add_neg]

theorem mixed_split (X : ℕ) :
    mixedWheel X + (∑ A ∈ ((wheelPrimes X).erase 2).powerset.filter (fun A : Finset ℕ =>
      ¬ (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)), mixedWeight A) =
      V₁ (wheelPrimes X) :=
  (sum_filter_add_sum_filter_not ((wheelPrimes X).erase 2).powerset (fun A : Finset ℕ =>
    (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)) mixedWeight).trans (mixed_full _)

theorem mixed_tail (X : ℕ) :
    |mixedWheel X - V₁ (wheelPrimes X)| ≤ discarded X := by
  let P := (wheelPrimes X).erase 2
  let keep := fun A : Finset ℕ => (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)
  let D := P.powerset.filter (fun A => ¬ keep A)
  have h : mixedWheel X + ∑ A ∈ D, mixedWeight A = V₁ (wheelPrimes X) :=
    mixed_split X
  have sub : D ⊆ omitted X := by
    intro A hA
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ h =>
      (mem_erase.mp (mem_powerset.mp h₁ h)).2), lt_of_not_ge h₂⟩
  rw [← h, ← sub_sub, sub_self, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ A ∈ D, ∏ p ∈ A, (2 : ℝ) / p := by
      refine sum_le_sum fun A hA => ?_
      unfold mixedWeight
      rw [Finset.abs_prod]
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro p hp
      have hh : p ∈ (wheelPrimes X).erase 2 := mem_powerset.mp (mem_filter.mp hA).1 hp
      have hp3 : 3 ≤ (p : ℝ) := by
        exact_mod_cast odd_ge_three (fun _ h => (mem_filter.mp h).2.1) hh
      have hp0 : 0 < (p : ℝ) - 1 := by linarith
      rw [abs_div, abs_neg, abs_one, abs_of_pos hp0, div_le_div_iff₀ hp0 (by linarith)]
      linarith
    _ ≤ discarded X := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      prod_nonneg fun _ _ => by positivity

theorem wheel_density_eq (X : ℕ) :
    (Nat.totient (wheel X (zetaCut X)) : ℝ) / wheel X (zetaCut X) = V (wheelPrimes X) := by
  let W := wheel X (zetaCut X)
  have hW : 0 < W := by
    change 0 < ∏ p ∈ wheelPrimes X, p
    exact prod_pos (fun p h => (mem_filter.mp h).2.1.pos)
  have he : W.primeFactors = wheelPrimes X :=
    Nat.primeFactors_prod (s := wheelPrimes X) (fun p h => (mem_filter.mp h).2.1)
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  push_cast at h
  change (Nat.totient W : ℝ) / W = _
  rw [h, mul_div_cancel_left₀ _ (by positivity), he]
  simp only [V, single, one_div]

theorem wheel_V_lower : ∀ᶠ X : ℕ in atTop,
    0 < V (wheelPrimes X) ∧ 1 ≤ V (wheelPrimes X) * Real.log X := by
  filter_upwards [wheel_lower] with X hX
  rwa [← wheel_density_eq]

theorem mixedWheel_rapid : Rapid fun X =>
    mixedWheel X / V (wheelPrimes X) - V₁ (wheelPrimes X) / V (wheelPrimes X) := by
  intro a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (discarded_rapid (a+1))
  filter_upwards [wheel_V_lower] with X hX
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), ← sub_div,
    abs_div, abs_of_pos hX.1, pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh : 1 ≤ V (wheelPrimes X) * |Real.log X| :=
    hX.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hX.1.le)
  rw [div_le_iff₀ hX.1]
  refine (mixed_tail X).trans ?_
  have h0 := discarded_nonneg X
  exact (le_mul_of_one_le_left h0 hh).trans_eq (by ring)

theorem mixedWheel_normalized {C : ℝ}
    (h : Rapid fun X => V₁ (wheelPrimes X) / V (wheelPrimes X) - C) :
    Rapid fun X => mixedWheel X / V (wheelPrimes X) - C := by
  intro a
  have ht := (mixedWheel_rapid a).add (h a)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with X
  ring

end RiemannResearch.Analysis.CompositeMellinTransfer
