import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse lag-two reconstruction

Source: user-provided refinement of commit
541a944830d595694a35ce4fe0152ca1f4927a9f. Reuses signedExpansion and sparseError
from PrimeWordTowerMoments. The two linear terms pay for prime support;
the quadratic error retains its full candidate-start cardinality.
-/



set_option autoImplicit false

noncomputable section
open Finset
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling

theorem primeBit_sum_card (I : Finset ℕ) :
    (∑ n ∈ I, primeBit n) = ((I.filter Nat.Prime).card : ℝ) := by
  classical
  unfold primeBit
  rw [← Finset.sum_filter]
  simp

theorem primeBit_injective_mass (I J : Finset ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) (hIJ : ∀ n ∈ I, f n ∈ J) :
    (∑ n ∈ I, primeBit (f n)) ≤ ((J.filter Nat.Prime).card : ℝ) := by
  classical
  have hp (n : ℕ) : 0 ≤ primeBit n := by
    unfold primeBit
    split <;> norm_num
  have hs : I.image f ⊆ J := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact hIJ n hn
  calc
    _ = ∑ m ∈ I.image f, primeBit m := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hf hab
    _ ≤ ∑ m ∈ J, primeBit m :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hp m)
    _ = _ := primeBit_sum_card J

/-- After the existing signed expansion's linear terms are retained,
only the quadratic budget remains. -/
theorem pairMoment_quadratic_remainder (S : ℕ → ℝ) (I : Finset ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ n ∈ I, |S n - primeBit n| ≤ ε ∧
      |S (n + 2) - primeBit (n + 2)| ≤ ε) :
    |(pairMoment S I - (twinCount I : ℝ)) -
      (∑ n ∈ I, ((S n - primeBit n) * primeBit (n + 2) +
        primeBit n * (S (n + 2) - primeBit (n + 2))))| ≤
      (I.card : ℝ) * ε ^ 2 := by
  rw [signedExpansion, Finset.sum_add_distrib, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ I, |(S n - primeBit n) * (S (n + 2) - primeBit (n + 2))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ I, ε ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, pow_two]
      exact mul_le_mul (hS n hn).1 (hS n hn).2 (abs_nonneg _) hε
    _ = _ := by simp

/-- The filtered cardinal is exactly the number of primes at most X. -/
theorem sparse_pairMoment_error (S : ℕ → ℝ) (I : Finset ℕ) (X : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hI : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ X)
    (hS : ∀ n ∈ I, |S n - primeBit n| ≤ ε ∧
      |S (n + 2) - primeBit (n + 2)| ≤ ε) :
    |pairMoment S I - (twinCount I : ℝ)| ≤
      2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) * ε + (X : ℝ) * ε ^ 2 := by
  have h₁ : (∑ n ∈ I, primeBit n) ≤ (((Icc 2 X).filter Nat.Prime).card : ℝ) :=
    primeBit_injective_mass I (Icc 2 X) (fun n => n) (fun _ _ he => he) (fun n hn =>
      mem_Icc.mpr ⟨by have := (hI n hn).1; omega,
        (Nat.le_add_right n 2).trans (hI n hn).2⟩)
  have h₂ : (∑ n ∈ I, primeBit (n + 2)) ≤ (((Icc 2 X).filter Nat.Prime).card : ℝ) :=
    primeBit_injective_mass I (Icc 2 X) (fun n => n + 2)
      (fun _ _ he => Nat.add_right_cancel he) (fun n hn =>
        mem_Icc.mpr ⟨by omega, (hI n hn).2⟩)
  have hmass : (∑ n ∈ I, (primeBit n + primeBit (n + 2))) ≤
      2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) := by
    rw [Finset.sum_add_distrib]
    linarith
  have hcard : I.card ≤ X := by
    have hi : I ⊆ Ioc 0 X := by
      intro n hn
      obtain ⟨h₁, h₂⟩ := hI n hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hh := Finset.card_le_card hi
    simpa using hh
  have hcard' : (I.card : ℝ) ≤ (X : ℝ) := by exact_mod_cast hcard
  refine (sparseError S I hS).trans ?_
  calc
    _ ≤ ε * (2 * (((Icc 2 X).filter Nat.Prime).card : ℝ)) + (X : ℝ) * ε ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hmass hε)
        (mul_le_mul_of_nonneg_right hcard' (sq_nonneg ε))
    _ = _ := by ring

end RiemannResearch.Analysis.FMZBands




noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.FMZBands

theorem prime_interval_card (X : ℕ) :
    ((Icc 2 X).filter Nat.Prime).card = X.primeCounting := by
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]

/-- The real-cutoff Chebyshev theorem restricted to natural cutoffs. -/
theorem eventually_prime_count_upper (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      (X.primeCounting : ℝ) ≤ (Real.log 4 + η) * (X : ℝ) / Real.log X := by
  have hc := (tendsto_natCast_atTop_atTop :
    Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      (Chebyshev.eventually_primeCounting_le hη)
  filter_upwards [hc] with X hX
  simpa only [Nat.floor_natCast] using hX

/-- At height X squared, a numerator L gives a sparse linear budget L/log X. -/
theorem sparse_endpoint_budget {P A C L X : ℝ} (hX : 1 < X)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hP : P ≤ A * X / Real.log X) :
    2 * P * (C * L / X) + X * (C * L / X) ^ 2 ≤
      2 * A * C * L / Real.log X + C ^ 2 * L ^ 2 / X := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hmul := mul_le_mul_of_nonneg_right hP
    (show 0 ≤ 2 * (C * L / X) by positivity)
  have hstep : 2 * P * (C * L / X) ≤
      2 * (A * X / Real.log X) * (C * L / X) := by
    nlinarith only [hmul]
  refine (add_le_add hstep (le_refl (X * (C * L / X) ^ 2))).trans_eq ?_
  field_simp [hX0.ne', hlog.ne'] <;> ring

/-- The existing logarithmic numerator yields an absolute O(1) budget. -/
theorem eventually_sparse_endpoint_budget (C : ℝ) (hC : 0 ≤ C)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      2 * (X.primeCounting : ℝ) * (C * Real.log X / (X : ℝ)) +
        (X : ℝ) * (C * Real.log X / (X : ℝ)) ^ 2 ≤
      2 * (Real.log 4 + η) * C + C ^ 2 * (Real.log X) ^ 2 / (X : ℝ) := by
  filter_upwards [eventually_prime_count_upper η hη,
    eventually_ge_atTop (2 : ℕ)] with X hcount hX
  have hX' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX'
  have hh := sparse_endpoint_budget hX' hC hlog.le hcount
  have he : 2 * (Real.log 4 + η) * C * Real.log (X : ℝ) / Real.log (X : ℝ) =
      2 * (Real.log 4 + η) * C := by
    field_simp [hlog.ne']
  rw [he] at hh
  exact hh

end RiemannResearch.Analysis.FMZBands




noncomputable section
open Finset
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling

theorem mixed_sparse_pairMoment_error (S : ℕ → ℝ) (I : Finset ℕ)
    (M N : ℕ) (P ε₀ ε₁ : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hI : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ N)
    (hP₀ : (∑ n ∈ I, primeBit n) ≤ P)
    (hP₂ : (∑ n ∈ I, primeBit (n + 2)) ≤ P)
    (hrough : ∀ n ∈ I, |S n - primeBit n| ≤ ε₀ ∧
      |S (n + 2) - primeBit (n + 2)| ≤ ε₀)
    (hsharp : ∀ n ∈ I, M < n → |S n - primeBit n| ≤ ε₁ ∧
      |S (n + 2) - primeBit (n + 2)| ≤ ε₁) :
    |pairMoment S I - (twinCount I : ℝ)| ≤
      2 * (M : ℝ) * ε₀ + 2 * P * ε₁ + (N : ℝ) * ε₀ ^ 2 := by
  have hp (n : ℕ) : 0 ≤ primeBit n := by
    unfold primeBit
    split <;> norm_num
  have hp1 (n : ℕ) : primeBit n ≤ 1 :=
    (le_abs_self _).trans (primeBit_abs n)
  have hlin (n : ℕ) (ε : ℝ)
      (hn : |S n - primeBit n| ≤ ε ∧
        |S (n + 2) - primeBit (n + 2)| ≤ ε) :
      |(S n - primeBit n) * primeBit (n + 2) +
        primeBit n * (S (n + 2) - primeBit (n + 2))| ≤
        ε * (primeBit n + primeBit (n + 2)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp n), abs_of_nonneg (hp (n + 2))]
    refine (add_le_add (mul_le_mul_of_nonneg_right hn.1 (hp _))
      (mul_le_mul_of_nonneg_left hn.2 (hp _))).trans_eq ?_
    ring
  have hpoint (n : ℕ) (hn : n ∈ I) :
      |(S n - primeBit n) * primeBit (n + 2) +
        primeBit n * (S (n + 2) - primeBit (n + 2)) +
        (S n - primeBit n) * (S (n + 2) - primeBit (n + 2))| ≤
      (if n ≤ M then 2 * ε₀ else 0) +
        ε₁ * (primeBit n + primeBit (n + 2)) + ε₀ ^ 2 := by
    have hq : |(S n - primeBit n) * (S (n + 2) - primeBit (n + 2))| ≤ ε₀ ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hrough n hn).1 (hrough n hn).2 (abs_nonneg _) hε₀
    have hl : |(S n - primeBit n) * primeBit (n + 2) +
        primeBit n * (S (n + 2) - primeBit (n + 2))| ≤
        (if n ≤ M then 2 * ε₀ else 0) +
          ε₁ * (primeBit n + primeBit (n + 2)) := by
      by_cases hm : n ≤ M
      · rw [if_pos hm]
        have hbits : primeBit n + primeBit (n + 2) ≤ 2 := by
          linarith [hp1 n, hp1 (n + 2)]
        have hb := (hlin n ε₀ (hrough n hn)).trans
          (mul_le_mul_of_nonneg_left hbits hε₀)
        have hnonneg : 0 ≤ ε₁ * (primeBit n + primeBit (n + 2)) :=
          mul_nonneg hε₁ (add_nonneg (hp n) (hp (n + 2)))
        linarith
      · rw [if_neg hm, zero_add]
        exact hlin n ε₁ (hsharp n hn (Nat.lt_of_not_ge hm))
    exact (abs_add_le _ _).trans (add_le_add hl hq)
  have hlow : (((I.filter fun n => n ≤ M).card : ℕ) : ℝ) ≤ (M : ℝ) := by
    have hs : (I.filter fun n => n ≤ M) ⊆ Ioc 0 M := by
      intro n hn
      obtain ⟨hnI, hnM⟩ := Finset.mem_filter.mp hn
      exact mem_Ioc.mpr ⟨by have := (hI n hnI).1; omega, hnM⟩
    have hc : (I.filter fun n => n ≤ M).card ≤ M := by
      simpa using Finset.card_le_card hs
    exact_mod_cast hc
  have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
    have hs : I ⊆ Ioc 0 N := by
      intro n hn
      obtain ⟨hn0, hnN⟩ := hI n hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hc : I.card ≤ N := by simpa using Finset.card_le_card hs
    exact_mod_cast hc
  have hind : (∑ n ∈ I, if n ≤ M then 2 * ε₀ else 0) =
      ((I.filter fun n => n ≤ M).card : ℝ) * (2 * ε₀) := by
    rw [← Finset.sum_filter]
    simp
  rw [signedExpansion]
  calc
    _ ≤ ∑ n ∈ I, |(S n - primeBit n) * primeBit (n + 2) +
        primeBit n * (S (n + 2) - primeBit (n + 2)) +
        (S n - primeBit n) * (S (n + 2) - primeBit (n + 2))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ I, ((if n ≤ M then 2 * ε₀ else 0) +
        ε₁ * (primeBit n + primeBit (n + 2)) + ε₀ ^ 2) :=
      Finset.sum_le_sum hpoint
    _ = ((I.filter fun n => n ≤ M).card : ℝ) * (2 * ε₀) +
        ε₁ * ((∑ n ∈ I, primeBit n) + ∑ n ∈ I, primeBit (n + 2)) +
        (I.card : ℝ) * ε₀ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hind]
    _ ≤ (M : ℝ) * (2 * ε₀) + ε₁ * (P + P) + (N : ℝ) * ε₀ ^ 2 :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hlow (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hP₀ hP₂) hε₁))
        (mul_le_mul_of_nonneg_right hcard (sq_nonneg ε₀))
    _ = _ := by ring

end RiemannResearch.Analysis.FMZBands
