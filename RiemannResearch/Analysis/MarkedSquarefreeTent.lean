import Lean.Util.CollectAxioms
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Two distinguished factors in a squarefree divisor sum

Finite identities for Mixed Research TP-01, paper-2667. Subsets index divisors
of a squarefree integer. Marking one factor on each side retains the original
signed summand. The analytic estimate for the weighted mass is a separate input.
-/

namespace RiemannResearch.Analysis.MarkedSquarefreeTent

theorem marked_tent_product {ι : Type*} (s t : Finset ι) (a : ι → ℝ) :
    min (∑ i ∈ s, a i) (∑ j ∈ t, a j) * max (∑ i ∈ s, a i) (∑ j ∈ t, a j) =
      ∑ i ∈ s, ∑ j ∈ t, a i * a j := by
  rcases le_total (∑ i ∈ s, a i) (∑ j ∈ t, a j) with h | h
  · rw [min_eq_left h, max_eq_right h]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  · rw [min_eq_right h, max_eq_left h, mul_comm]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Removing the inside mark identifies the admissible subsets with all
subsets of the remaining labels. -/
theorem marked_powerset_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {q r : ι} (hq : q ∈ s) (hqr : q ≠ r) (f : Finset ι → ℝ) :
    (∑ t ∈ s.powerset.filter (fun t => q ∈ t ∧ r ∉ t), f t) =
      ∑ d ∈ ((s.erase q).erase r).powerset, f (insert q d) := by
  refine Finset.sum_bij (fun t _ => t.erase q) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hs, _, hr⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨hne, hxt⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hr (he ▸ hxt),
      Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mp hs hxt⟩⟩
  · intro t ht u hu he
    have htq := (Finset.mem_filter.mp ht).2.1
    have huq := (Finset.mem_filter.mp hu).2.1
    simpa only [Finset.insert_erase htq, Finset.insert_erase huq] using
      congrArg (fun v : Finset ι => insert q v) he
  · intro d hd
    have hsub := Finset.mem_powerset.mp hd
    have hqd : q ∉ d := fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
    have hrd : r ∉ d := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert q d, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.mem_insert_self _ _, ?_⟩, Finset.erase_insert hqd⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h.symm ▸ hq
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).2
    · intro h
      exact (Finset.mem_insert.mp h).elim (Ne.symm hqr) hrd
  · intro t ht
    rw [Finset.insert_erase (Finset.mem_filter.mp ht).2.1]

theorem marked_powerset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → Finset ι → ℝ) :
    (∑ t ∈ s.powerset, ∑ q ∈ t, ∑ r ∈ s \ t, f q r t) =
      ∑ q ∈ s, ∑ r ∈ s.erase q, ∑ d ∈ ((s.erase q).erase r).powerset,
        f q r (insert q d) := by
  calc
    _ = ∑ t ∈ s.powerset, ∑ q ∈ s, ∑ r ∈ s.erase q,
        if q ∈ t ∧ r ∉ t then f q r t else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hsub := Finset.mem_powerset.mp ht
      have he : s.filter (fun q => q ∈ t) = t := by
        ext q
        exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      have hrew (g : ι → ℝ) : (∑ q ∈ t, g q) = ∑ q ∈ s, if q ∈ t then g q else 0 := by
        rw [← Finset.sum_filter, he]
      rw [hrew]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ t
      · have hr : (s.erase q).filter (fun r => r ∉ t) = s \ t := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e.symm ▸ hq), h.1⟩, h.2⟩⟩
        simp only [hq, if_true, true_and, ← Finset.sum_filter, hr]
      · simp [hq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_filter]
      exact marked_powerset_erase s hq (Ne.symm (Finset.mem_erase.mp hr).1) (f q r)

/-- Marking expands the original tent with arbitrary signed coefficients.
The two endpoint subsets have zero contribution. -/
theorem marked_tent_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (c : Finset ι → ℝ)
    (h : ∀ t ∈ s.powerset, max (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) ≠ 0) :
    (∑ t ∈ s.powerset, c t * min (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i)) =
      ∑ q ∈ s, ∑ r ∈ s.erase q, ∑ d ∈ ((s.erase q).erase r).powerset,
        c (insert q d) * (a q * a r /
          max (∑ i ∈ insert q d, a i) (∑ i ∈ s \ insert q d, a i)) := by
  rw [← marked_powerset_sum s (fun q r t => c t *
    (a q * a r / max (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  conv_rhs =>
    arg 2
    ext q
    rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← marked_tent_product,
    mul_div_cancel_right₀ _ (h t ht)]

/-- Weighted absolute control gives both signs of the omitted mass together. -/
theorem tent_tail_mass {ι : Type*} (s : Finset ι) (k : ι → ℕ) (w : ι → ℝ)
    (K : ℕ) {R C : ℝ} (hR : 1 ≤ R)
    (h : (∑ i ∈ s, R ^ k i * |w i|) ≤ C) :
    R ^ (K+1) * (∑ i ∈ s.filter (fun i => K < k i), |w i|) ≤ C := by
  rw [Finset.mul_sum]
  refine le_trans ?_ h
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : K < k i
  · rw [if_pos hi]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hi) (abs_nonneg _)
  · rw [if_neg hi]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (abs_nonneg _)

/- Source: Mixed Research Program, paper-294. Exact signed partial binomial remainder at the rough cutoff. -/
theorem marked_partial_binomial_sum (L M : ℕ) :
    (∑ m ∈ Finset.range (M+1), (-1:ℤ)^m * ((L+1).choose m : ℤ)) =
      (-1:ℤ)^M * (L.choose M : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem marked_partial_binomial_remainder (l M : ℕ) (hM : 0 < M) :
    |(if l = 0 then (1:ℤ) else 0) -
      ∑ m ∈ Finset.range M, (-1:ℤ)^m * (l.choose m : ℤ)| ≤ (l.choose M : ℤ) := by
  cases M with
  | zero => omega
  | succ M =>
    cases l with
    | zero =>
      have h (j : ℕ) : Nat.choose 0 (j+1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [Finset.sum_range_succ']
      simp [h]
    | succ L =>
      rw [if_neg (Nat.succ_ne_zero L), zero_sub, abs_neg,
        marked_partial_binomial_sum L M, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (by exact Int.natCast_nonneg _),
        Nat.choose_succ_succ, Nat.cast_add]
      omega

#print axioms marked_partial_binomial_sum
#print axioms marked_partial_binomial_remainder

run_cmd do
  for decl in [``marked_partial_binomial_sum,
      ``marked_partial_binomial_remainder] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

/- Source:Mixed Research Program, paper-330. Removing a marked prime even when it also divides the cofactor. -/
theorem marked_square_support (q m : ℕ) (hq : q.Prime) (hm : m ≠ 0) :
    (q^2*m).primeFactors.erase q = m.primeFactors.erase q := by
  have hn : q^2*m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq.ne_zero) hm
  ext p
  simp only [Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hne, hp, hd, _⟩
    refine ⟨hne, hp, ?_, hm⟩
    rcases hp.dvd_mul.mp hd with hd | hd
    · have hh := hp.dvd_of_dvd_pow hd
      have he := (Nat.dvd_prime hq).mp hh
      exact (he.elim hp.ne_one hne).elim
    · exact hd
  · rintro ⟨hne, hp, hd, _⟩
    exact ⟨hne, hp, dvd_mul_of_dvd_right hd _, hn⟩

theorem split_marked_square {R : Type*} [CommMonoid R]
    (q m : ℕ) (hq : q.Prime) (hm : m ≠ 0) (z : ℕ → R) :
    (∏ p ∈ (q^2*m).primeFactors, z p) =
      z q * ∏ p ∈ m.primeFactors.erase q, z p := by
  have hn : q^2*m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq.ne_zero) hm
  have hmem : q ∈ (q^2*m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _, hn⟩
  rw [← Finset.mul_prod_erase _ z hmem, marked_square_support q m hq hm]

#print axioms marked_square_support
#print axioms split_marked_square
run_cmd do
  for decl in [``marked_square_support,
      ``split_marked_square] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.MarkedSquarefreeTent

namespace RiemannResearch.Analysis.MarkedSquarefreeTent
/- Mixed Research Program, paper-390. -/
theorem small_prime_deletion {η t A : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) (ha : t ≤ A) :
    min 2 (η*t) ≤ η * max 1 (A/2) * min 2 t := by
  refine (min_le_right (2 : ℝ) (η*t)).trans ?_
  rcases le_total t 2 with h | h
  · rw [min_eq_right h]
    apply mul_le_mul_of_nonneg_right _ ht
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (A/2)) hη
  · rw [min_eq_left h, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hη
    linarith only [ha, le_max_right (1 : ℝ) (A/2)]

theorem small_prime_deletion_row {η t A B R : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t)
    (ha : t ≤ A) (hB : 0 ≤ B) (hBR : B ≤ R) :
    min 2 (η*t) * B ≤ η * max 1 (A/2) * (min 2 t * R) := by
  rw [← mul_assoc (η * max 1 (A/2))]
  exact mul_le_mul (small_prime_deletion hη ht ha) hBR hB
    (mul_nonneg (mul_nonneg hη (le_trans zero_le_one (le_max_left _ _)))
      (le_min (by linarith) ht))
end RiemannResearch.Analysis.MarkedSquarefreeTent

#print axioms RiemannResearch.Analysis.MarkedSquarefreeTent.small_prime_deletion
#print axioms RiemannResearch.Analysis.MarkedSquarefreeTent.small_prime_deletion_row
run_cmd do
  for decl in [``RiemannResearch.Analysis.MarkedSquarefreeTent.small_prime_deletion,
      ``RiemannResearch.Analysis.MarkedSquarefreeTent.small_prime_deletion_row] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

namespace RiemannResearch.Analysis.MarkedSquarefreeTent
/- Mixed Research Program, paper-686. -/
theorem three_log_parts (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z ≤ 1) : 27*x*y*z ≤ 1 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) hz
  have h₂ := mul_nonneg (sq_nonneg (x+y)) (sub_nonneg.mpr hs)
  have h₃ := mul_nonneg (sq_nonneg (x+y-2/3)) (show 0 ≤ x+y+1/3 by linarith)
  nlinarith only [h₁, h₂, h₃]
end RiemannResearch.Analysis.MarkedSquarefreeTent

#print axioms RiemannResearch.Analysis.MarkedSquarefreeTent.three_log_parts
run_cmd do
  for decl in [``RiemannResearch.Analysis.MarkedSquarefreeTent.three_log_parts] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
