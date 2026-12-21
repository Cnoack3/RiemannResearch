import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Signed shifted prime correlations on arbitrary blocks

The shift d uses n=m-d, so both moving endpoints are exact for d ≤ P ≤ M.
The prime-only comparison uses the proper-power bound in
LogarithmicPrimePairSieve. No upper-sieve hypothesis is needed here.
See RH/FZSignedPrimeBlock.md for the asymptotic consequences and limits.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.SignedPrimeBlock
open LogarithmicPrimePairs

def row (P M d : ℕ) : ℝ :=
  ∑ n ∈ Ioc (P-d) (M-d), (Λ n - 1) * (Λ (n+d) - 1)

def linear (P M d : ℕ) : ℝ :=
  ∑ n ∈ Ioc (P-d) (M-d), (1 - Λ n - Λ (n+d))

def evenPair (P M d : ℕ) : ℝ :=
  if Even d then primeOnlyBlock (P-d) (M-d) d else 0

def signed (P M r : ℕ) := ∑ d ∈ Ioc 0 r, row P M d

def reduced (P M r : ℕ) := ∑ d ∈ Ioc 0 r, (evenPair P M d + linear P M d)

def cost (P M r : ℕ) : ℝ := (M - P : ℕ) * Real.log ((r : ℝ) + 1) / 2

theorem row_exact (P M d : ℕ) :
    row P M d = (∑ n ∈ Ioc (P-d) (M-d), Λ n * Λ (n+d)) + linear P M d := by
  unfold row linear
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

private theorem bound {n M : ℕ} (hm : 1 ≤ M) (hn : n ≤ M) :
    Λ n ≤ Real.log M := by
  by_cases hz : n = 0
  · rw [hz]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (by
      simpa using Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by positivity) (by exact_mod_cast hn))

private theorem odd_exception {M d : ℕ} (hd : 0 < d) (h : ¬ Even d)
    (hm : d ≤ M) (P : ℕ) :
    primeOnlyBlock (P-d) (M-d) d ≤ Real.log M ^ 2 := by
  have hM : 1 ≤ M := by omega
  unfold primeOnlyBlock
  apply le_trans (b := ∑ n ∈ Ioc (P-d) (M-d),
      if n = 2 then Real.log M ^ 2 else 0)
  · apply sum_le_sum
    intro n hn
    by_cases hp : n.Prime ∧ (n+d).Prime
    · have h2 : n = 2 := by
        have hn2 := hp.1.two_le
        have hodd := Nat.not_even_iff_odd.mp h
        rcases hp.1.eq_two_or_odd with he|ha
        · exact he
        rcases hp.2.eq_two_or_odd with he|hb
        · omega
        obtain ⟨c,hc⟩ := hodd
        omega
      rw [if_pos hp,if_pos h2,sq]
      have hu := (mem_Ioc.mp hn).2
      exact mul_le_mul (bound hM (by omega)) (bound hM (by omega))
        ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_nonneg (by exact_mod_cast hM))
    · rw [if_neg hp]
      split <;> positivity
  · rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity

theorem reduction :
    ∃ C > (0 : ℝ), ∀ P M r : ℕ, 1 ≤ M → r ≤ P → P ≤ M →
      0 ≤ signed P M r - reduced P M r ∧
      signed P M r - reduced P M r ≤
        r * (2 * Real.log M * (C * Real.sqrt M) + Real.log M ^ 2) := by
  obtain ⟨c,hψ⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max 1 c
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro P M r hm hr hp
  have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hm)
  have hs := (hψ (M : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.sqrt_nonneg _))
  have aux (d : ℕ) (hd : d ∈ Ioc 0 r) :
      0 ≤ row P M d - (evenPair P M d + linear P M d) ∧
      row P M d - (evenPair P M d + linear P M d) ≤
        2 * Real.log M * (C * Real.sqrt M) + Real.log M ^ 2 := by
    obtain ⟨hd0,hd1⟩ := mem_Ioc.mp hd
    have hh := pairBlock_sub_primeOnly_bound (a := P-d) (b := M-d) (h := d)
      (Y := M) (K := Real.log M) (by rw [Nat.floor_natCast]; omega) hl
      (fun n hn => bound hm (by omega))
    have hh' := hh.2.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [row_exact,evenPair]
    split
    · constructor <;> linarith [hh.1,sq_nonneg (Real.log M)]
    · rename_i ho
      have h0 : 0 ≤ primeOnlyBlock (P-d) (M-d) d := by
        unfold primeOnlyBlock
        apply sum_nonneg
        intro n _
        split
        · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      constructor <;> linarith [hh.1,odd_exception hd0 ho (by omega : d ≤ M) P]
  unfold signed reduced
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun d hd => (aux d hd).1),?_⟩
  simpa [sum_const,nsmul_eq_mul,mul_add] using sum_le_sum (fun d hd => (aux d hd).2)

theorem linear_le {P M d : ℕ} (hp : P ≤ M) (hd : d ≤ P) :
    linear P M d ≤ ((M - P : ℕ) : ℝ) := by
  have h := sum_le_sum (s := Ioc (P-d) (M-d)) (fun n _ =>
    show (1:ℝ) - Λ n - Λ (n+d) ≤ 1 by
      linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n),
        ArithmeticFunction.vonMangoldt_nonneg (n := n+d)])
  simpa [linear,Nat.card_Ioc, show M-d-(P-d) = M - P by omega] using h

theorem one_shift :
    ∃ C > (0 : ℝ), ∀ P M : ℕ, 1 ≤ P → P ≤ M →
      signed P M 1 + cost P M 1 ≤
        2 * (M : ℝ) + 2 * Real.log M * (C * Real.sqrt M) + Real.log M ^ 2 := by
  obtain ⟨C,hC,h⟩ := reduction
  refine ⟨C,hC,?_⟩
  intro P M hp hm
  have he := (h P M 1 (by omega) hp hm).2
  have hr : reduced P M 1 = linear P M 1 := by
    norm_num [reduced,evenPair,show Ioc 0 1 = ({1} : Finset ℕ) by
      ext i; simp]
  rw [hr,Nat.cast_one,one_mul] at he
  have hu : ((M - P : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M P
  have hc : cost P M 1 ≤ ((M - P : ℕ) : ℝ) := by
    unfold cost
    rw [Nat.cast_one]
    have hl := Real.log_le_self (by norm_num : (0:ℝ) ≤ 1+1)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hl.trans (by norm_num)) (by positivity)
  linarith [linear_le hm hp]

/-- An O(M) remainder for short blocks, with no restriction on the shift
exponent. The constant is uniform in all three endpoints. -/
theorem short_block {P M r : ℕ} (hm : 1 ≤ M) (hp : P ≤ M) (hr : r ≤ P)
    (hsize : (r : ℝ) * ((M - P : ℕ) : ℝ) * (1 + Real.log M) ^ 2 ≤ M) :
    signed P M r + cost P M r ≤ 2 * (M : ℝ) := by
  have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hm)
  have hh (d : ℕ) (hd : d ∈ Ioc 0 r) :
      row P M d ≤ ((M - P : ℕ) : ℝ) * (1 + Real.log M) ^ 2 := by
    have h1 := (mem_Ioc.mp hd).2
    unfold row
    have h2 (n : ℕ) (hn : n ∈ Ioc (P-d) (M-d)) :
        (Λ n - 1) * (Λ (n+d) - 1) ≤ (1 + Real.log M) ^ 2 := by
      have hu := (mem_Ioc.mp hn).2
      have ha (k : ℕ) (hk : k ≤ M) : |Λ k - 1| ≤ 1 + Real.log M := by
        rw [abs_le]
        constructor <;> linarith [bound hm hk,ArithmeticFunction.vonMangoldt_nonneg (n := k)]
      apply le_trans (le_abs_self _)
      rw [abs_mul,sq]
      exact mul_le_mul (ha n (by omega)) (ha (n+d) (by omega)) (abs_nonneg _) (by positivity)
    simpa [Nat.card_Ioc,show M-d-(P-d) = M - P by omega,nsmul_eq_mul] using sum_le_sum h2
  have h3 : signed P M r ≤ (r : ℝ) * ((M - P : ℕ) : ℝ) * (1 + Real.log M) ^ 2 := by
    simpa [signed,Nat.card_Ioc,nsmul_eq_mul,mul_assoc] using sum_le_sum hh
  have hc : cost P M r ≤ (r : ℝ) * ((M - P : ℕ) : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (r : ℝ) + 1 by positivity)
    unfold cost
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (M - P))]
  have hs : (1 : ℝ) ≤ (1 + Real.log M) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (r : ℝ) * ((M - P : ℕ) : ℝ) by positivity)]

/-- Sampling a moving sum at separated sites. The windows need only
be disjoint on the selected sites. The energy is over the full domain. -/
theorem sample_bound (S D : Finset ℕ) (W : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (U : ℕ) (hu : 0 < U) (E : ℝ)
    (hw : ∀ n ∈ S, (W n).card = U)
    (hs : ∀ n ∈ S, W n ⊆ D)
    (hd : (S : Set ℕ).PairwiseDisjoint W)
    (hf : ∀ n ∈ S, ∀ m ∈ W n, |f n| ≤ |f m| + E) :
    (∑ n ∈ S, |f n|) ≤ S.card * E +
      Real.sqrt ((S.card : ℝ) * (∑ m ∈ D, f m ^ 2) / U) := by
  let g := fun n => max (|f n| - E) 0
  have he (n : ℕ) (hn : n ∈ S) :
      (U : ℝ) * g n ^ 2 ≤ ∑ m ∈ W n, f m ^ 2 := by
    have h (m : ℕ) (hm : m ∈ W n) : g n ^ 2 ≤ f m ^ 2 := by
      have h1 : g n ≤ |f m| := max_le (by linarith [hf n hn m hm]) (abs_nonneg _)
      simpa using pow_le_pow_left₀ (le_max_right (|f n| - E) 0) h1 2
    simpa [hw n hn,nsmul_eq_mul] using sum_le_sum h
  have ht := sum_le_sum he
  rw [← mul_sum,← sum_biUnion hd] at ht
  have hsub : S.biUnion W ⊆ D := by
    intro m hm
    obtain ⟨n,hn,hmem⟩ := mem_biUnion.mp hm
    exact hs n hn hmem
  have ht' := ht.trans (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => sq_nonneg _))
  have hsq : (∑ n ∈ S, g n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, g n ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
  have hle : (∑ n ∈ S, g n) ^ 2 ≤ (S.card : ℝ) * (∑ m ∈ D, f m ^ 2) / U := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < U)]
    linarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) U),
      mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) S.card)]
  have hsum := sum_le_sum (s := S) (fun n _ =>
    show |f n| ≤ E + g n by unfold g; linarith [le_max_left (|f n| - E) 0])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add_right (Real.le_sqrt_of_sq_le hle) _)

end RiemannResearch.Analysis.SignedPrimeBlock
