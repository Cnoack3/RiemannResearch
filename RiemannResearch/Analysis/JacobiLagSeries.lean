import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.RH.ParetoPacketGreenGram
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# The signed lag-two series

The series in JacobiFixedCapture.md is absolutely convergent. Its Euler factors
include the factor two at the even prime. The proof uses the divisor definition
of the Ramanujan sum, the squarefree support of Möbius, and Mathlib's Euler product.
-/
noncomputable section
open Finset ArithmeticFunction RiemannResearch.RH.Pareto
namespace RiemannResearch.Analysis.JacobiGap

private def dividesTwo : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ 2 then (d : ℝ) else 0, by simp⟩

private theorem dividesTwo_mult : dividesTwo.IsMultiplicative := by
  refine ⟨by simp [dividesTwo], ?_⟩
  intro m n h
  change (if m*n ∣ 2 then ((m*n : ℕ) : ℝ) else 0) =
    (if m ∣ 2 then (m : ℝ) else 0) * (if n ∣ 2 then (n : ℝ) else 0)
  have hd : m*n ∣ 2 ↔ m ∣ 2 ∧ n ∣ 2 :=
    ⟨fun hmn => ⟨dvd_trans (dvd_mul_right m n) hmn, dvd_trans (dvd_mul_left n m) hmn⟩,
      fun hmn => h.mul_dvd_of_dvd_of_dvd hmn.1 hmn.2⟩
  by_cases hm : m ∣ 2 <;> by_cases hn : n ∣ 2 <;> simp [hd, hm, hn]

private theorem lag_convolution (q : ℕ) :
    ((moebius : ArithmeticFunction ℝ) * dividesTwo) q = ramanujanSum q 2 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
    (fun x y => (moebius : ArithmeticFunction ℝ) x * dividesTwo y)]
  rfl

private theorem lag_zero : lagCoefficient 0 = 0 := by simp [lagCoefficient]

private def lagAF : ArithmeticFunction ℝ := ⟨lagCoefficient, lag_zero⟩

private theorem lag_mult : lagAF.IsMultiplicative := by
  have hc := (isMultiplicative_moebius.intCast (R := ℝ)).mul dividesTwo_mult
  constructor
  · change lagCoefficient 1 = 1
    rw [lagCoefficient, ← lag_convolution, hc.map_one]
    simp
  · intro m n h
    change lagCoefficient (m*n) = lagCoefficient m * lagCoefficient n
    simp only [lagCoefficient, ← lag_convolution, hc.map_mul_of_coprime h,
      isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h,
      Nat.cast_mul, Int.cast_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem prime_majorant {p : ℕ} (hp : p.Prime) :
    ‖lagCoefficient p‖ ≤ 4 * (1 / (p : ℝ)^2) := by
  rw [lagCoefficient_prime hp]
  by_cases he : p = 2
  · subst p
    norm_num
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  rw [if_neg he, norm_div, norm_neg, norm_one, Real.norm_of_nonneg (sq_nonneg _),
    ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*(p : ℝ)-2 by linarith)]

theorem lag_summable_norm : Summable (fun n => ‖lagCoefficient n‖) := by
  classical
  let b := fun n : ℕ => 4 * (1 / (n : ℝ)^2)
  have hb : Summable b :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
  refine summable_of_sum_le (c := Real.exp (∑' n, b n))
    (fun _ => norm_nonneg _) (fun s => ?_)
  let t := s.filter Squarefree
  let P := t.biUnion Nat.primeFactors
  have ht (n : ℕ) (hn : n ∈ t) : Squarefree n := (mem_filter.mp hn).2
  have hinj : Set.InjOn Nat.primeFactors (↑t : Set ℕ) := by
    intro m hm n hn h
    have hh := congrArg (fun v : Finset ℕ => ∏ p ∈ v, p) h
    rwa [Nat.prod_primeFactors_of_squarefree (ht m hm),
      Nat.prod_primeFactors_of_squarefree (ht n hn)] at hh
  have hsub : t.image Nat.primeFactors ⊆ P.powerset := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (fun p hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  calc
    _ = ∑ n ∈ t, ‖lagCoefficient n‖ := by
      symm
      refine sum_subset (filter_subset _ _) (fun n hn hnt => ?_)
      have hns : ¬ Squarefree n := fun h => hnt (mem_filter.mpr ⟨hn,h⟩)
      simp [lagCoefficient, moebius_eq_zero_of_not_squarefree hns]
    _ = ∑ v ∈ t.image Nat.primeFactors, ∏ p ∈ v, ‖lagCoefficient p‖ := by
      rw [sum_image hinj]
      refine sum_congr rfl fun n hn => ?_
      rw [← norm_prod]
      exact congrArg norm (lag_mult.prod_primeFactors (ht n hn)).symm
    _ ≤ ∑ v ∈ P.powerset, ∏ p ∈ v, ‖lagCoefficient p‖ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ p ∈ P, (1 + ‖lagCoefficient p‖) := (prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (b p) := by
      refine prod_le_prod (fun _ _ => by positivity) ?_
      intro p hp
      obtain ⟨n, _, hpn⟩ := mem_biUnion.mp hp
      have h : ‖lagCoefficient p‖ ≤ b p := prime_majorant (Nat.mem_primeFactors.mp hpn).1
      linarith [Real.add_one_le_exp (b p)]
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hb.sum_le_tsum P (fun _ _ => by unfold b; positivity))

/-- Euler product including the even factor at 2. -/
def lagSeries : ℝ :=
  ∏' p : Nat.Primes, if p.val = 2 then (2 : ℝ) else 1 - 1 / ((p.val : ℝ)-1)^2

private theorem local_factor (p : Nat.Primes) :
    (∑' e : ℕ, lagCoefficient (p.val ^ e)) =
      if p.val = 2 then (2 : ℝ) else 1 - 1 / ((p.val : ℝ)-1)^2 := by
  have h1 : lagCoefficient 1 = 1 := lag_mult.map_one
  have ht : ∀ e ∉ range 2, lagCoefficient (p.val ^ e) = 0 := by
    intro e he
    have h : 2 ≤ e := not_lt.mp (mt mem_range.mpr he)
    rw [lagCoefficient, moebius_apply_prime_pow p.property (by omega), if_neg (by omega)]
    simp
  rw [tsum_eq_sum ht, sum_range_succ, sum_range_one, pow_zero, pow_one, h1,
    lagCoefficient_prime p.property]
  split <;> ring

theorem lag_hasSum_real : HasSum lagCoefficient lagSeries := by
  have h := EulerProduct.eulerProduct_hasProd (f := lagCoefficient)
    lag_mult.map_one lag_mult.map_mul_of_coprime lag_summable_norm lag_zero
  have he : lagSeries = ∑' q, lagCoefficient q := by
    unfold lagSeries
    simp_rw [← local_factor]
    exact h.tprod_eq
  rw [he]
  exact lag_summable_norm.of_norm.hasSum

theorem lag_hasSum : HasSum (fun q => (lagCoefficient q : ℂ)) (lagSeries : ℂ) := by
  exact Complex.ofRealCLM.hasSum lag_hasSum_real

theorem lagSeries_pos : 0 < lagSeries := by
  have hp (p : Nat.Primes) : 0 < 1 + lagCoefficient p.val := by
    rw [lagCoefficient_prime p.property]
    by_cases h : p.val = 2
    · rw [if_pos h]
      norm_num
    rw [if_neg h, neg_div, ← sub_eq_add_neg, sub_pos]
    have h₁ : 3 ≤ p.val := by
      have := p.property.two_le
      omega
    have h₂ : (3 : ℝ) ≤ p.val := by exact_mod_cast h₁
    have h₃ : 1 < ((p.val : ℝ) - 1)^2 := by nlinarith
    exact (div_lt_one (by linarith)).mpr h₃
  have hs : Summable (fun p : Nat.Primes => lagCoefficient p.val) :=
    lag_summable_norm.of_norm.comp_injective Subtype.val_injective
  have he : lagSeries = ∏' p : Nat.Primes, (1 + lagCoefficient p.val) := by
    unfold lagSeries
    refine tprod_congr (fun p => ?_)
    rw [lagCoefficient_prime p.property]
    split <;> ring
  rw [he, ← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs)]
  exact Real.exp_pos _

run_cmd do
  for decl in [``lag_summable_norm, ``lag_hasSum_real, ``lag_hasSum, ``lagSeries_pos] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
