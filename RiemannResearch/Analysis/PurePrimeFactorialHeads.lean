/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteFactorialGrowth
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pure-prime finite factorial heads

At each integer real center s, each interior radius r<s−1/2 controls the
contribution of every higher prime power, uniformly in the derivative order
and the cutoff. Indeed the normalized exponential-series term is bounded by
n^r and the Euler sum over n=p^(j+2) converges at s−r>1/2.
Thus the tangent-disk coefficient inequality can be tested using primes alone.
-/

noncomputable section
open scoped ArithmeticFunction NNReal ENNReal BigOperators
namespace RiemannResearch.Analysis.PurePrimeFactorialHeads

open FactorialPrimeMomentTail FiniteFactorialGrowth

/-- Only first powers of prime numbers enter this finite coefficient. -/
def pureCoefficient (s k X : ℕ) : ℝ :=
  1/((s:ℝ)-1)^(k+1) - ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime, term s k p

theorem pureCoefficient_eq_prime_logs (s k X : ℕ) :
    pureCoefficient s k X = 1/((s:ℝ)-1)^(k+1) -
      ∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
        (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^s := by
  unfold pureCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [term,ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2,pow_succ']

def nonprimeWeight (u : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then 0 else (Λ n : ℝ)*(n:ℝ)^(-u)

theorem nonprimeWeight_nonneg (u : ℝ) (n : ℕ) : 0 ≤ nonprimeWeight u n := by
  unfold nonprimeWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private def index (pj : Nat.Primes × ℕ) : ℕ := (pj.1:ℕ)^(pj.2+2)

private theorem index_injective : Function.Injective index := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hh := p.property.pow_inj' q.property (by omega : i+2 ≠ 0) (by omega : j+2 ≠ 0) h
  exact Prod.ext (Subtype.ext hh.1) (by omega)

private theorem weight_eq_zero_outside (u : ℝ) (n : ℕ) (hn : n ∉ Set.range index) :
    nonprimeWeight u n = 0 := by
  by_cases hp : n.Prime
  · simp [nonprimeWeight,hp]
  · have hn' : ¬IsPrimePow n := by
      intro h
      obtain ⟨p,e,hp',he,hpe⟩ := (isPrimePow_nat_iff n).mp h
      have hne : e ≠ 1 := by
        rintro rfl
        rw [pow_one] at hpe
        exact hp (hpe ▸ hp')
      have hex : e-2+2 = e := by omega
      apply hn
      exact ⟨(⟨p,hp'⟩,e-2),by simpa only [index,hex] using hpe⟩
    simp [nonprimeWeight,hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn']

/-- Absolute convergence of the higher-prime-power Dirichlet contribution
throughout the open half-plane to the right of 1/2. -/
theorem summable_nonprimeWeight {u : ℝ} (hu : 1/2 < u) : Summable (nonprimeWeight u) := by
  let e := u-1/2
  let g := (2:ℝ)^(-u)
  have he : 0 < e := sub_pos.mpr hu
  have hu₀ : 0 < u := by linarith
  have hg₀ : 0 ≤ g := Real.rpow_nonneg (by norm_num) _
  have hg₁ : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hu₀])
  let a := fun p : Nat.Primes => (p:ℝ)^(e-2*u)/e
  have ha₀ (p : Nat.Primes) : 0 ≤ a p := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) he.le
  have hpow : e-2*u < -1 := by dsimp [e]; linarith only [hu]
  have hpa : Summable (fun p : Nat.Primes => (p:ℝ)^(e-2*u)) := Nat.Primes.summable_rpow.mpr hpow
  have hsa : Summable a := by simpa only [a,div_eq_mul_inv,Function.comp_apply] using hpa.mul_right e⁻¹
  have hmajor : Summable (fun pj : Nat.Primes × ℕ => a pj.1*g^pj.2) := by
    apply (summable_prod_of_nonneg (fun pj => mul_nonneg (ha₀ _) (pow_nonneg hg₀ _))).mpr
    constructor
    · intro p
      change Summable (fun j : ℕ => a p * g ^ j)
      exact (summable_geometric_of_lt_one hg₀ hg₁).mul_left (a p)
    · change Summable (fun p : Nat.Primes => ∑' j : ℕ, a p * g ^ j)
      simpa only [tsum_mul_left,tsum_geometric_of_lt_one hg₀ hg₁] using hsa.mul_right (1-g)⁻¹
  apply (index_injective.summable_iff (weight_eq_zero_outside u)).mp
  apply Summable.of_nonneg_of_le (fun pj => nonprimeWeight_nonneg _ _) _ hmajor
  rintro ⟨p,j⟩
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr p.property.pos
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hw : nonprimeWeight u (index (p,j)) = Real.log (p:ℝ)*((p:ℝ)^(-u))^(j+2) := by
    have hnp : ¬((p:ℕ)^(j+2)).Prime := Nat.Prime.not_prime_pow (by omega)
    rw [index,nonprimeWeight,if_neg hnp,ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.property,Nat.cast_pow]
    rw [←Real.rpow_natCast (p:ℝ) (j+2),←Real.rpow_mul hp.le,
      ←Real.rpow_natCast ((p:ℝ)^(-u)) (j+2),←Real.rpow_mul hp.le,mul_comm ((j+2:ℕ):ℝ)]
  have hb : (p:ℝ)^(-u) ≤ g :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂ (neg_nonpos.mpr hu₀.le)
  have h₁ : Real.log (p:ℝ)*((p:ℝ)^(-u))^2 ≤ a p := calc
    _ ≤ ((p:ℝ)^e/e)*((p:ℝ)^(-u))^2 :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hp.le he) (sq_nonneg _)
    _ = (p:ℝ)^(e-2*u)/e := by
      rw [←Real.rpow_natCast ((p:ℝ)^(-u)) 2,←Real.rpow_mul hp.le]
      push_cast
      rw [show e-2*u=e+(-u*2) by ring,Real.rpow_add hp]
      ring
  change nonprimeWeight u (index (p,j)) ≤ a p*g^j
  rw [hw,pow_add]
  calc
    _ = (Real.log (p:ℝ)*((p:ℝ)^(-u))^2)*((p:ℝ)^(-u))^j := by ring
    _ ≤ _ := mul_le_mul h₁ (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hb j)
      (pow_nonneg (Real.rpow_nonneg hp.le _) _) (ha₀ p)

/-- The half-plane for absolute removal of higher prime powers is sharp. The
prime squares alone force divergence at every real exponent at or below 1/2. -/
theorem summable_nonprimeWeight_iff (u : ℝ) : Summable (nonprimeWeight u) ↔ 1/2 < u := by
  refine ⟨?_,summable_nonprimeWeight⟩
  intro h
  have hi : Function.Injective (fun p : Nat.Primes => (p:ℕ)^2) := by
    intro p q he
    exact Subtype.ext (p.property.pow_inj' q.property (by norm_num : (2:ℕ) ≠ 0)
      (by norm_num : (2:ℕ) ≠ 0) he).1
  have hsq := h.comp_injective hi
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw (p : Nat.Primes) :
      nonprimeWeight u ((p:ℕ)^2) = Real.log (p:ℝ)*(p:ℝ)^(-(2*u)) := by
    have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
    rw [nonprimeWeight,if_neg (Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2)),
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),ArithmeticFunction.vonMangoldt_apply_prime p.property,
      Nat.cast_pow,←Real.rpow_natCast (p:ℝ) 2,←Real.rpow_mul hp,Nat.cast_ofNat]
    rw [show 2*(-u)=-(2*u) by ring]
  have hs : Summable (fun p : Nat.Primes => Real.log 2*(p:ℝ)^(-(2*u))) := by
    apply Summable.of_nonneg_of_le (fun p => mul_nonneg h2.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _ hsq
    intro p
    change _ ≤ nonprimeWeight u ((p:ℕ)^2)
    rw [hw]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp : Summable (fun p : Nat.Primes => (p:ℝ)^(-(2*u))) := by
    simpa only [←mul_assoc,inv_mul_cancel₀ h2.ne',one_mul] using hs.mul_left (Real.log 2)⁻¹
  linarith only [Nat.Primes.summable_rpow.mp hp]

private theorem screened_term_le {r : ℝ} (hr : 0 ≤ r) (s k n : ℕ) :
    (if n.Prime then 0 else term s k n)*r^k ≤ nonprimeWeight ((s:ℝ)-r) n := by
  by_cases hprime : n.Prime
  · simp [nonprimeWeight,hprime]
  · rw [if_neg hprime,nonprimeWeight,if_neg hprime,show -((s:ℝ)-r)=r-(s:ℝ) by ring]
    exact term_mul_pow_le_rpow _ _ _ hr

/-- A uniform-in-order bound for the difference of the two finite heads. -/
theorem head_difference_bound {r : ℝ} (hr : 0 ≤ r) (s k X : ℕ)
    (hsr : r < (s:ℝ)-1/2) :
    |pureCoefficient s k X-headCoefficient s k X| * r^k ≤
      ∑' n : ℕ, nonprimeWeight ((s:ℝ)-r) n := by
  have h (n : ℕ) : 0 ≤ (if n.Prime then 0 else term s k n) := by
    split_ifs
    · exact le_rfl
    · exact term_nonneg _ _ _
  have eq' : pureCoefficient s k X-headCoefficient s k X =
      ∑ n ∈ Finset.range (X+1), (if n.Prime then 0 else term s k n) := by
    unfold pureCoefficient headCoefficient
    rw [Finset.sum_filter]
    calc
      _ = (∑ n ∈ Finset.range (X+1),term s k n) -
          ∑ n ∈ Finset.range (X+1), (if n.Prime then term s k n else 0) := by ring
      _ = _ := by
        rw [←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hn : n.Prime <;> simp [hn]
  rw [eq',abs_of_nonneg (Finset.sum_nonneg (fun n _ => h n)),Finset.sum_mul]
  exact (Finset.sum_le_sum (fun n _ => screened_term_le hr s k n)).trans
    ((summable_nonprimeWeight (by linarith only [hsr] : 1/2 < (s:ℝ)-r)).sum_le_tsum _
      (fun n _ => nonprimeWeight_nonneg _ n))

private theorem transport_bound {a b : ℕ → ℝ} {r C : ℝ} (hr : 0 ≤ r)
    (hC : ∀ k, |a k-b k| * r^k ≤ C) (hb : ∃ B : ℕ, ∀ k, |b k| * r^k ≤ (B:ℝ)) :
    ∃ D : ℕ, ∀ k, |a k| * r^k ≤ (D:ℝ) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨D,hD⟩ := exists_nat_ge ((B:ℝ)+C)
  refine ⟨D,fun k => ?_⟩
  calc
    _ = |b k+(a k-b k)| * r^k := by rw [show b k+(a k-b k)=a k by ring]
    _ ≤ (|b k| + |a k-b k|)*r^k :=
      mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg hr _)
    _ = |b k| * r^k+|a k-b k| * r^k := add_mul ..
    _ ≤ _ := (add_le_add (hB k) (hC k)).trans hD

/-- At every radius through the critical-line tangent radius, the two finite
coefficient thresholds are equivalent for any common sequence of cutoffs. -/
theorem pure_growth_iff (s : ℕ) (X : ℕ → ℕ) (v : ℝ≥0) (hv : (v:ℝ) ≤ (s:ℝ)-1/2) :
    growth (fun k => pureCoefficient s k (X k)) ≤ (v:ℝ≥0∞)⁻¹ ↔
      growth (fun k => headCoefficient s k (X k)) ≤ (v:ℝ≥0∞)⁻¹ := by
  rw [growth_iff_rational_bounds,growth_iff_rational_bounds]
  constructor
  · intro h q hq hqv
    apply transport_bound (C:=∑' n : ℕ, nonprimeWeight ((s:ℝ)-(q:ℝ)) n) hq.le _ (h q hq hqv)
    intro k
    rw [abs_sub_comm]
    exact head_difference_bound hq.le s k (X k) (hqv.trans_le hv)
  · intro h q hq hqv
    exact transport_bound hq.le (fun k => head_difference_bound hq.le s k (X k) (hqv.trans_le hv))
      (h q hq hqv)


/-- Removing prime powers also preserves the entire convergence radius after
clipping it at any prescribed radius through the tangent radius. -/
theorem pure_clipped_radius_eq (s : ℕ) (X : ℕ → ℕ) (v : ℝ≥0) (hv : (v:ℝ) ≤ (s:ℝ)-1/2) :
    min (v:ℝ≥0∞) (growth (fun k => pureCoefficient s k (X k)))⁻¹ =
      min (v:ℝ≥0∞) (growth (fun k => headCoefficient s k (X k)))⁻¹ := by
  let A := (growth (fun k => pureCoefficient s k (X k)))⁻¹
  let B := (growth (fun k => headCoefficient s k (X k)))⁻¹
  have he (r : ℝ≥0) (hr : r ≤ v) : (r:ℝ≥0∞) ≤ A ↔ (r:ℝ≥0∞) ≤ B := by
    have h := pure_growth_iff s X r ((show (r:ℝ) ≤ (v:ℝ) from hr).trans hv)
    have inv (x : ℝ≥0∞) : (r:ℝ≥0∞) ≤ x⁻¹ ↔ x ≤ (r:ℝ≥0∞)⁻¹ := by
      constructor <;> intro hz <;> simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hz
    change ((r:ℝ≥0∞) ≤ (growth _)⁻¹ ↔ (r:ℝ≥0∞) ≤ (growth _)⁻¹)
    simpa only [inv] using h
  have eq_le (a b : ℝ≥0∞) (ht : ∀ r : ℝ≥0, r ≤ v → (r:ℝ≥0∞) ≤ a → (r:ℝ≥0∞) ≤ b) :
      min (v:ℝ≥0∞) a ≤ min (v:ℝ≥0∞) b := by
    refine le_min (min_le_left _ _) ?_
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hr₁ : (r:ℝ≥0∞) ≤ (v:ℝ≥0∞) := hr'.le.trans (min_le_left _ _)
    have hrv : r ≤ v := by exact_mod_cast hr₁
    exact hr.not_ge (ht r hrv (hr'.le.trans (min_le_right _ _)))
  exact le_antisymm (eq_le A B fun r hr => (he r hr).1)
    (eq_le B A fun r hr => (he r hr).2)

/--
info: 'RiemannResearch.Analysis.PurePrimeFactorialHeads.pure_growth_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pure_growth_iff

end RiemannResearch.Analysis.PurePrimeFactorialHeads
