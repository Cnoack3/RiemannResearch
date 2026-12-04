/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteFactorialGrowth
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import RiemannResearch.Analysis.FactorialPrimeMoments
import RiemannResearch.Analysis.IntegerPrimeMomentCriterion

/-!
# A tangent-disk RH criterion using finite sums over ordinary primes

For each coefficient order k the cutoff X=(k+1)2^k is independent of the
real center. At every integer center σ≥4 the sum over ordinary primes
through X has the same tangent-disk growth threshold as the full factorial
coefficient of the regularized logarithmic derivative of zeta.
Any one off-line zero forces failure for all centers beyond an explicit
height- and displacement-dependent value.
-/

noncomputable section
open scoped ArithmeticFunction NNReal ENNReal Topology BigOperators
namespace RiemannResearch.Analysis.FinitePrimeMomentCriterion

open FactorialPrimeMomentTail FiniteFactorialGrowth FactorialPrimeMoments ScaledFactorialPrimeCutoff
open IntegerPrimeDisks IntegerPrimeMomentCriterion PurePrimeFactorialHeads

/-- The real factorial Euler coefficient at an integer center agrees with the
regularized prime-moment input before taking the absolute value. -/
theorem fullCoefficient_eq_actual_real (s k : ℕ) :
    realCoefficient (s:ℝ) k = fullCoefficient s k := by
  rw [realCoefficient,fullCoefficient,←tsum_div_const]
  congr 1
  apply tsum_congr
  intro n
  rw [realTerm,Real.rpow_natCast,term]
  ring

theorem coefficient_eq_real (s k : ℕ) :
    coefficient (s:ℂ) k = (fullCoefficient s k:ℂ) := by
  simpa only [Complex.ofReal_natCast,fullCoefficient_eq_actual_real] using coefficient_ofReal (s:ℝ) k

theorem growth_full_eq_actual (s : ℕ) :
    growth (fullCoefficient s) = rootGrowth (s:ℂ) := by
  simpa only [Complex.ofReal_natCast,fullCoefficient_eq_actual_real,growth] using (rootGrowth_ofReal (s:ℝ)).symm

private theorem tangent_coe (n : ℕ) : (tangentRadius n : ℝ) = radius n := rfl

def finiteGrowth (s : ℕ) : ℝ≥0∞ :=
  growth (fun k => headCoefficient s k (dyadicCutoff k))

/-- Capping the recovered radius at the positive real center preserves its entire
value, which is stronger than preservation of the critical-line tangent threshold. -/
theorem dyadic_clipped_actual_radius_eq {s : ℕ} (hs : 4 ≤ s) :
    min (s:ℝ≥0∞) (finiteGrowth s)⁻¹ = min (s:ℝ≥0∞) (rootGrowth (s:ℂ))⁻¹ := by
  rw [←growth_full_eq_actual s]
  exact dyadic_clipped_radius_eq hs

def adaptedGrowth (s : ℕ) : ℝ≥0∞ :=
  growth (fun k => headCoefficient s k (ratioCutoff s k))

theorem prescribed_error_at_radius {s R : ℕ} (hs : 3 ≤ s) (hR : 0 < R) (k : ℕ) :
    |headCoefficient s k (radiusCutoff s R k)-fullCoefficient s k| * (R:ℝ)^k ≤ 1 := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have ha : 1 ≤ ((s-2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ s-2 by omega)
  have hpos := zero_lt_one.trans_le ha
  refine (mul_le_mul_of_nonneg_right (radiusCutoff_error hs hR k) (pow_nonneg hr.le k)).trans ?_
  calc
    _ = 1/((s-2:ℕ):ℝ) := by field_simp [hpos.ne',hr.ne']
    _ ≤ 1 := (div_le_one hpos).mpr ha

private theorem ratio_error_at_center {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |headCoefficient s k (ratioCutoff s k)-fullCoefficient s k| * (s:ℝ)^k ≤ 1 :=
  prescribed_error_at_radius hs (by omega) k

/-- Any prescribed positive integer radius can be retained by making the
cutoff depend on both the center and the desired radius. -/
theorem prescribed_clipped_actual_radius_eq {s R : ℕ} (hs : 3 ≤ s) (hR : 0 < R) :
    min (R:ℝ≥0∞) (growth (fun k => headCoefficient s k (radiusCutoff s R k)))⁻¹ =
      min (R:ℝ≥0∞) (rootGrowth (s:ℂ))⁻¹ := by
  rw [←growth_full_eq_actual s]
  simpa using capped_inverse_growth_eq (R:ℝ≥0) (prescribed_error_at_radius hs hR)

theorem adapted_clipped_actual_radius_eq {s : ℕ} (hs : 3 ≤ s) :
    min (s:ℝ≥0∞) (adaptedGrowth s)⁻¹ = min (s:ℝ≥0∞) (rootGrowth (s:ℂ))⁻¹ := by
  rw [←growth_full_eq_actual s]
  unfold adaptedGrowth
  simpa using capped_inverse_growth_eq (s:ℝ≥0) (ratio_error_at_center hs)

theorem finite_growth_iff_actual {n : ℕ} (hn : 2 ≤ n) :
    finiteGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ ↔
      rootGrowth (center n:ℂ) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ := by
  have hc : (center n:ℂ) = ((n+2:ℕ):ℂ) := by unfold center; push_cast <;> rfl
  have ht : (tangentRadius n:ℝ) ≤ ((n+2:ℕ):ℝ)-1/2 := by
    change (n:ℝ)+2-1/2 ≤ ((n+2:ℕ):ℝ)-1/2
    push_cast <;> rfl
  have hs : ((n+2:ℕ):ℝ) ≤ (2:ℝ)^((n+2)-2) := by
    exact_mod_cast nat_le_two_pow_sub_two (s:=n+2) (by omega)
  rw [hc,←growth_full_eq_actual (n+2)]
  unfold finiteGrowth
  exact dyadic_growth_iff (by omega : 3 ≤ n+2) _ ((ht.trans (by linarith)).trans hs)

/-- The cofinal RH test uses only the inclusive, finite prime-power head at
each order. Its inputs are the integer center, order and cutoff. -/
theorem cofinal_finite_factorial_heads_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, finiteGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹) ↔
      RiemannHypothesis := by
  rw [←cofinal_factorial_prime_growth_iff_RH]
  constructor
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 2)
    exact ⟨n,(le_max_left _ _).trans hn,(finite_growth_iff_actual ((le_max_right _ _).trans hn)).1 hr⟩
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 2)
    exact ⟨n,(le_max_left _ _).trans hn,(finite_growth_iff_actual ((le_max_right _ _).trans hn)).2 hr⟩

/-- A formulation in rational-radius inequalities involving only individual
finite prime-power sums, real logarithms and integer coefficients/bounds. -/
theorem cofinal_finite_power_bounds_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n →
      ∃ B : ℕ, ∀ k : ℕ, |headCoefficient (n+2) k (dyadicCutoff k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  rw [←cofinal_finite_factorial_heads_iff_RH]
  unfold finiteGrowth
  simp only [growth_iff_rational_bounds,tangent_coe]

theorem adapted_growth_iff_actual (n : ℕ) (hn : 1 ≤ n) :
    adaptedGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ ↔
    rootGrowth (center n:ℂ) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ := by
  have hc : (center n:ℂ) = ((n+2:ℕ):ℂ) := by unfold center; push_cast <;> rfl
  rw [hc,←growth_full_eq_actual (n+2)]
  unfold adaptedGrowth
  apply growth_threshold_iff
  intro k
  have hr : (tangentRadius n:ℝ) ≤ ((n+2:ℕ):ℝ) := by
    change (n:ℝ)+2-1/2 ≤ ((n+2:ℕ):ℝ)
    push_cast
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tangentRadius n).property hr k)
    (abs_nonneg _)).trans (ratio_error_at_center (by omega : 3 ≤ n+2) k)

/-- The center-adapted cutoff also gives the arithmetic RH criterion, with
exponential base s/(s−2) tending to one as the centers increase. -/
theorem cofinal_adapted_factorial_heads_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, adaptedGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹) ↔
      RiemannHypothesis := by
  rw [←cofinal_factorial_prime_growth_iff_RH]
  constructor
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 1)
    exact ⟨n,(le_max_left _ _).trans hn,(adapted_growth_iff_actual n ((le_max_right _ _).trans hn)).1 hr⟩
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 1)
    exact ⟨n,(le_max_left _ _).trans hn,(adapted_growth_iff_actual n ((le_max_right _ _).trans hn)).2 hr⟩


/-- The finite pure-prime growth criterion uses no higher prime powers. -/
def pureGrowth (s : ℕ) : ℝ≥0∞ :=
  growth (fun k => pureCoefficient s k (dyadicCutoff k))

private theorem tangent_le_center (n : ℕ) : (tangentRadius n:ℝ) ≤ ((n+2:ℕ):ℝ)-1/2 := by
  change (n:ℝ)+2-1/2 ≤ ((n+2:ℕ):ℝ)-1/2
  push_cast <;> rfl

/-- Every smaller tangent subradius also transfers directly to the finite
ordinary-prime sequence, including unconditional zero-free-region gains. -/
theorem pure_dyadic_subradius_iff_actual {n : ℕ} (hn : 2 ≤ n) (r : ℝ≥0) (hr : (r:ℝ) ≤ radius n) :
    pureGrowth (n+2) ≤ (r:ℝ≥0∞)⁻¹ ↔ rootGrowth (center n:ℂ) ≤ (r:ℝ≥0∞)⁻¹ := by
  have ht : (r:ℝ) ≤ ((n+2:ℕ):ℝ)-1/2 := hr.trans (tangent_le_center n)
  have hc : (center n:ℂ) = ((n+2:ℕ):ℂ) := by unfold center; push_cast <;> rfl
  have hs : ((n+2:ℕ):ℝ) ≤ (2:ℝ)^((n+2)-2) := by
    exact_mod_cast nat_le_two_pow_sub_two (s:=n+2) (by omega)
  rw [hc,←growth_full_eq_actual (n+2)]
  unfold pureGrowth
  exact (pure_growth_iff (n+2) dyadicCutoff r ht).trans
    (dyadic_growth_iff (by omega) r ((ht.trans (by linarith)).trans hs))

/-- A genuine Euler growth estimate at any tangent subradius is equivalent
to the explicit family of weighted finite sums over ordinary primes. -/
theorem prime_log_subradius_bounds_iff_actual {n : ℕ} (hn : 2 ≤ n) (r : ℝ≥0)
    (hr : (r:ℝ) ≤ radius n) :
    (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (r:ℝ) → ∃ B : ℕ, ∀ k : ℕ,
      |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
        ∑ p ∈ (Finset.range ((k+1)*2^k+1)).filter Nat.Prime,
          (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      rootGrowth (center n:ℂ) ≤ (r:ℝ≥0∞)⁻¹ := by
  simpa only [pureCoefficient_eq_prime_logs,dyadicCutoff] using
    (growth_iff_rational_bounds (fun k => pureCoefficient (n+2) k (dyadicCutoff k)) r).symm.trans
      (pure_dyadic_subradius_iff_actual hn r hr)

theorem pure_dyadic_growth_iff (n : ℕ) :
    pureGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ ↔
      finiteGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ :=
  pure_growth_iff (n+2) dyadicCutoff (tangentRadius n) (tangent_le_center n)

/-- RH is equivalent to a cofinal root-growth upper bound on sums over primes alone. -/
theorem cofinal_pure_prime_heads_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, pureGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹) ↔ RiemannHypothesis := by
  simpa only [pure_dyadic_growth_iff] using cofinal_finite_factorial_heads_iff_RH

/-- All individual expressions in this test involve a finite list of prime
numbers, their real logarithms, rational radii and integer bounds. -/
theorem cofinal_pure_prime_bounds_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n →
      ∃ B : ℕ, ∀ k : ℕ, |pureCoefficient (n+2) k (dyadicCutoff k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  rw [←cofinal_pure_prime_heads_iff_RH]
  unfold pureGrowth
  simp only [growth_iff_rational_bounds,tangent_coe]

/-- The cofinal RH criterion with both the order-dependent cutoff and the
ordinary-prime logarithmic coefficient written out explicitly. -/
theorem cofinal_prime_log_sum_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (n:ℝ)+2-1/2 →
      ∃ B : ℕ, ∀ k : ℕ,
        |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
          ∑ p ∈ (Finset.range ((k+1)*2^k+1)).filter Nat.Prime,
            (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  simpa only [pureCoefficient_eq_prime_logs,dyadicCutoff,radius,center] using cofinal_pure_prime_bounds_iff_RH

theorem adapted_pure_rational_iff_actual {n : ℕ} (hn : 1 ≤ n) :
    (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
      |pureCoefficient (n+2) k (ratioCutoff (n+2) k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      rootGrowth (center n:ℂ) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ :=
  (growth_iff_rational_bounds _ (tangentRadius n)).symm.trans
    ((pure_growth_iff _ _ _ (tangent_le_center n)).trans (adapted_growth_iff_actual n hn))

/-- Removing higher prime powers is also valid at the smaller, center-adapted cutoff. -/
theorem cofinal_adapted_pure_prime_bounds_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n →
      ∃ B : ℕ, ∀ k : ℕ, |pureCoefficient (n+2) k (ratioCutoff (n+2) k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  have he (n : ℕ) :
      (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
        |pureCoefficient (n+2) k (ratioCutoff (n+2) k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
        adaptedGrowth (n+2) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ := by
    exact (growth_iff_rational_bounds _ (tangentRadius n)).symm.trans
      (pure_growth_iff _ _ _ (tangent_le_center n))
  simpa only [he] using cofinal_adapted_factorial_heads_iff_RH


/-- The center-adapted finite test is also equivalent to imposing its inequalities
at every integer center s≥3. A larger tangent disk contains every earlier one. -/
theorem all_adapted_pure_prime_bounds_iff_RH :
    (∀ n : ℕ, 1 ≤ n → ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
      |pureCoefficient (n+2) k (ratioCutoff (n+2) k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_adapted_pure_prime_bounds_iff_RH.1
    intro N
    exact ⟨max N 1,le_max_left _ _,h _ (le_max_right _ _)⟩
  · intro h n hn
    apply (adapted_pure_rational_iff_actual hn).2
    apply (diskSafe_iff_factorial_prime_growth n).1
    obtain ⟨m,hm,hsafe⟩ := cofinal_integer_disks_iff_RH.2 h n
    intro z hz hmem
    have hright := re_gt_half_of_mem hmem
    apply hsafe z hz
    apply (mem_tangent_ball_iff_threshold hright m).2
    have hnm : radius n ≤ radius m := by
      have hc : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
      unfold radius center
      linarith only [hc]
    exact ((mem_tangent_ball_iff_threshold hright n).1 hmem).trans_le hnm

/-- With the universal cutoff, imposing the finite-prime inequalities at
every integer center s≥4 gives the same criterion. -/
theorem all_pure_prime_bounds_iff_RH :
    (∀ n : ℕ, 2 ≤ n → ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
      |pureCoefficient (n+2) k (dyadicCutoff k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_pure_prime_bounds_iff_RH.1
    intro N
    exact ⟨max N 2,le_max_left _ _,h _ (le_max_right _ _)⟩
  · intro h n hn
    have h₁ : 1 ≤ n := by omega
    have ha := (adapted_pure_rational_iff_actual h₁).1 ((all_adapted_pure_prime_bounds_iff_RH.2 h) n h₁)
    exact (growth_iff_rational_bounds _ (tangentRadius n)).1
      ((pure_dyadic_subradius_iff_actual hn (tangentRadius n) le_rfl).2 ha)

/-- Bounds at all integer centers s≥4, expanded into the ordinary-prime sums. -/
theorem all_prime_log_sums_iff_RH :
    (∀ n : ℕ, 2 ≤ n → ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (n:ℝ)+2-1/2 →
      ∃ B : ℕ, ∀ k : ℕ,
        |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
          ∑ p ∈ (Finset.range ((k+1)*2^k+1)).filter Nat.Prime,
            (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  simpa only [pureCoefficient_eq_prime_logs,dyadicCutoff,radius,center] using all_pure_prime_bounds_iff_RH

/-- A sequence of finite prime lists may be chosen independently at each order.
The tail witness at each order is a single inequality in natural numbers. -/
theorem certified_pure_growth_iff_actual {n : ℕ} (X : ℕ → ℕ)
    (hX : ∀ k : ℕ, 1 ≤ X k ∧ ∃ a : ℕ, 0 < a ∧ a+2 ≤ n+2 ∧
      (k+1)*(n+2)^k ≤ X k*a^(k+1)*(X k+1)^((n+2)-(a+2))) :
    growth (fun k => pureCoefficient (n+2) k (X k)) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ ↔
      rootGrowth (center n:ℂ) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ := by
  rw [pure_growth_iff _ _ _ (tangent_le_center n)]
  have hc : (center n:ℂ) = ((n+2:ℕ):ℂ) := by unfold center; push_cast <;> rfl
  rw [hc,←growth_full_eq_actual (n+2)]
  apply growth_threshold_iff
  intro k
  obtain ⟨hpos,a,ha,hs,hcert⟩ := hX k
  have hr : (tangentRadius n:ℝ) ≤ ((n+2:ℕ):ℝ) :=
    (tangent_le_center n).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tangentRadius n).property hr k)
    (abs_nonneg _)).trans (integer_cutoff_certificate ha hs hpos k hcert)

theorem cofinal_certified_pure_bounds_iff_RH (X : ℕ → ℕ → ℕ)
    (hX : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ X n k ∧ ∃ a : ℕ, 0 < a ∧ a+2 ≤ n+2 ∧
      (k+1)*(n+2)^k ≤ X n k*a^(k+1)*(X n k+1)^((n+2)-(a+2))) :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n →
      ∃ B : ℕ, ∀ k : ℕ, |pureCoefficient (n+2) k (X n k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  have he (n : ℕ) (hn : 1 ≤ n) :
      (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
        |pureCoefficient (n+2) k (X n k)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
        rootGrowth (center n:ℂ) ≤ (tangentRadius n:ℝ≥0∞)⁻¹ :=
    (growth_iff_rational_bounds _ (tangentRadius n)).symm.trans
      (certified_pure_growth_iff_actual _ (hX n hn))
  rw [←cofinal_factorial_prime_growth_iff_RH]
  constructor
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 1)
    exact ⟨n,(le_max_left _ _).trans hn,(he n ((le_max_right _ _).trans hn)).1 hr⟩
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (max N 1)
    exact ⟨n,(le_max_left _ _).trans hn,(he n ((le_max_right _ _).trans hn)).2 hr⟩

/-- A specified right-side zero forces the finite Euler growth above threshold
at every sufficiently large center, with the precise tangent-ball threshold. -/
theorem right_zero_forces_finite_growth {z : ℂ} (hz : Zeta23.IsNontrivialZero z)
    (hβ : 1/2 < z.re) {n : ℕ} (hn : 2 ≤ n)
    (hc : ((z.re-1/2)^2+z.im^2)/(2*(z.re-1/2)) < radius n) :
    (tangentRadius n:ℝ≥0∞)⁻¹ < finiteGrowth (n+2) := by
  by_contra! hg
  have hs := (diskSafe_iff_factorial_prime_growth n).2 ((finite_growth_iff_actual hn).1 hg)
  exact hs z hz ((mem_tangent_ball_iff_threshold hβ n).2 hc)

/-- A single right-side zero forces failure for the sums over ordinary primes
at every center beyond the same explicit disk threshold. -/
theorem right_zero_forces_pure_growth {z : ℂ} (hz : Zeta23.IsNontrivialZero z)
    (hβ : 1/2 < z.re) {n : ℕ} (hn : 2 ≤ n)
    (hc : ((z.re-1/2)^2+z.im^2)/(2*(z.re-1/2)) < radius n) :
    (tangentRadius n:ℝ≥0∞)⁻¹ < pureGrowth (n+2) := by
  by_contra! h
  exact (not_le_of_gt (right_zero_forces_finite_growth hz hβ hn hc)) ((pure_dyadic_growth_iff n).1 h)

/-- A right-side zero supplies a rational subradius at which the weighted
finite ordinary-prime coefficients exceed every prescribed integer bound. -/
theorem right_zero_forces_unbounded_prime_heads {z : ℂ} (hz : Zeta23.IsNontrivialZero z)
    (hβ : 1/2 < z.re) {n : ℕ} (hn : 2 ≤ n)
    (hc : ((z.re-1/2)^2+z.im^2)/(2*(z.re-1/2)) < radius n) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < radius n ∧ ∀ B : ℕ, ∃ k : ℕ,
      (B:ℝ) < |pureCoefficient (n+2) k (dyadicCutoff k)| * (q:ℝ)^k := by
  by_contra! h
  apply (not_le_of_gt (right_zero_forces_pure_growth hz hβ hn hc))
  unfold pureGrowth
  rw [growth_iff_rational_bounds]
  exact h

/--
info: 'RiemannResearch.Analysis.FinitePrimeMomentCriterion.cofinal_finite_factorial_heads_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_finite_factorial_heads_iff_RH

/--
info: 'RiemannResearch.Analysis.FinitePrimeMomentCriterion.cofinal_prime_log_sum_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_prime_log_sum_iff_RH

end RiemannResearch.Analysis.FinitePrimeMomentCriterion
