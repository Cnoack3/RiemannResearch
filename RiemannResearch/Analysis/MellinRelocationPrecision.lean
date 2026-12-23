/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MellinRelocationSupremum
import RiemannResearch.Analysis.UniformMellinRelocation
import RiemannResearch.Analysis.FMZPrimeBlocks
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinSieveGram
import RiemannResearch.Analysis.ParetoCubicNoise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Quantitative Mellin relocation and precision

Use the internal two-residue sieve for the prefix count. Discrete partial
summation retains the leading constant of any improved global upper bound.
The noise comparisons concern the prime kernels, not labeled contour data.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinFreeMellinSupport
open RiemannResearch.RH MontgomeryPrimeTrace FMZPrimeBlocks

/-- Count twin starts, allowing the partner to lie past the source cutoff. -/
def prefixCount (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), if p.Prime ∧ (p+2).Prime then (1 : ℝ) else 0

private def residual (n : ℕ) : ℝ :=
  movedSum n - prefixCount n * (Real.log n / n)

private theorem residual_step (n : ℕ) :
    residual (n+1) - residual n =
      prefixCount n * (Real.log n / n - Real.log ((n:ℝ)+1) / (n+1)) := by
  unfold residual prefixCount movedSum
  rw [sum_range_succ _ (n+1), sum_range_succ _ (n+1)]
  by_cases hp : (n+1).Prime ∧ (n+1+2).Prime
  · rw [movedWeight, if_pos hp, if_pos hp]
    push_cast
    ring
  · rw [movedWeight, if_neg hp, if_neg hp]
    push_cast
    ring

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x+1) ≤ Real.log (x+1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  have he : x/(x+1) + 1/(x+1) = 1 := by rw [← add_div, div_self (by positivity)]
  linarith

private theorem residual_bound {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (ha : prefixCount n ≤ B * n / (Real.log n) ^ 2) :
    residual (n+1) - residual n ≤ B *
      (Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n)) := by
  have hx : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hx0 : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hx
  have hu := Real.log_pos (show 1 < (n:ℝ)+1 by linarith)
  have hd := log_step hx0
  have hd0 : 0 ≤ Real.log ((n:ℝ)+1) - Real.log n := (by positivity : (0:ℝ) ≤ 1/(n+1)).trans hd
  have hlog := Real.log_le_sub_one_of_pos (div_pos hl hu)
  rw [Real.log_div hl.ne' hu.ne'] at hlog
  have hd' : (Real.log ((n:ℝ)+1) - Real.log n) / Real.log ((n:ℝ)+1) ≤
      Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n) := by
    rw [sub_div, div_self hu.ne']
    linarith
  rw [residual_step]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' hB)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hu.le) hB)
  by_cases hdif : 0 ≤ Real.log n / n - Real.log ((n:ℝ)+1) / (n+1)
  · refine (mul_le_mul_of_nonneg_right ha hdif).trans ?_
    rw [mul_div_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (mul_nonneg hu.le hd0),
      sq_nonneg (Real.log ((n:ℝ)+1) - Real.log n)]
  · have h0 : 0 ≤ prefixCount n := sum_nonneg fun _ _ => by split <;> norm_num
    exact (mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hdif)).trans (by positivity)

/-- Discrete Abel summation preserves the leading coefficient of the global
sieve majorant. The input with any B > 2 * 3.203 * C₂ follows externally
from Pascadi, arXiv:2505.00653, Corollary 1.4. -/
theorem global_sieve_rate {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ᶠ n : ℕ in atTop, prefixCount n ≤ B * n / (Real.log n) ^ 2) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ g : ℝ,
      ‖relocated T g - primeOnlyKernel T g‖ ≤
        2 * (C + B * Real.log (Real.log T)) / Real.log T := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop 2))
  let D := residual N - B * Real.log (Real.log N)
  have haux (n : ℕ) (hn : N ≤ n) :
      residual n ≤ D + B * Real.log (Real.log n) := by
    induction n, hn using Nat.le_induction with
    | base => unfold D; exact le_of_eq (sub_add_cancel _ _).symm
    | succ k hk ih =>
      have hh := residual_bound (hN k hk).2 hB (hN k hk).1
      push_cast
      linarith
  refine ⟨D + B / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop (N:ℝ), eventually_gt_atTop (1:ℝ)] with T ht ht1
  intro g
  have hn : N ≤ ⌊T⌋₊ := Nat.le_floor ht
  obtain ⟨ha,h2⟩ := hN _ hn
  have hx : (2:ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast h2
  have hx0 : (0:ℝ) < ⌊T⌋₊ := by linarith
  have hl := Real.log_pos (show (1:ℝ) < ⌊T⌋₊ by linarith)
  have hb : prefixCount ⌊T⌋₊ * (Real.log ⌊T⌋₊ / ⌊T⌋₊) ≤ B / Real.log 2 := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ Real.log ⌊T⌋₊ / ⌊T⌋₊)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_left hB (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hx))
    field_simp
    exact le_rfl
  have hu := Real.log_le_log hl (Real.log_le_log hx0 (Nat.floor_le (by linarith : 0 ≤ T)))
  have hr := haux _ hn
  unfold residual at hr
  refine (uniform_bound ht1 g).trans ?_
  rw [movedMass, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos ht1).le
  linarith [mul_le_mul_of_nonneg_left hu hB]

open OneOrdinate.MobiusScreen

/-- Use i = p+1 and q = R!+1. For every 2 ≤ k ≤ R the two tests
on i+1 and q*(i+1)-2 are exactly the tests on p+2 and p modulo k. -/
theorem prefix_sieve (X : ℕ) {R : ℕ} (hr : 2 ≤ R) :
    prefixCount X ≤ (R:ℝ) + 1 + (64 * ((X:ℝ)+2) / (Real.log R) ^ 2 +
      2048 * (R:ℝ) ^ 2 * ((R:ℝ)+1) ^ 2 / (Real.log R) ^ 4) := by
  let q := R.factorial + 1
  have hq : 2 ≤ q := Nat.succ_le_succ (Nat.factorial_pos _)
  have hcop (k : ℕ) (hk : k.Prime) (hkr : k ≤ R) : ¬ k ∣ q := by
    intro hd
    have h := Nat.dvd_sub hd (Nat.dvd_factorial hk.pos hkr)
    rw [show q - R.factorial = 1 by unfold q; omega] at h
    exact hk.not_dvd_one h
  let S := (range (X+1)).filter fun p => p.Prime ∧ (p+2).Prime
  have he : prefixCount X = (S.card : ℝ) := by
    unfold prefixCount
    rw [← sum_filter]
    simp [S]
  have hs : S ⊆ range (R+1) ∪ (pairSurvivors q R (X+2)).image (fun i => i-1) := by
    intro p hp
    obtain ⟨hx,hp,hp'⟩ := mem_filter.mp hp
    by_cases h : p ≤ R
    · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
    have hx' := mem_range.mp hx
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨p+1,mem_pairSurvivors.mpr
      ⟨mem_range.mpr (by omega), ?_⟩,by omega⟩))
    intro d hd
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hi,_,hh⟩ := mem_filter.mp hk
    obtain ⟨hk2,hkd⟩ := mem_Icc.mp hi
    have hkr := hkd.trans (mem_Icc.mp hd).2
    rcases hh with ha | hb
    · rcases hp'.eq_one_or_self_of_dvd k ha with heq | heq <;> omega
    · have hkf := Nat.dvd_factorial (show 0 < k by omega) hkr
      have heq : q * (p+1+1) - 2 = R.factorial * (p+1+1) + p := by
        unfold q
        rw [add_mul,one_mul]
        omega
      rw [heq] at hb
      have hkp : k ∣ p := by
        simpa using Nat.dvd_sub hb (dvd_mul_of_dvd_left hkf (p+1+1))
      rcases hp.eq_one_or_self_of_dvd k hkp with h' | h' <;> omega
  have hc : S.card ≤ R+1 + (pairSurvivors q R (X+2)).card := by
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [card_range]
    exact Nat.add_le_add le_rfl card_image_le
  have hb := pair_count_log_bound hr (pairGram_le_weight_of_rough hq hcop)
    (pair_survivor_sieve sieveWeight hq (fun _ => 1)
      (fun _ _ _ => sieveWeight_bound _ _) le_rfl (J := X+2))
  rw [he]
  have hc' : (S.card : ℝ) ≤ ((R+1 + (pairSurvivors q R (X+2)).card : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc' hb
  exact hc'.trans (add_le_add le_rfl hb)

theorem prefix_log_bound :
    ∀ᶠ X : ℕ in atTop, prefixCount X ≤ 54000000 * X / (Real.log X) ^ 2 := by
  filter_upwards [ParetoTwin.sieve_level, eventually_ge_atTop 2] with X h hx
  let R := ⌊(X : ℝ) ^ (1/40 : ℝ)⌋₊
  obtain ⟨hr,_,h8,hl,h80⟩ := h
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ R := by linarith
  have hl0 : 0 < Real.log R := zero_lt_one.trans_le hl
  have hlX := Real.log_pos (show (1:ℝ) < X by linarith)
  have h8' : (R:ℝ)^8 ≤ X := by exact_mod_cast h8
  have hpow (n : ℕ) (hn : n ≤ 8) : (R:ℝ)^n ≤ X :=
    (pow_le_pow_right₀ hr1 hn).trans h8'
  have hsmall : ((R:ℝ)+1) * Real.log R ^ 2 ≤ 2 * (X:ℝ) := by
    have hlog : Real.log R ≤ (R:ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < R by positivity)]
    have hmul := mul_le_mul (show (R:ℝ)+1 ≤ 2*R by linarith)
      (pow_le_pow_left₀ hl0.le hlog 2) (sq_nonneg _) (by positivity)
    linarith only [hmul, hpow 3 (by decide)]
  have hrest : (R:ℝ) ^ 2 * ((R:ℝ)+1) ^ 2 / Real.log R ^ 2 ≤ 4 * (X:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (R:ℝ)+1)
        (show (R:ℝ)+1 ≤ 2*R by linarith) 2) (sq_nonneg (R:ℝ))
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log R ^ 2 from one_le_pow₀ hl)
      (Nat.cast_nonneg (α := ℝ) X)
    linarith only [ht, hu, hpow 4 (by decide)]
  have hb : prefixCount X * Real.log R ^ 2 ≤ 8322 * (X:ℝ) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (prefix_sieve X hr) (sq_nonneg (Real.log R))
      _ = ((R:ℝ)+1) * Real.log R ^ 2 + 64 * ((X:ℝ)+2) +
          2048 * ((R:ℝ) ^ 2 * ((R:ℝ)+1) ^ 2 / Real.log R ^ 2) := by
            field_simp
            ring
      _ ≤ _ := by linarith only [hsmall,hrest,hx']
  have h0 : 0 ≤ prefixCount X := sum_nonneg fun _ _ => by split <;> norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlX.le h80 2) h0
  linarith only [hm,hb,hx']

/-- The complete rate using only the repository sieve. -/
theorem uniform_sieve_rate :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ g : ℝ,
      ‖relocated T g - primeOnlyKernel T g‖ ≤
        2 * (C + 54000000 * Real.log (Real.log T)) / Real.log T :=
  global_sieve_rate (by norm_num) prefix_log_bound

/-- Quantitative version for arbitrary moving cross-minors, including
principal Gram determinants when x = y. -/
theorem determinant_sieve_rate (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ x y : ι → ℝ,
      ‖Matrix.det (Matrix.of fun i j => relocated T (x i - y j)) -
        Matrix.det (Matrix.of fun i j => primeOnlyKernel T (x i - y j))‖ ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        (Fintype.card ι * (2:ℝ)^Fintype.card ι *
        ((C + 54000000 * Real.log (Real.log T)) / Real.log T)) := by
  obtain ⟨C,hC⟩ := uniform_sieve_rate
  refine ⟨C, ?_⟩
  filter_upwards [hC,det_comparison ι,eventually_gt_atTop (1:ℝ)] with T h hd ht
  intro x y
  have hm : 2 * movedMass T ≤ 2 * (C + 54000000 * Real.log (Real.log T)) / Real.log T := by
    apply (exact_supremum ht).2
    rintro _ ⟨g,rfl⟩
    exact h g
  rw [mul_div_assoc] at hm
  refine (hd x y).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_of_mul_le_mul_left hm (by norm_num)) (by positivity)) (by positivity)

/-- The two full kernels have a common observation with uniform error η
exactly when the error radius reaches the moved mass. -/
theorem ambiguous_iff {T η : ℝ} (ht : 1 < T) :
    (∃ v : ℝ → ℂ, ∀ g, ‖v g - relocated T g‖ ≤ η ∧
      ‖v g - primeOnlyKernel T g‖ ≤ η) ↔ movedMass T ≤ η := by
  constructor
  · rintro ⟨v,hv⟩
    have h : 2 * movedMass T ≤ 2 * η := by
      apply (exact_supremum ht).2
      rintro _ ⟨g,rfl⟩
      obtain ⟨ha,hb⟩ := hv g
      rw [norm_sub_rev] at ha
      have hs := norm_add_le (relocated T g - v g) (v g - primeOnlyKernel T g)
      rw [sub_add_sub_cancel] at hs
      exact hs.trans (by linarith)
    linarith
  · intro h
    refine ⟨fun g => (relocated T g + primeOnlyKernel T g)/2, fun g => ?_⟩
    have hb := uniform_bound ht g
    have hh : ‖(relocated T g - primeOnlyKernel T g)/2‖ ≤ η := by
      have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
        simpa only [Complex.ofReal_ofNat, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          using Complex.norm_real (2 : ℝ)
      rw [norm_div, htwo]
      linarith
    constructor
    · rw [show (relocated T g + primeOnlyKernel T g)/2 - relocated T g =
          -((relocated T g - primeOnlyKernel T g)/2) by ring, norm_neg]
      exact hh
    · rw [show (relocated T g + primeOnlyKernel T g)/2 - primeOnlyKernel T g =
          (relocated T g - primeOnlyKernel T g)/2 by ring]
      exact hh

/-- Worst-case precision for labeled mask readings. The match equals one
and the mismatch is only known to lie in [-b,b]. Equality at the noise
threshold permits a common reading, even for nonlinear decision rules. -/
theorem mask_precision_iff {b η : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    (∃ accept : ℝ → Prop, (∀ v, |v - 1| ≤ η → accept v) ∧
      ∀ u v, |u| ≤ b → |v - u| ≤ η → ¬ accept v) ↔ η < (1-b)/2 := by
  constructor
  · rintro ⟨accept,hyes,hno⟩
    by_contra! h
    have h₁ : |(1+b)/2 - 1| ≤ η := abs_le.mpr (by constructor <;> linarith)
    have h₂ : |(1+b)/2 - b| ≤ η := abs_le.mpr (by constructor <;> linarith)
    exact hno b _ (abs_of_nonneg hb).le h₂ (hyes _ h₁)
  · intro h
    refine ⟨fun v => (1+b)/2 < v, ?_, ?_⟩
    · intro v hv
      linarith [(abs_le.mp hv).1]
    · intro u v hu hv hacc
      change (1+b)/2 < v at hacc
      linarith [(abs_le.mp hu).2, (abs_le.mp hv).2]

/-- A pair-free block and a block with one or more pairs are separated by
a gap in the rescaled difference of two exact suprema. -/
theorem block_precision {X : ℕ} (hx : 2 ≤ X) {v : ℝ}
    (hv : |v - (Real.log (2 * X) * (2 * movedMass (2 * X)) -
      Real.log X * (2 * movedMass X))| < Real.log X / (2 * X)) :
    Real.log X / (2 * X) < v ↔ (shiftSet X 2).Nonempty := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hl := Real.log_pos (show (1:ℝ) < X by linarith)
  have hu := Real.log_pos (show (1:ℝ) < 2 * X by linarith)
  have he (n : ℕ) (hn : 0 < Real.log n) :
      Real.log n * (2 * movedMass n) = 2 * movedSum n := by
    rw [movedMass,Nat.floor_natCast, mul_left_comm, mul_div_cancel₀ _ hn.ne']
  have he' := he (2 * X) (by push_cast; exact hu)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he'
  rw [he', he X hl, ← mul_sub, block_identity] at hv
  obtain ⟨ha,hb⟩ := abs_lt.mp hv
  constructor
  · intro h
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hb
    linarith
  · rintro ⟨p,hp⟩
    have hterm (q : ℕ) (hq : q ∈ shiftSet X 2) : Real.log X / (2 * X) ≤ Real.log q / q := by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
      have h₁' : (X:ℝ) ≤ q := by exact_mod_cast h₁.le
      have h₂' : (q:ℝ) ≤ 2 * X := by exact_mod_cast h₂
      exact (div_le_div_of_nonneg_left hl.le (hx0.trans_le h₁') h₂').trans
        (div_le_div_of_nonneg_right (Real.log_le_log hx0 h₁') (by positivity))
    have hsum := (hterm p hp).trans (single_le_sum
      (f := fun q : ℕ => Real.log q / q)
      (fun q hq => (by positivity : 0 ≤ Real.log X / (2 * X)).trans (hterm q hq)) hp)
    linarith

end RiemannResearch.Analysis.TwinFreeMellinSupport
