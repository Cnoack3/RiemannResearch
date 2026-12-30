/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinVaughanFibers
import RiemannResearch.Analysis.ShortDivisorCalibration
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Long Möbius divisors on rough composite companions

Source: user-provided argument, Twin_Prime_Infinitude.pdf, pp. 7–9, (7)–(11).
The convolution method is Vaughan's identity, as in Tao, 254A Notes 3,
Lemma 18. See also the alternative grouping in TwinVaughanFibers.
https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/

We retain the exact rectangular correction when removing small cofactors.
The signs in the remaining two large variables are essential. No claim of
a bound on that bilinear sum from zero locations is made here.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.RoughCompanionMobius
open OneOrdinate.RoughVaughan

/-- Logarithmic divisor row through D. -/
def initial (D n : ℕ) : ℝ := (cut D (moebius : AF) * ArithmeticFunction.log) n

/-- Equation (9), long part indexed by the predecessor n. -/
def remainder (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if D < d then (μ d : ℝ) * (Real.log n - Real.log d) else 0

/-- Coefficient of the congruence m ≡ 2 mod e. -/
def weight (A B : ℕ) : AF := cut A (moebius : AF) * cut B vonMangoldt

/-- Both factors are long. The second factor is weighted by the sum
of the von Mangoldt function over its divisors strictly above B. -/
def bilinear (A B n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal,
    if A < p.1 ∧ B < p.2 then (μ p.1 : ℝ) * largeWeight B p.2 else 0

theorem initial_eq (D n : ℕ) :
    initial D n = ∑ d ∈ n.divisors, if d ≤ D then
      (μ d : ℝ) * (Real.log n - Real.log d) else 0 := by
  rw [initial, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun i j => cut D (moebius : AF) i * ArithmeticFunction.log j]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
  have hd0 : (d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)).ne'
  rw [log_apply, Nat.cast_div hdn hd0, Real.log_div (Nat.cast_ne_zero.mpr hn) hd0]
  by_cases h : d ≤ D <;> simp [cut, h]

theorem exact_split (D n : ℕ) :
    initial D n + remainder D n = vonMangoldt n := by
  rw [initial_eq, remainder]
  simpa only [Nat.cast_le, Nat.cast_lt] using
    ShortDivisorCalibration.sharp_split n (D : ℝ)

theorem large_eq (B r : ℕ) :
    ((vonMangoldt - cut B vonMangoldt) * (zeta : AF)) r = largeWeight B r := by
  rw [coe_mul_zeta_apply, largeWeight]
  refine sum_congr rfl fun d _ => ?_
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  rcases le_or_gt d B with h | h
  · simp [cut, h, not_lt.mpr h]
  · simp [cut, h, not_le.mpr h]

theorem tail_eq (A B n : ℕ) : tail A B n = bilinear A B n := by
  rw [tail, coeff_eq, mul_assoc, mul_comm (zeta : AF), ArithmeticFunction.mul_apply, bilinear]
  refine sum_congr rfl fun p _ => ?_
  rw [large_eq, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  by_cases h : A < p.1
  · by_cases k : B < p.2
    · simp [cut, h, k, not_le.mpr h]
    · have hz : largeWeight B p.2 = 0 := by
        refine sum_eq_zero fun d hd => if_neg (not_lt.mpr ?_)
        obtain ⟨hdp, hp⟩ := Nat.mem_divisors.mp hd
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hdp).trans (not_lt.mp k)
      simp [hz, k]
  · simp [cut, h, not_lt.mp h]

theorem weight_support {A B e : ℕ} (he : A * B < e) : weight A B e = 0 := by
  rw [weight, ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 ≤ A
  · have hb : ¬ p.2 ≤ B := fun hb => (not_le.mpr he) (h ▸ Nat.mul_le_mul ha hb)
    simp [cut, hb]
  · simp [cut, ha]

theorem weight_bound (A B e : ℕ) : |weight A B e| ≤ Real.log e := by
  rw [weight, ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ((zeta : AF) * vonMangoldt) e = Real.log e := by
    rw [mul_comm, vonMangoldt_mul_zeta, log_apply]
  rw [← he, ArithmeticFunction.mul_apply]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h0 : p.1 ≠ 0 := by intro h; simp [h] at hp1; exact hp2 hp1.symm
  have hm : |(μ p.1 : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := p.1))
  have hn : 0 ≤ vonMangoldt p.2 := vonMangoldt_nonneg
  by_cases ha : p.1 ≤ A
  · by_cases hb : p.2 ≤ B
    · simpa [cut, ha, hb, h0, abs_mul, abs_of_nonneg hn] using mul_le_of_le_one_left hn hm
    · simp [cut, hb, h0, hn]
  · simp [cut, ha, h0, hn]

/-- Exact transfer. No relation between D and A is necessary. -/
theorem row_identity (D A B n : ℕ) (hn : B < n) :
    remainder D n = bilinear A B n + (initial A n - initial D n) -
      ∑ e ∈ n.divisors, weight A B e := by
  have h := split_at (A := A) hn
  rw [tail_eq, shortPart, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, coe_mul_zeta_apply] at h
  change vonMangoldt n = initial A n + -(∑ e ∈ n.divisors, weight A B e) +
    bilinear A B n at h
  linarith only [h, exact_split D n]

/-- Upper partners with predecessor divisible by e. -/
def hits (s : Finset ℕ) (e : ℕ) : ℝ :=
  ∑ m ∈ s, if e ∣ m - 2 then (1 : ℝ) else 0

def correction (s : Finset ℕ) (A B : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 (A * B), weight A B e * hits s e

/-- The short correction uses only progressions up to A * B. -/
theorem progression_identity (s : Finset ℕ) (A B : ℕ)
    (hs : ∀ m ∈ s, B < m - 2) :
    (∑ m ∈ s, ∑ e ∈ (m - 2).divisors, weight A B e) = correction s A B := by
  unfold correction hits
  simp only [mul_sum]
  rw [sum_comm (s := Icc 1 (A * B))]
  refine sum_congr rfl fun m hm => ?_
  have hn : m - 2 ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le B) (hs m hm))
  let v := (Icc 1 (A * B)).filter fun e => e ∣ m - 2
  have hv : v ⊆ (m - 2).divisors := by
    intro e he
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, hn⟩
  have heq : (∑ e ∈ v, weight A B e) = ∑ e ∈ (m - 2).divisors, weight A B e := by
    refine sum_subset hv ?_
    intro e he hnmem
    have hd := (Nat.mem_divisors.mp he).1
    apply weight_support
    by_contra! h
    exact hnmem (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), h⟩, hd⟩)
  rw [← heq]
  simp [v, sum_filter]

/-- Any arithmetic progression model can be inserted, preserving the sign. -/
theorem correction_error (s : Finset ℕ) (A B : ℕ) (M : ℕ → ℝ) :
    |correction s A B - ∑ e ∈ Icc 1 (A * B), weight A B e * M e| ≤
      ∑ e ∈ Icc 1 (A * B), Real.log e * |hits s e - M e| := by
  rw [correction, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (weight_bound A B e) (abs_nonneg _)

def longSum (s : Finset ℕ) (D : ℕ) := ∑ m ∈ s, remainder D (m - 2)
def shortSum (s : Finset ℕ) (D : ℕ) := ∑ m ∈ s, initial D (m - 2)
def balancedSum (s : Finset ℕ) (A B : ℕ) := ∑ m ∈ s, bilinear A B (m - 2)

/-- Signed equality before estimating either term. -/
theorem window_identity (s : Finset ℕ) (D A B : ℕ) (hs : ∀ m ∈ s, B < m - 2) :
    longSum s D = balancedSum s A B + (shortSum s A - shortSum s D) -
      correction s A B := by
  rw [← progression_identity s A B hs, longSum, balancedSum, shortSum, shortSum,
    ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m hm => row_identity D A B (m - 2) (hs m hm)

/-- Transfer an upper bound without taking absolute values on the long sum. -/
theorem upper_transfer (s : Finset ℕ) (D A B : ℕ) (hs : ∀ m ∈ s, B < m - 2)
    (M : ℕ → ℝ) :
    longSum s D ≤ balancedSum s A B + (shortSum s A - shortSum s D) -
      (∑ e ∈ Icc 1 (A * B), weight A B e * M e) +
      ∑ e ∈ Icc 1 (A * B), Real.log e * |hits s e - M e| := by
  rw [window_identity s D A B hs]
  linarith only [(abs_le.mp (correction_error s A B M)).1]

/-- Integer test for the roughness threshold (3X)^(1/6). -/
def rough (X : ℕ) : Finset ℕ :=
  (Ioc (X + 2) (2 * X + 2)).filter fun m => 3 * X ≤ m.minFac ^ 6

/-- The composite list of the note. Index by the upper partner. -/
def companions (X : ℕ) : Finset ℕ :=
  (rough X).filter fun m => ¬ m.Prime ∧ m.primeFactorsList.length ≤ 4

def candidates (X : ℕ) : Finset ℕ :=
  (rough X).filter fun m => (m - 2).Prime

/-- Composite candidates outside the list. A separate sieve bound
can be used here without estimating a prime-pair count. -/
def exceptional (X : ℕ) : Finset ℕ :=
  (candidates X).filter fun m => ¬ m.Prime ∧ m ∉ companions X

def twins (X : ℕ) : Finset ℕ := (candidates X).filter Nat.Prime

theorem predecessor_large {X m : ℕ} (hm : m ∈ rough X) : X < m - 2 := by
  have h := (mem_Ioc.mp (mem_filter.mp hm).1).1
  omega

theorem mass_identity (s : Finset ℕ) (D : ℕ) :
    shortSum s D + longSum s D = ∑ m ∈ s, vonMangoldt (m - 2) := by
  rw [shortSum, longSum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => exact_split _ _

/-- One-sided prime detection with every proper prime power kept
on the upper-bound side. -/
theorem count_bound {X : ℕ} (hx : 0 < X) (D : ℕ) :
    Real.log X * ((candidates X).card : ℝ) ≤
      Real.log X * ((twins X).card : ℝ) +
      Real.log X * ((exceptional X).card : ℝ) +
      (shortSum (companions X) D + longSum (companions X) D) := by
  rw [mass_identity]
  have hle : (∑ m ∈ candidates X,
      if m ∈ companions X then vonMangoldt (m - 2) else 0) ≤
      ∑ m ∈ companions X, vonMangoldt (m - 2) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_filter.mp hm).2)
      (fun _ _ _ => vonMangoldt_nonneg)
  refine le_trans ?_ (add_le_add le_rfl hle)
  have hcard (s : Finset ℕ) :
      Real.log X * (s.card : ℝ) = ∑ _m ∈ s, Real.log X := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard, hcard, hcard, twins, exceptional, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hr, hp⟩ := mem_filter.mp hm
  have hlog : Real.log X ≤ Real.log (m - 2 : ℕ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (predecessor_large hr).le)
  rw [vonMangoldt_apply_prime hp]
  by_cases ht : m.Prime
  · have hc : m ∉ companions X := fun h => (mem_filter.mp h).2.1 ht
    simp [ht, hc]
  · by_cases hc : m ∈ companions X
    · simpa [ht, hc] using hlog
    · simp [ht, hc]

/-- A finite lower bound that uses the signed bilinear sum itself.
The support of its separate correction is at most A * B. -/
theorem balanced_margin {X : ℕ} (hx : 0 < X) (A B : ℕ) (hb : B ≤ X) :
    Real.log X * ((candidates X).card : ℝ) -
      Real.log X * ((exceptional X).card : ℝ) -
      shortSum (companions X) A + correction (companions X) A B -
      balancedSum (companions X) A B ≤ Real.log X * ((twins X).card : ℝ) := by
  have hs : ∀ m ∈ companions X, B < m - 2 :=
    fun _ hm => lt_of_le_of_lt hb (predecessor_large (mem_filter.mp hm).1)
  have h := count_bound hx A
  rw [window_identity _ A A B hs] at h
  linarith only [h]

private theorem extract_twin {N X : ℕ} (hn : N < X)
    (hp : 0 < Real.log X * ((twins X).card : ℝ)) :
    ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  have hne : (twins X).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty.mp hnone] at hp
    simp at hp
  obtain ⟨m, hmem⟩ := hne
  obtain ⟨hcan, hprime⟩ := mem_filter.mp hmem
  obtain ⟨hr, hpred⟩ := mem_filter.mp hcan
  have hw := predecessor_large hr
  refine ⟨m - 2, by omega, hpred, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)]

/-- The numerical margins are slightly rounded outwards. For example
a liminf of at most 3/10 for the signed term allows 301/1000 cofinally.
All analytic estimates are explicit hypotheses. The common scale H
is S * X / log X in the application. -/
theorem twins_of_balanced_bound (A B : ℕ → ℕ) (S : ℝ) (H : ℕ → ℝ)
    (hbase : ∃ N : ℕ, ∀ X ≥ N, B X ≤ X ∧ 0 < H X ∧
      (310 / 100 : ℝ) * H X ≤ Real.log X * ((candidates X).card : ℝ) ∧
      Real.log X * ((exceptional X).card : ℝ) ≤ (5 / 1000 : ℝ) * H X ∧
      S * ((companions X).card : ℝ) ≤ (237 / 100 : ℝ) * H X ∧
      shortSum (companions X) (A X) - correction (companions X) (A X) (B X) ≤
        S * ((companions X).card : ℝ) + (1 / 1000 : ℝ) * H X)
    (hsigned : ∀ N : ℕ, ∃ X ≥ N,
      balancedSum (companions X) (A X) (B X) ≤
        (301 / 1000 : ℝ) * (S * ((companions X).card : ℝ))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨N₀, h₀⟩ := hbase
  intro N
  obtain ⟨X, hX, hs⟩ := hsigned (N₀ + N + 1)
  obtain ⟨hb, hh, hc, he, hm, ht⟩ := h₀ X (by omega)
  have hx : 0 < X := by omega
  have h := balanced_margin hx (A X) (B X) hb
  have hp : 0 < Real.log X * ((twins X).card : ℝ) := by
    linarith only [h, hh, hc, he, hm, ht, hs]
  exact extract_twin (show N < X by omega) hp

/-- Cofinal upper bound test in the sense of (11), with no division
by zero. For positive eventual scale this says liminf f / scale ≤ c. -/
def cofinalUpper (f scale : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N, f X ≤ (c + ε) * scale X

/-- The same signed target after removing the two short ranges.
The only asymptotic input is the error for short progressions. -/
theorem balanced_iff (D A B : ℕ → ℕ) (S c : ℝ)
    (herr : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, B X ≤ X ∧
      |shortSum (companions X) (A X) - shortSum (companions X) (D X) -
        correction (companions X) (A X) (B X)| ≤
        ε * (S * ((companions X).card : ℝ))) :
    cofinalUpper (fun X => longSum (companions X) (D X))
        (fun X => S * ((companions X).card : ℝ)) c ↔
    cofinalUpper (fun X => balancedSum (companions X) (A X) (B X))
        (fun X => S * ((companions X).card : ℝ)) c := by
  constructor <;> intro h ε hε N
  all_goals
    have he := half_pos hε
    obtain ⟨M, hm⟩ := herr _ he
    obtain ⟨X, hx, hu⟩ := h _ he (N + M)
    obtain ⟨hb, hr⟩ := hm X (by omega)
    have hs : ∀ m ∈ companions X, B X < m - 2 :=
      fun _ ha => lt_of_le_of_lt hb (predecessor_large (mem_filter.mp ha).1)
    have hw := window_identity (companions X) (D X) (A X) (B X) hs
    obtain ⟨hl, hv⟩ := abs_le.mp hr
    refine ⟨X, by omega, ?_⟩
    linarith only [hw, hu, hl, hv]

/-- Direct transfer of (11) using the weaker sieve estimates in the
original note. D is arbitrary, in particular the integer sixteenth root. -/
theorem twins_of_eleven (D : ℕ → ℕ) (S : ℝ) (H : ℕ → ℝ)
    (hbase : ∃ N : ℕ, ∀ X ≥ N, 0 < H X ∧
      (277 / 100 : ℝ) * H X ≤ Real.log X * ((candidates X).card : ℝ) ∧
      Real.log X * ((exceptional X).card : ℝ) ≤ (57 / 1000 : ℝ) * H X ∧
      S * ((companions X).card : ℝ) ≤ (24 / 10 : ℝ) * H X ∧
      shortSum (companions X) (D X) ≤
        S * ((companions X).card : ℝ) + (1 / 1000 : ℝ) * H X)
    (h11 : cofinalUpper (fun X => longSum (companions X) (D X))
        (fun X => S * ((companions X).card : ℝ)) (1 / 8)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨N₀, h₀⟩ := hbase
  intro N
  obtain ⟨X, hX, hs⟩ := h11 (1 / 1000) (by positivity) (N₀ + N + 1)
  obtain ⟨hh, hc, he, hm, ht⟩ := h₀ X (by omega)
  have hx : 0 < X := by omega
  have h := count_bound hx (D X)
  apply extract_twin (show N < X by omega)
  linarith only [h, hh, hc, he, hm, ht, hs]

/-- The contribution of nonprime predecessors, including all proper powers. -/
def properMass (X : ℕ) : ℝ :=
  ∑ m ∈ companions X, if (m - 2).Prime then 0 else vonMangoldt (m - 2)

/-- Upper sieve comparison for the long signed sum, with the
prime-power error left in place. -/
theorem sieve_ceiling (D X : ℕ) :
    longSum (companions X) D ≤
      Real.log (2 * X : ℕ) * ((candidates X).card : ℝ) + properMass X -
      shortSum (companions X) D := by
  have h₁ : (∑ m ∈ companions X, if (m - 2).Prime then vonMangoldt (m - 2) else 0) ≤
      Real.log (2 * X : ℕ) * ((candidates X).card : ℝ) := by
    rw [← sum_filter]
    have hsub : ((companions X).filter fun m => (m - 2).Prime) ⊆ candidates X := by
      intro m hm
      obtain ⟨hc,hp⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hp⟩
    calc
      _ ≤ ∑ _m ∈ (companions X).filter (fun m => (m - 2).Prime),
          Real.log (2 * X : ℕ) := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨hc,hp⟩ := mem_filter.mp hm
        have hr := (mem_filter.mp hc).1
        have hmx := (mem_Ioc.mp (mem_filter.mp hr).1).2
        rw [vonMangoldt_apply_prime hp]
        exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
          (Nat.cast_le.mpr (by omega : m - 2 ≤ 2 * X))
      _ ≤ ∑ _m ∈ candidates X, Real.log (2 * X : ℕ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.log_natCast_nonneg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have h₃ : shortSum (companions X) D + longSum (companions X) D =
      (∑ m ∈ companions X, if (m - 2).Prime then vonMangoldt (m - 2) else 0) +
        properMass X := by
    rw [mass_identity, properMass, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    split <;> simp
  linarith only [h₁, h₃]

/-- A weaker one-sided estimate from distribution and sieve inputs.
Here H = S * X / log X. No cancellation assumption on the long sum
or prime-pair estimate occurs among the hypotheses. -/
theorem weak_upper {X D : ℕ} {H S : ℝ} (hH : 0 < H)
    (hc : Real.log (2 * X : ℕ) * ((candidates X).card : ℝ) ≤ (3633 / 1000 : ℝ) * H)
    (hm : (2365 / 1000 : ℝ) * H ≤ S * ((companions X).card : ℝ))
    (hp : properMass X ≤ (1 / 1000 : ℝ) * H)
    (hi : S * ((companions X).card : ℝ) - (1 / 1000 : ℝ) * H ≤
      shortSum (companions X) D) :
    longSum (companions X) D < (54 / 100 : ℝ) * (S * ((companions X).card : ℝ)) := by
  linarith only [sieve_ceiling D X, hc, hm, hp, hi, hH]

run_cmd do
  for decl in [``initial_eq,
      ``exact_split,
      ``large_eq,
      ``tail_eq,
      ``weight_support,
      ``weight_bound,
      ``row_identity,
      ``progression_identity,
      ``correction_error,
      ``window_identity,
      ``upper_transfer,
      ``predecessor_large,
      ``mass_identity,
      ``count_bound,
      ``balanced_margin,
      ``twins_of_balanced_bound,
      ``balanced_iff,
      ``twins_of_eleven,
      ``sieve_ceiling,
      ``weak_upper] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.RoughCompanionMobius
