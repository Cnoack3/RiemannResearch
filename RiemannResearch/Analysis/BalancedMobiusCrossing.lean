/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RoughCompanionMobius
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Exact signs at the balanced Möbius cutoff

Source: user-provided balanced Möbius question, following
RoughCompanionMobius.md, equation (1). Pair divisors across the cutoff
using a prime factor of the cofactor. No distribution assumption is
needed for the pairing or the necessary condition for positivity.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.RoughCompanionMobius
open OneOrdinate.RoughVaughan

/-- Divisors whose product with p crosses the cutoff. -/
def crossing (A u p : ℕ) : Finset ℕ :=
  u.divisors.filter fun d => ¬p ∣ d ∧ d ≤ A ∧ A < p * d

private theorem short_coeff (A u : ℕ) :
    coeff A u = (if u = 1 then (1 : ℝ) else 0) -
      ∑ d ∈ u.divisors, if d ≤ A then (μ d : ℝ) else 0 := by
  rw [coeff, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, coe_mul_zeta_apply, ArithmeticFunction.one_apply]
  simp [cut, sub_eq_add_neg]

/-- Sum over divisors containing p exactly once. Divisors containing
its square have zero Möbius weight. -/
private theorem divisible_sum {p u : ℕ} (hp : p.Prime) (hu : p ∣ u) (A : ℕ) :
    (∑ d ∈ u.divisors.filter (fun d => p ∣ d),
      if d ≤ A then (μ d : ℝ) else 0) =
    ∑ d ∈ u.divisors.filter (fun d => ¬p ∣ d),
      if p * d ≤ A then -(μ d : ℝ) else 0 := by
  let v := u.divisors.filter fun d => p ∣ d ∧ ¬p * p ∣ d
  have hv : v ⊆ u.divisors.filter (fun d => p ∣ d) := by
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
  have heq : (∑ d ∈ v, if d ≤ A then (μ d : ℝ) else 0) =
      (∑ d ∈ u.divisors.filter (fun d => p ∣ d), if d ≤ A then (μ d : ℝ) else 0) := by
    refine sum_subset hv ?_
    intro d hd hn
    have hsq : ¬ Squarefree d := by
      intro h
      exact hn (mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2,
        Nat.squarefree_iff_prime_squarefree.mp h p hp⟩)
    simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [← heq]
  symm
  refine sum_bij (fun d _ => p * d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hpd⟩ := mem_filter.mp hd
    obtain ⟨hdu, hn⟩ := Nat.mem_divisors.mp hd
    have hmul := (hp.coprime_iff_not_dvd.mpr hpd).mul_dvd_of_dvd_of_dvd hu hdu
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul, hn⟩, dvd_mul_right p d, ?_⟩
    rintro ⟨q,hq⟩
    exact hpd ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hq, mul_assoc])⟩
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro e he
    obtain ⟨he,hpe,hsq⟩ := mem_filter.mp he
    obtain ⟨d,rfl⟩ := hpe
    obtain ⟨hdu, hn⟩ := Nat.mem_divisors.mp he
    refine ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_trans (dvd_mul_left d p) hdu, hn⟩, ?_⟩, rfl⟩
    exact fun h => hsq (mul_dvd_mul_left p h)
  · intro d hd
    have hpd := (mem_filter.mp hd).2
    rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpd),
      moebius_apply_prime hp]
    simp

/-- Exact signed boundary identity, including repeated prime factors. -/
theorem coeff_crossing {p u : ℕ} (hp : p.Prime) (hu : p ∣ u) (A : ℕ) :
    coeff A u = -(∑ d ∈ crossing A u p, (μ d : ℝ)) := by
  have hne : u ≠ 1 := fun h => hp.not_dvd_one (h ▸ hu)
  rw [short_coeff, if_neg hne, zero_sub]
  congr 1
  rw [← sum_filter_add_sum_filter_not u.divisors (fun d => p ∣ d),
    divisible_sum hp hu, ← sum_add_distrib]
  have hsets : crossing A u p =
      (u.divisors.filter fun d => ¬p ∣ d).filter fun d => d ≤ A ∧ A < p * d := by
    ext d
    simp [crossing, and_assoc]
  rw [hsets, sum_filter (fun d => d ≤ A ∧ A < p * d)]
  refine sum_congr rfl fun d _ => ?_
  have hle : d ≤ p * d := by simpa using Nat.mul_le_mul_right d hp.one_le
  rcases le_or_gt (p*d) A with h|h
  · simp [h, hle.trans h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

/-- Each positive coefficient forces a negative crossing divisor
for every prime divisor of u. -/
theorem negative_crossing {p u A : ℕ} (hp : p.Prime) (hu : p ∣ u)
    (hc : 0 < coeff A u) :
    ∃ d ∈ crossing A u p, μ d = -1 := by
  rw [coeff_crossing hp hu] at hc
  by_contra! h
  have hn : 0 ≤ ∑ d ∈ crossing A u p, (μ d : ℝ) := by
    refine sum_nonneg fun d hd => ?_
    rcases moebius_eq_or d with hz|ho|hm
    · simp [hz]
    · simp [ho]
    · exact (h d hd hm).elim
  exact (not_lt.mpr (neg_nonpos.mpr hn)) hc

/-- The index u is the cofactor after removing a large prime power. -/
theorem prime_power_split (A B n : ℕ) :
    bilinear A B n = ∑ t ∈ n.divisorsAntidiagonal,
      if B < t.2 then coeff A t.1 * vonMangoldt t.2 else 0 := by
  rw [← tail_eq, tail, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  rcases le_or_gt t.2 B with h|h
  · simp [cut,h,not_lt.mpr h]
  · simp [cut,h,not_le.mpr h]

private theorem positive_term {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hh
  exact (not_lt.mpr (sum_nonpos hh)) h

/-- A positive row requires a large prime power and two distinct
small primes. The crossing product p*d is squarefree and exceeds A. -/
def HasCrossing (A B n : ℕ) : Prop :=
  ∃ u l p d : ℕ, u * l = n ∧ B < l ∧ IsPrimePow l ∧
    p.Prime ∧ p ≤ A ∧ p * d ∣ u ∧ ¬p ∣ d ∧ 1 < d ∧ d ≤ A ∧ A < p * d ∧ μ d = -1

theorem crossing_of_positive {A B n : ℕ} (ha : 1 ≤ A) (h : 0 < bilinear A B n) :
    HasCrossing A B n := by
  rw [prime_power_split] at h
  obtain ⟨⟨u,l⟩,ht,hp⟩ := positive_term h
  change 0 < (if B < l then coeff A u * vonMangoldt l else 0) at hp
  split at hp
  case isFalse => exact (lt_irrefl _ hp).elim
  case isTrue hl =>
    have hc : 0 < coeff A u := by
      by_contra! hn
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn vonMangoldt_nonneg)) hp
    have hv : 0 < vonMangoldt l := by
      by_contra! hn
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hn)) hp
    have hau : A < u := by
      by_contra! hn
      exact hc.ne' (coeff_zero hn)
    have hprime := Nat.minFac_prime (show u ≠ 1 by omega)
    obtain ⟨d,hd,hneg⟩ := negative_crossing hprime (Nat.minFac_dvd u) hc
    obtain ⟨hmem,hnd,hdA,hpd⟩ := mem_filter.mp hd
    obtain ⟨hdu,hu⟩ := Nat.mem_divisors.mp hmem
    have hd1 : 1 < d := by
      have h0 := Nat.pos_of_dvd_of_pos hdu (Nat.pos_of_ne_zero hu)
      have hne : d ≠ 1 := by intro he; simp [he] at hneg
      omega
    have hdv := (hprime.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd
      (Nat.minFac_dvd u) hdu
    exact ⟨u,l,u.minFac,d,(Nat.mem_divisorsAntidiagonal.mp ht).1,hl,
      vonMangoldt_pos_iff.mp hv,hprime,(Nat.minFac_le_of_dvd hd1 hdu).trans hdA,
      hdv,hnd,hd1,hdA,hpd,hneg⟩

/-- Retain the rows on which a positive contribution is possible. -/
def crossingRows (s : Finset ℕ) (A B : ℕ) : Finset ℕ := by
  classical
  exact s.filter fun m => HasCrossing A B (m - 2)

def credit (s : Finset ℕ) (A B : ℕ) : ℝ :=
  ∑ m ∈ s \ crossingRows s A B, -bilinear A B (m - 2)

theorem credit_nonneg (s : Finset ℕ) {A : ℕ} (ha : 1 ≤ A) (B : ℕ) :
    0 ≤ credit s A B := by
  classical
  refine sum_nonneg fun m hm => neg_nonneg.mpr ?_
  by_contra! h
  obtain ⟨hs,hout⟩ := mem_sdiff.mp hm
  exact hout (mem_filter.mpr ⟨hs, crossing_of_positive ha h⟩)

theorem signed_split (s : Finset ℕ) (A B : ℕ) :
    balancedSum s A B =
      balancedSum (crossingRows s A B) A B - credit s A B := by
  classical
  have hs : crossingRows s A B ⊆ s := filter_subset _ _
  unfold balancedSum credit
  rw [sum_neg_distrib, sub_neg_eq_add, add_comm, sum_sdiff hs]

theorem crossing_bound (s : Finset ℕ) {A : ℕ} (ha : 1 ≤ A) (B : ℕ) :
    balancedSum s A B ≤ balancedSum (crossingRows s A B) A B := by
  rw [signed_split s A B]
  exact sub_le_self _ (credit_nonneg s ha B)

/-- Short part including the rectangular correction. -/
def net (s : Finset ℕ) (A : ℕ) := shortSum s A - correction s A A

theorem net_identity (s : Finset ℕ) (A : ℕ) (hs : ∀ m ∈ s, A < m - 2) :
    net s A + balancedSum s A A = ∑ m ∈ s, vonMangoldt (m - 2) := by
  rw [net, ← mass_identity s A, window_identity s A A A hs]
  linarith

/-- Cut on the predecessor as well as the companion. -/
def screened (X Z : ℕ) : Finset ℕ :=
  (companions X).filter fun m => Z ≤ (m - 2).minFac ∧ Squarefree (m - 2)

theorem screened_sub (X Z : ℕ) : screened X Z ⊆ companions X := filter_subset _ _

theorem retained {X Z m : ℕ} (hz : Z ≤ X) (hm : m ∈ companions X) (hp : (m - 2).Prime) :
    m ∈ screened X Z := by
  have h := predecessor_large (mem_filter.mp hm).1
  refine mem_filter.mpr ⟨hm, ?_, hp.squarefree⟩
  rw [hp.minFac_eq]
  omega

def omitted (X Z : ℕ) : ℝ :=
  ∑ m ∈ companions X \ screened X Z, vonMangoldt (m - 2)

/-- The loss arising from sieving a second time comes only from proper powers. -/
theorem omitted_le {X Z : ℕ} (hz : Z ≤ X) : omitted X Z ≤ properMass X := by
  unfold omitted properMass
  calc
    _ = ∑ m ∈ companions X \ screened X Z,
          if (m - 2).Prime then 0 else vonMangoldt (m - 2) := by
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨hc,hn⟩ := mem_sdiff.mp hm
        rw [if_neg (fun h => hn (retained hz hc h))]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun m _ _ => ?_
        split
        · exact le_rfl
        · exact vonMangoldt_nonneg

theorem screen_identity {X A U : ℕ} (Z : ℕ) (ha : A ≤ X) (hu : U ≤ X) :
    balancedSum (companions X) A A =
      balancedSum (screened X Z) U U + net (screened X Z) U -
        net (companions X) A + omitted X Z := by
  have hs : ∀ m ∈ companions X, X < m - 2 :=
    fun _ hm => predecessor_large (mem_filter.mp hm).1
  have h₁ := net_identity (companions X) A (fun m hm => ha.trans_lt (hs m hm))
  have h₂ := net_identity (screened X Z) U
    (fun m hm => hu.trans_lt (hs m (screened_sub X Z hm)))
  have h₃ : omitted X Z + (∑ m ∈ screened X Z, vonMangoldt (m - 2)) =
      ∑ m ∈ companions X, vonMangoldt (m - 2) :=
    sum_sdiff (screened_sub X Z)
  linarith only [h₁,h₂,h₃]

/-- Finite one-sided transfer that leaves the credit from all
noncrossing rows available. -/
theorem screen_upper {X A U Z : ℕ} (ha : A ≤ X) (hu : U ≤ X) (hz : Z ≤ X) :
    balancedSum (companions X) A A ≤
      balancedSum (crossingRows (screened X Z) U U) U U -
        credit (screened X Z) U U + net (screened X Z) U -
        net (companions X) A + properMass X := by
  rw [screen_identity Z ha hu, signed_split (screened X Z) U U]
  exact add_le_add le_rfl (omitted_le hz)

/-- An upper sieve and a lower bound for the short term suffice
for a strict bound below one half. H is S * X / log X. -/
theorem balanced_ceiling {X A : ℕ} {H S : ℝ} (ha : A ≤ X) (hH : 0 < H)
    (hc : Real.log (2 * X : ℕ) * ((candidates X).card : ℝ) ≤ (354596 / 100000 : ℝ) * H)
    (hm : (236736 / 100000 : ℝ) * H ≤ S * ((companions X).card : ℝ))
    (hp : properMass X ≤ (1 / 10000 : ℝ) * H)
    (hi : S * ((companions X).card : ℝ) - (1 / 10000 : ℝ) * H ≤ net (companions X) A) :
    balancedSum (companions X) A A < (498 / 1000 : ℝ) * (S * ((companions X).card : ℝ)) := by
  have hs : ∀ m ∈ companions X, A < m - 2 :=
    fun _ hm => ha.trans_lt (predecessor_large (mem_filter.mp hm).1)
  have h := sieve_ceiling A X
  rw [window_identity _ A A A hs] at h
  unfold net at hi
  linarith only [h,hc,hm,hp,hi,hH]

/-- Transfer to 0.30 in the original normalization from a 0.2965
bound after the second sieve. This includes both the short-term
difference and all omitted powers in the error allowance. -/
theorem original_of_screened (A U Z : ℕ → ℕ) (S : ℝ)
    (hbase : ∃ N : ℕ, ∀ X ≥ N, A X ≤ X ∧ U X ≤ X ∧ Z X ≤ X ∧
      net (screened X (Z X)) (U X) - net (companions X) (A X) + properMass X ≤
        (35 / 10000 : ℝ) * (S * ((companions X).card : ℝ)))
    (hsigned : cofinalUpper (fun X => balancedSum (screened X (Z X)) (U X) (U X))
      (fun X => S * ((companions X).card : ℝ)) (2965 / 10000)) :
    cofinalUpper (fun X => balancedSum (companions X) (A X) (A X))
      (fun X => S * ((companions X).card : ℝ)) (3 / 10) := by
  obtain ⟨M,hM⟩ := hbase
  intro ε he N
  obtain ⟨X,hX,ht⟩ := hsigned ε he (N + M)
  obtain ⟨ha,hu,hz,hc⟩ := hM X (by omega)
  refine ⟨X,by omega,?_⟩
  change balancedSum (companions X) (A X) (A X) ≤
    (3 / 10 + ε) * (S * ((companions X).card : ℝ))
  rw [screen_identity (Z X) ha hu]
  linarith only [ht,hc,omitted_le hz]

/-- For infinitude the screened sum itself may use 0.30. The
signed estimate is an input, as are the analytic sieve bounds. -/
theorem twins_of_screened (U Z : ℕ → ℕ) (S : ℝ) (H : ℕ → ℝ)
    (hbase : ∃ N : ℕ, ∀ X ≥ N, U X ≤ X ∧ Z X ≤ X ∧ 0 < H X ∧
      (3105 / 1000 : ℝ) * H X ≤ Real.log X * ((candidates X).card : ℝ) ∧
      Real.log X * ((exceptional X).card : ℝ) ≤ (43 / 10000 : ℝ) * H X ∧
      S * ((companions X).card : ℝ) ≤ (237 / 100 : ℝ) * H X ∧
      net (screened X (Z X)) (U X) + properMass X ≤
        (10035 / 10000 : ℝ) * (S * ((companions X).card : ℝ)))
    (hsigned : cofinalUpper (fun X => balancedSum (screened X (Z X)) (U X) (U X))
      (fun X => S * ((companions X).card : ℝ)) (3 / 10)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨M,hM⟩ := hbase
  intro N
  obtain ⟨X,hX,ht⟩ := hsigned (1 / 10000) (by positivity) (N + M + 1)
  obtain ⟨hu,hz,hh,hc,he,hm,hi⟩ := hM X (by omega)
  have hx : 0 < X := by omega
  have h := balanced_margin hx (U X) (U X) hu
  rw [screen_identity (Z X) hu hu] at h
  unfold net at h hi
  have hp : 0 < Real.log X * ((twins X).card : ℝ) := by
    linarith only [h,ht,hh,hc,he,hm,hi,omitted_le hz]
  have hne : (twins X).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hp
    simp at hp
  obtain ⟨m, hmem⟩ := hne
  obtain ⟨hcan, hprime⟩ := mem_filter.mp hmem
  obtain ⟨hr, hpred⟩ := mem_filter.mp hcan
  have hw := predecessor_large hr
  refine ⟨m - 2, by omega, hpred, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)]

run_cmd do
  for decl in [``coeff_crossing,
      ``negative_crossing,
      ``prime_power_split,
      ``crossing_of_positive,
      ``credit_nonneg,
      ``signed_split,
      ``crossing_bound,
      ``net_identity,
      ``screened_sub,
      ``retained,
      ``omitted_le,
      ``screen_identity,
      ``screen_upper,
      ``balanced_ceiling,
      ``original_of_screened,
      ``twins_of_screened] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.RoughCompanionMobius
