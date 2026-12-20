/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLiouvillePowers
import RiemannResearch.Analysis.TwinLiouvilleVote
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinSieveGram
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A two-form sieve for repeated factors of shifted primes

The first-power charge leaves a positive excess only on screened rows
with a repeated prime. Sieve a and q²a−2 together without requiring a
to be prime. The exact signed credit in oddSurvivor_expansion is unchanged.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {x L : ℝ} {w z u v M R D q : ℕ} {y : ℕ → ℝ}

/-- A screened row whose partner is a multiple of q². -/
def screenedSquareRows (x : ℝ) (w q : ℕ) : Finset ℕ :=
  (survivorRows x w).filter (fun p => q * q ∣ p + 2)

/-- Uniform in the prime q above w. The cofactor can have any multiplicity. -/
theorem screenedSquareRows_bound (hr : 2 ≤ R) (hw : R ≤ w)
    (hq : q.Prime) (hqw : w < q) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    ((screenedSquareRows x w q).card : ℝ) ≤
      64 * ↑(M / (q*q)) / (Real.log R)^2 +
      2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  classical
  let T := pairSurvivors q R (M / (q*q))
  have hs : screenedSquareRows x w q ⊆ T.image (fun i => q*q*(i+1)-2) := by
    intro p hp
    obtain ⟨hs,a,he⟩ := mem_filter.mp hp
    obtain ⟨hp',hk⟩ := mem_filter.mp hs
    have hpp : p.Prime := (mem_filter.mp hp').2
    have ha : 1 ≤ a := by
      by_contra! h
      simp [show a = 0 by omega] at he
    have hq0 := hq.pos
    have hj : a ≤ M / (q*q) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_comm a, ← he]
      exact hn p hp'
    have hpR : R < p := by
      have h3 : 3 ≤ q := by omega
      have h1 := Nat.mul_le_mul_left q h3
      have h2 := Nat.le_mul_of_pos_right (q*q) ha
      omega
    have he' : q*q*(a-1+1)-2 = p := by rw [Nat.sub_add_cancel ha, ← he]; omega
    refine mem_image.mpr ⟨a-1, mem_pairSurvivors.mpr ⟨mem_range.mpr (by omega),?_⟩,he'⟩
    intro d hd
    have hdR := (mem_Icc.mp hd).2
    apply eq_empty_iff_forall_notMem.mpr
    intro k hh
    obtain ⟨hi,_,h⟩ := mem_filter.mp hh
    obtain ⟨h2,hkd⟩ := mem_Icc.mp hi
    rw [he', Nat.sub_add_cancel ha] at h
    rcases h with h | h
    · have hkp := Nat.minFac_prime (show k ≠ 1 by omega)
      have hkn : k ∣ p + 2 := by rw [he]; exact h.trans (dvd_mul_left _ _)
      have hg := survivor_factor_gt hk hkp ((Nat.minFac_dvd k).trans hkn)
      have := Nat.le_of_dvd (show 0 < k by omega) (Nat.minFac_dvd k)
      omega
    · rcases hpp.eq_one_or_self_of_dvd k h with h | h <;> omega
  exact pair_count_log_bound hr (pairGram_le_weight hq (hw.trans_lt hqw))
    (pair_survivor_sieve sieveWeight hq.two_le (fun _ => 1)
      (fun _ _ _ => sieveWeight_bound _ _) ((card_le_card hs).trans card_image_le))

/-- Sum over roots in a dyadic band. The radius R is independent of the endpoint. -/
theorem screenedSquareRows_band (hr : 2 ≤ R) (hw : R ≤ w)
    (hd : v = w * 2 ^ D) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (∑ q ∈ band w v, ((screenedSquareRows x w q).card : ℝ)) ≤
      Real.log 4 / Real.log w *
        (2 * (64 * (M : ℝ) / (Real.log R)^2) / w +
          2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 * v) := by
  refine band_reciprocal_bound (hr.trans hw) hd _
    (A := 64 * (M : ℝ) / (Real.log R)^2)
    (B := 2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4)
    (by positivity) (by positivity) ?_
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
  have hj : (↑(M / (q*q)) : ℝ) ≤ (M : ℝ) / (q : ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), sq]
    exact_mod_cast Nat.div_mul_le_self M (q*q)
  refine (screenedSquareRows_bound hr hw hp (mem_Ioc.mp hi).1 hn).trans
    (add_le_add ?_ le_rfl)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj
    (by norm_num : (0 : ℝ) ≤ 64)) (by positivity : 0 ≤ (Real.log R)^2)).trans_eq ?_
  ring

/-- Only repeated primes up to the charge cutoff enter the support. -/
def repeatSupport (x : ℝ) (w u : ℕ) : Finset ℕ :=
  (band w u).biUnion (screenedSquareRows x w)

private lemma active_row {p : ℕ} (hu : 0 < u) (hL : 0 < L)
    (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hy : 0 ≤ y p ∧ y p ≤ 1)
    (he : 0 < excess (oddSurvivor z (logReading u L y)) p) :
    hits w p = 0 ∧ hits z p = 0 ∧ excess (oddSurvivor z (logReading u L y)) p ≤ 1 := by
  have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  have hpos : 0 < oddSurvivor z (logReading u L y) p - primeBit (p + 2) := by
    exact (lt_max_iff.mp he).resolve_right (lt_irrefl _)
  have ht := hb.trans_lt (sub_pos.mp hpos)
  unfold oddSurvivor at ht
  split at ht
  · rename_i h
    have hdef : factorCharge u (p + 2) < L := by
      unfold logReading at ht
      have h' := pos_of_mul_pos_right ht hy.1
      exact (div_lt_one hL).mp (sub_pos.mp h')
    have hk : hits w p = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hi,hp,had⟩ := mem_filter.mp ha
      have haw := (mem_Icc.mp hi).2
      rcases hw with hw | hw
      · exact (survivor_factor_gt h.1 hp had).not_ge (haw.trans hw)
      · exact (factorCharge_deficit_rough hu hw hdef hp had).not_ge haw
    refine ⟨hk,h.1,?_⟩
    have htop : logReading u L y p ≤ y p :=
      mul_le_of_le_one_right hy.1 (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))
    rw [excess,max_eq_left hpos.le,oddSurvivor,if_pos h]
    exact (sub_le_self _ hb).trans (htop.trans hy.2)
  · exact (lt_irrefl _ ht).elim

private lemma active_support {p : ℕ} (hp : p ∈ primeRows x)
    (hk : hits w p = 0) (hz : hits z p = 0)
    (he : 0 < excess (oddSurvivor z (logReading u L y)) p)
    (hfull : excess (liouvilleVote z u L y) p ≤ 0) :
    p ∈ repeatSupport x w u := by
  by_contra h
  have hzero (q : ℕ) (hq : q ∈ band z u) : extraCopies q (p + 2) = 0 := by
    obtain ⟨hi,hqp⟩ := mem_filter.mp hq
    have hf : (p + 2).factorization q ≤ 1 := by
      by_contra! hh
      have hd : q*q ∣ p + 2 := by
        rw [← pow_two]
        exact (hqp.pow_dvd_iff_le_factorization (by omega : p + 2 ≠ 0)).mpr hh
      have hwq := survivor_factor_gt hk hqp ((dvd_mul_right q q).trans hd)
      apply h
      exact mem_biUnion.mpr ⟨q,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hwq,(mem_Ioc.mp hi).2⟩,hqp⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hk⟩,hd⟩⟩
    simp [extraCopies,Nat.sub_eq_zero_of_le hf]
  have hc := occurrenceCharge_survivor hz u
  rw [sum_eq_zero (fun q hq => by rw [hzero q hq, zero_mul]),sub_eq_zero] at hc
  apply he.not_ge
  simpa only [excess,liouvilleVote,hc,oddSurvivor,logReading] using hfull

/-- Exact support restriction for the positive excess. The effective cutoff
can come either from the original screen or from the charge deficit. -/
theorem oddSurvivor_cost_support (hu : 0 < u) (hL : 0 < L)
    (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) =
      ∑ p ∈ repeatSupport x w u, excess (oddSurvivor z (logReading u L y)) p := by
  have hf := liouvilleVote_cost_zero z hu hL hn hy
  have hs : repeatSupport x w u ⊆ primeRows x := by
    intro p hp
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  symm
  apply sum_subset hs
  intro p hp h
  have h0 : excess (liouvilleVote z u L y) p ≤ 0 := by
    apply le_trans _ hf.le
    exact single_le_sum (f := excess (liouvilleVote z u L y))
      (fun _ _ => le_max_right _ _) hp
  apply le_antisymm _ (le_max_right _ _)
  by_contra! he
  obtain ⟨hk,hz,_⟩ := active_row hu hL hw (hy p hp) he
  exact h (active_support hp hk hz he h0)

/-- Split the support at an arbitrary intermediate endpoint. The tail
is empty when the charged primes all fit in the first band. -/
theorem repeatSupport_split (x : ℝ) (w u v : ℕ) :
    ((repeatSupport x w u).card : ℝ) ≤
      (∑ q ∈ band w v, ((screenedSquareRows x w q).card : ℝ)) +
        if u ≤ v then 0 else ((squareRows x v).card : ℝ) := by
  classical
  let S := if u ≤ v then (∅ : Finset ℕ) else squareRows x v
  have hs : repeatSupport x w u ⊆ repeatSupport x w v ∪ S := by
    intro p hp
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hi,hqp⟩ := mem_filter.mp hq
    obtain ⟨hwq,hqu⟩ := mem_Ioc.mp hi
    apply mem_union.mpr
    by_cases h : q ≤ v
    · exact Or.inl (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hwq,h⟩,hqp⟩,hp⟩)
    right
    rw [show S = squareRows x v by simp [S,show ¬ u ≤ v by omega]]
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,q,hqp,by omega,hd⟩
  have hc : (repeatSupport x w v).card ≤
      ∑ q ∈ band w v, (screenedSquareRows x w q).card := card_biUnion_le
  have ht := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right hc _))
  have he : (S.card : ℝ) = if u ≤ v then 0 else ((squareRows x v).card : ℝ) := by
    by_cases h : u ≤ v <;> simp [S,h]
  rw [← he]
  exact_mod_cast ht

/-- A two-form bound for the actual positive excess. No bound on Ω and
no distribution hypothesis. The large-root tail can be cut off freely. -/
theorem oddSurvivor_cost_sieved (hr : 2 ≤ R) (hrw : R ≤ w) (hd : v = w * 2 ^ D)
    (hu : 0 < u) (hL : 0 < L) (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) ≤
      Real.log 4 / Real.log w *
        (2 * (64 * (M : ℝ) / (Real.log R)^2) / w +
          2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 * v) +
        if u ≤ v then 0 else 2 * M * Real.log 4 / (v * Real.log v) := by
  rw [oddSurvivor_cost_support hu hL hw (fun p hp => (hn p hp).2) hy]
  have hm := fun p hp => (hn p hp).1
  refine le_trans ?_ ((repeatSupport_split x w u v).trans
    (add_le_add (screenedSquareRows_band hr hrw hd hm) ?_))
  · calc
      _ ≤ ∑ _p ∈ repeatSupport x w u, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨q,_,hq⟩ := mem_biUnion.mp hp
        have hp' := (mem_filter.mp (mem_filter.mp hq).1).1
        by_cases he : 0 < excess (oddSurvivor z (logReading u L y)) p
        · exact (active_row hu hL hw (hy p hp') he).2.2
        · exact (le_of_not_gt he).trans zero_le_one
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
  · split
    · exact le_rfl
    have hv : 2 ≤ v := by
      rw [hd]
      exact (hr.trans hrw).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hvr : 1 < (v : ℝ) := by exact_mod_cast (show 1 < v by omega)
    have hl := Real.log_pos hvr
    rw [le_div_iff₀ (by positivity), ← mul_assoc]
    exact square_tail hv hm

/-- Two extra logarithms from the cofactor sieve. Choose the intermediate
endpoint dyadically between w log² w and twice this value. -/
theorem oddSurvivor_cost_log_cube (hw2 : 2 ≤ w) (hl : 1 ≤ Real.log w)
    (hM : 16384 * (w : ℝ)^6 ≤ M)
    (hu : 0 < u) (hL : 0 < L) (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) ≤
      131 * M * Real.log 4 / (w * (Real.log w)^3) := by
  have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hw0 : 0 < (w : ℝ) := by linarith
  have hl0 : 0 < Real.log w := by linarith
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (one_le_pow₀ hl (n := 2))
    (by norm_num : (1 : ℝ) < 2)
  let v := w * 2^(k+1)
  have hlow : (w : ℝ) * (Real.log w)^2 ≤ v := by
    simpa only [v,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left hk'.le hw0.le
  have hhigh : (v : ℝ) ≤ w * ((Real.log w)^2 * 2) := by
    simp only [v,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2 : ℝ) k]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by norm_num)) hw0.le
  have hv : w ≤ v := Nat.le_mul_of_pos_right _ (by positivity)
  have hvlog := Real.log_le_log hw0 (Nat.cast_le.mpr hv)
  let B := (M : ℝ) * Real.log 4 / (w * (Real.log w)^3)
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : (if u ≤ v then 0 else 2 * M * Real.log 4 / (v * Real.log v)) ≤ 2 * B := by
    split
    · positivity
    · have hh := mul_le_mul hlow hvlog hl0.le (Nat.cast_nonneg _)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans_eq ?_
      unfold B
      ring
  have he : 2048 * (w : ℝ)^2 * ((w : ℝ)+1)^2 / (Real.log w)^4 * v ≤
      (M : ℝ) / (Real.log w)^2 / w := by
    rw [div_mul_eq_mul_div]
    have hs : ((w : ℝ)+1)^2 ≤ (2*(w : ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hc := mul_le_mul (mul_le_mul_of_nonneg_left hs
      (by positivity : (0 : ℝ) ≤ 2048 * (w : ℝ)^2)) hhigh
      (Nat.cast_nonneg v) (by positivity)
    calc
      _ ≤ 2048 * (w : ℝ)^2 * (2*(w : ℝ))^2 * (w * ((Real.log w)^2 * 2)) /
          (Real.log w)^4 := div_le_div_of_nonneg_right hc (by positivity)
      _ = 16384 * (w : ℝ)^6 / (Real.log w)^2 / w := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hM (by positivity)) hw0.le
  refine (oddSurvivor_cost_sieved hw2 le_rfl (v := v) (D := k+1) rfl hu hL hw hn hy).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (div_nonneg h4.le hl0.le)) ht).trans_eq ?_
  unfold B
  ring

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_log_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_log_cube

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.screenedSquareRows_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms screenedSquareRows_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.screenedSquareRows_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms screenedSquareRows_band

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_support

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.repeatSupport_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms repeatSupport_split

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_sieved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_sieved

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
