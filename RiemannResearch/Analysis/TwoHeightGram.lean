import RiemannResearch.Analysis.ShiftedGramCancellation
import RiemannResearch.Analysis.ShiftedGramLeakage
import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reading the shift-two count from two signed ordinate sums

At each height divide the distinct-label cosine sum by the number of
analytic occurrences. Subtracting cancels the whole cell count. The
column q = p is excluded at both heights. Keep the signed
remainder before using the uniform short-frequency estimate.
-/

noncomputable section
open Zeta23 Finset

namespace RiemannResearch.Analysis.TwoHeightGram
open ActualZeroOrdinate MarkedHalfMass ShiftedGramLeakage ShiftedGramCancellation

def lower (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime

def upper (X : ℕ) := (Ioc (X+2) (2*X+2)).filter Nat.Prime

def band (X p : ℕ) :=
  (upper X).filter fun q => q ≠ p ∧ freq (p+2) q ≤ 1/8

def hits (X : ℕ) := ((lower X).filter fun p => (p+2).Prime).card

def size (T : ℝ) : ℝ := Ncount 0 T

def cells (X : ℕ) : ℝ := ∑ p ∈ lower X, ((band X p).card : ℝ)

def raw (X : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ lower X, ∑ q ∈ band X p, off T (freq (p+2) q)

def residual (X : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ lower X, ∑ q ∈ (band X p).erase (p+2), (off T (freq (p+2) q) + size T)

def variation (X : ℕ) (T U : ℝ) : ℝ := raw X U / size U - raw X T / size T

def budget (X : ℕ) (T C D : ℝ) : ℝ :=
  let L := Real.log (T+3)
  let Y : ℝ := ((2*X+2 : ℕ) : ℝ)
  ∑ p ∈ lower X,
    let m := ((band X p).erase (p+2)).card
    2 * ((m : ℝ) * (2 * (C * L^2 + 2)^2) + 8 * (C * L * Y)^2) +
      ((m : ℝ) * (D * L^2 + 2) + D * L * Y * H m)

private theorem peak (T : ℝ) (a : ℕ) :
    off T (freq a a) + size T = size T * (2 * size T - 1) := by
  have h : waveRe T 0 = size T := by
    rw [trace_copies]
    simp only [mul_zero, Real.cos_zero, sum_const, card_univ, card_copies,
      nsmul_eq_mul, mul_one, size]
  have he := signed_split T 0
  rw [mul_zero, h] at he
  rw [show freq a a = 0 by simp [freq]]
  unfold size at *
  linarith only [he]

private theorem in_band {X p : ℕ} (hp : p ∈ lower X) :
    p+2 ∈ band X p ↔ (p+2).Prime := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have hf : freq (p+2) (p+2) = 0 := by simp [freq]
  rw [band, mem_filter, upper, mem_filter, mem_Ioc, hf]
  have he : (0:ℝ) ≤ 1/8 := by norm_num
  exact ⟨fun h => h.1.2, fun h => ⟨⟨⟨by omega, by omega⟩,h⟩,by omega,he⟩⟩

theorem balance (X : ℕ) (T : ℝ) :
    raw X T + cells X * size T =
      (hits X : ℝ) * (size T * (2 * size T - 1)) + residual X T := by
  have hc : (hits X : ℝ) * (size T * (2 * size T - 1)) =
      ∑ p ∈ lower X, if (p+2).Prime then size T * (2 * size T - 1) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, hits]
  rw [hc, raw, cells, residual, Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hn : ((band X p).card : ℝ) * size T = ∑ _q ∈ band X p, size T := by
    rw [sum_const, nsmul_eq_mul]
  rw [hn, ← sum_add_distrib]
  by_cases h : (p+2).Prime
  · rw [if_pos h, ← peak T (p+2)]
    exact (sum_erase_add _ (fun q => off T (freq (p+2) q) + size T)
      ((in_band hp).mpr h)).symm.trans (add_comm _ _)
  · rw [if_neg h, zero_add, erase_eq_of_notMem (mt (in_band hp).mp h)]

private theorem normalize (X : ℕ) (T : ℝ) (hT : 0 < size T) :
    raw X T / size T =
      (hits X : ℝ) * (2 * size T - 1) - cells X + residual X T / size T := by
  field_simp
  linarith only [balance X T]

theorem variation_exact (X : ℕ) (T U : ℝ) (ht : 0 < size T) (hu : 0 < size U) :
    variation X T U - 2 * (size U - size T) * hits X =
      residual X U / size U - residual X T / size T := by
  rw [variation, normalize X T ht, normalize X U hu]
  ring

theorem variation_bound (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (X : ℕ) (T U : ℝ), 9 ≤ T → 9 ≤ U →
      0 < size T → 0 < size U →
      |variation X T U - 2 * (size U - size T) * hits X| ≤
        budget X U C D / size U + budget X T C D / size T := by
  obtain ⟨C,D,hD1,hD2,hrow⟩ := row_cancellation rh
  refine ⟨C,D,hD1,hD2,?_⟩
  intro X T U ht hu hn hm
  have bound (V : ℝ) (hv : 9 ≤ V) : |residual X V| ≤ budget X V C D := by
    unfold residual budget
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro p hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).2
    apply hrow V ((2*X+2 : ℕ) : ℝ) hv (p+2) (band X p) (by omega)
      (Nat.cast_le.mpr (by omega))
    intro b hb
    obtain ⟨hb',_,hf⟩ := mem_filter.mp hb
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hb').1
    exact ⟨by omega,Nat.cast_le.mpr hr,hf⟩
  rw [variation_exact X T U hn hm]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hn, abs_of_pos hm]
  exact add_le_add (div_le_div_of_nonneg_right (bound U hu) hm.le)
    (div_le_div_of_nonneg_right (bound T ht) hn.le)

/-- This detects a pair under a strict error margin. It supplies no lower
bound for the observed variation. -/
theorem threshold_iff (X : ℕ) (T U : ℝ)
    (he : |variation X T U - 2 * (size U - size T) * hits X| < size U - size T) :
    size U - size T < variation X T U ↔ ∃ p ∈ lower X, (p+2).Prime := by
  have hd := (abs_nonneg _).trans_lt he
  rw [abs_lt] at he
  have hc : 0 < hits X ↔ ∃ p ∈ lower X, (p+2).Prime := by
    rw [hits, card_pos]
    simp only [Finset.Nonempty, mem_filter]
  rw [← hc]
  constructor
  · intro h
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero, sub_zero] at he
    exact (not_lt_of_ge h.le) he.2
  · intro h
    have h1 : (1 : ℝ) ≤ hits X := by exact_mod_cast (show 1 ≤ hits X from h)
    linarith only [he.1, mul_le_mul_of_nonneg_left h1 hd.le]

/--
info: 'RiemannResearch.Analysis.TwoHeightGram.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balance

/--
info: 'RiemannResearch.Analysis.TwoHeightGram.variation_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms variation_exact

/--
info: 'RiemannResearch.Analysis.TwoHeightGram.variation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms variation_bound

/--
info: 'RiemannResearch.Analysis.TwoHeightGram.threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threshold_iff

/-- A lower bound at any target scale. The premise uses only observed
variation, zero counts, the geometric budget and a proposed level k.
No error smaller than a single pair is required. -/
theorem above_level (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (X : ℕ) (T U k : ℝ), 9 ≤ T → 9 ≤ U →
      0 < size T → size T < size U →
      2 * (size U - size T) * k +
        (budget X U C D / size U + budget X T C D / size T) < variation X T U →
      k < (hits X : ℝ) := by
  obtain ⟨C,D,hC,hD,h⟩ := variation_bound rh
  refine ⟨C,D,hC,hD,?_⟩
  intro X T U k ht hu hn hgap hobs
  have he := (le_abs_self _).trans (h X T U ht hu hn (hn.trans hgap))
  apply lt_of_not_ge
  intro hk
  have hm := mul_le_mul_of_nonneg_left hk
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hgap.le))
  linarith only [hm, he, hobs]

/--
info: 'RiemannResearch.Analysis.TwoHeightGram.above_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms above_level

end RiemannResearch.Analysis.TwoHeightGram
