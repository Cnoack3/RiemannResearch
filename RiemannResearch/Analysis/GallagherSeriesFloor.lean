import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A sharp lower constant for admissible singular series

Source: user-provided local extremal argument, 23 December 2026.
The normalization and discriminant are those of GallagherEulerTail. We keep
the exact logarithmic surplus over the minimum. Only finitely many primes
contribute to it. No shift bound or prime-counting hypothesis is imposed.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace RiemannResearch.Analysis.Gallagher
open PrimeTupleCountLaws

def capacity (r : ℕ) (p : Nat.Primes) : ℕ := min r (p.val - 1)

theorem capacity_lt (r : ℕ) (p : Nat.Primes) : capacity r p < p.val := by
  have := p.property.pos
  unfold capacity
  omega

theorem Admissible.le_capacity {D : Finset ℕ} (h : Admissible D) (p : Nat.Primes) :
    (residues D p).card ≤ capacity D.card p := by
  have hcard : (residues D p).card ≤ D.card := card_image_le
  have hp := h p
  exact le_min hcard (by omega)

def leastFactor (r : ℕ) (p : Nat.Primes) : ℝ :=
  (1 - (capacity r p : ℝ) / p.val) / (1 - 1 / (p.val : ℝ)) ^ r

def seriesFloor (r : ℕ) : ℝ := ∏' p : Nat.Primes, leastFactor r p

def floorHead (r y : ℕ) : ℝ := ∏ p ∈ primesThrough y, leastFactor r p

theorem leastFactor_pos (r : ℕ) (p : Nat.Primes) : 0 < leastFactor r p := by
  have hq : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp : (0:ℝ) < p.val := by linarith
  exact div_pos (sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast capacity_lt r p)))
    (pow_pos (sub_pos.mpr ((div_lt_one hp).mpr hq)) _)

private theorem log_lower {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    -x - x^2 ≤ Real.log (1-x) := by
  let f (t : ℝ) := Real.log (1-t) + t + t*t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
      HasDerivAt f ((-1)/(1-t) + 1 + (1*t+t*1)) t := by
    have h : 1-t ≠ 0 := by linarith [ht.2]
    exact ((((hasDerivAt_id' t).const_sub 1).log h).add
      (hasDerivAt_id' t)).add ((hasDerivAt_id' t).mul (hasDerivAt_id' t))
  have hmono : MonotoneOn f (Set.Icc (0:ℝ) (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) (1/2) := interior_subset ht
    rw [(hd t ht').deriv]
    have h : 0 < 1-t := by linarith [ht'.2]
    field_simp
    nlinarith [ht'.1, ht'.2]
  have h := hmono (show (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) by simp) ⟨hx,hh⟩ hx
  simp only [f, sub_zero, Real.log_one, zero_mul, add_zero] at h
  nlinarith

/-- The factor at a prime above twice the cardinality loses at most r²/p²
on the logarithmic scale. -/
theorem leastFactor_log {r : ℕ} {p : Nat.Primes} (h : 2 * r < p.val) :
    -((r:ℝ)^2 * (1/(p.val:ℝ)^2)) ≤ Real.log (leastFactor r p) ∧
      Real.log (leastFactor r p) ≤ 0 := by
  have hq : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp : (0:ℝ) < p.val := by linarith
  have hd : 0 < 1-1/(p.val:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr hq)
  have hh : (r:ℝ)/p.val ≤ 1/2 := (div_le_iff₀ hp).mpr (by
    have : 2*(r:ℝ) < p.val := by exact_mod_cast h
    linarith)
  have hn : 0 < 1 - (r:ℝ)/p.val := by linarith
  have he : capacity r p = r := min_eq_left (by omega)
  unfold leastFactor
  rw [he]
  constructor
  · rw [Real.log_div hn.ne' (pow_pos hd _).ne', Real.log_pow]
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd)
      (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    have hl := log_lower (by positivity) hh
    simp only [div_eq_mul_inv, one_mul, mul_pow, inv_pow] at *
    nlinarith
  · apply Real.log_nonpos (div_nonneg hn.le (pow_pos hd _).le)
    rw [div_le_iff₀ (pow_pos hd _), one_mul]
    have hb := one_add_mul_le_pow (a := -(1/(p.val:ℝ))) (by linarith) r
    rw [← sub_eq_add_neg] at hb
    simpa only [mul_neg, mul_one_div, ← sub_eq_add_neg] using hb

private theorem nat_square_sum {y : ℕ} (hy : 0 < y) (S : Finset ℕ)
    (hS : ∀ n ∈ S, y < n) :
    (∑ n ∈ S, 1 / (n:ℝ)^2) ≤ 1 / (y:ℝ) := by
  induction S using Finset.induction_on_min generalizing y with
  | empty => simp only [sum_empty]; positivity
  | insert n S hlt ih =>
    have hnot : n ∉ S := fun h => lt_irrefl n (hlt n h)
    have h := hS n (mem_insert_self _ _)
    have hgap : (y:ℝ) + 1 ≤ n := by exact_mod_cast (show y + 1 ≤ n from h)
    have hpos : (0:ℝ) < y := by exact_mod_cast hy
    have hn : (0:ℝ) < n := by exact_mod_cast hy.trans h
    rw [sum_insert hnot]
    refine (add_le_add le_rfl (ih (hy.trans h) hlt)).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hgap hn.le]

private theorem prime_square_sum {y : ℕ} (hy : 0 < y) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, y < p.val) :
    (∑ p ∈ S, 1 / (p.val:ℝ)^2) ≤ 1 / (y:ℝ) := by
  have hs := nat_square_sum hy (S.image Subtype.val) (by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hS p hp)
  have hinj : Set.InjOn (fun p : Nat.Primes => p.val) (↑S : Set Nat.Primes) :=
    fun _ _ _ _ h => Subtype.ext h
  have he : (∑ n ∈ S.image Subtype.val, 1 / (n:ℝ)^2) =
      ∑ p ∈ S, 1 / (p.val:ℝ)^2 := Finset.sum_image hinj
  exact he.symm.le.trans hs

private def floorTail (r y : ℕ) (p : Nat.Primes) : ℝ :=
  if y < p.val then Real.log (leastFactor r p) else 0

private theorem floor_split {r y : ℕ} (hy : 0 < y) (hr : 2 * r ≤ y) :
    HasProd (leastFactor r) (floorHead r y * Real.exp (∑' p, floorTail r y p)) ∧
    |∑' p, floorTail r y p| ≤ (r:ℝ)^2 / y := by
  classical
  have hb (S : Finset Nat.Primes) : (∑ p ∈ S, |floorTail r y p|) ≤ (r:ℝ)^2 / y := by
    let A := S.filter fun p => y < p.val
    have ha (p : Nat.Primes) (hp : p ∈ A) : y < p.val := (mem_filter.mp hp).2
    calc
      _ = ∑ p ∈ A, |Real.log (leastFactor r p)| := by
        simp [A, floorTail, sum_filter, apply_ite]
      _ ≤ ∑ p ∈ A, (r:ℝ)^2 * (1/(p.val:ℝ)^2) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hl,hu⟩ := leastFactor_log (hr.trans_lt (ha p hp))
        rw [abs_of_nonpos hu]
        linarith
      _ ≤ _ := by
        rw [← mul_sum]
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (prime_square_sum hy A ha) (sq_nonneg (r:ℝ))
  have hs := summable_of_sum_le (fun p => abs_nonneg (floorTail r y p)) hb
  have ht : Summable (floorTail r y) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hs)
  let f (p : Nat.Primes) := if p ∈ primesThrough y then leastFactor r p else 1
  have hh : HasProd f (floorHead r y) := by
    have h : HasProd f (∏ p ∈ primesThrough y, f p) :=
      hasProd_prod_of_ne_finset_one (s := primesThrough y) (f := f) fun p hp => if_neg hp
    rwa [show (∏ p ∈ primesThrough y, f p) = floorHead r y from
      prod_congr rfl fun p hp => if_pos hp] at h
  constructor
  · apply (hh.mul ht.hasSum.rexp).congr_fun
    intro p
    by_cases hp : y < p.val
    · simp [f, floorTail, hp, Nat.not_le.mpr hp, Real.exp_log (leastFactor_pos r p)]
    · simp [f, floorTail, hp, Nat.le_of_not_gt hp]
  · have hn : |∑' p, floorTail r y p| ≤ ∑' p, |floorTail r y p| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ht.norm
    exact hn.trans (hs.tsum_le_of_sum_le hb)

theorem hasProd_floor (r : ℕ) : HasProd (leastFactor r) (seriesFloor r) :=
  (floor_split (y := 2 * r+1) (r := r) (by omega) (by omega)).1.multipliable.hasProd

/-- In particular one can take y = 2r, giving a finite product times exp(-r/2). -/
theorem floor_explicit {r y : ℕ} (hy : 0 < y) (hr : 2 * r ≤ y) :
    0 < floorHead r y * Real.exp (-((r:ℝ)^2 / y)) ∧
    floorHead r y * Real.exp (-((r:ℝ)^2 / y)) ≤ seriesFloor r := by
  have hp : 0 < floorHead r y := prod_pos fun p _ => leastFactor_pos r p
  obtain ⟨h,ht⟩ := floor_split hy hr
  rw [seriesFloor, h.tprod_eq]
  exact ⟨mul_pos hp (Real.exp_pos _),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp ht).1) hp.le⟩

theorem seriesFloor_pos (r : ℕ) : 0 < seriesFloor r := by
  obtain ⟨h,h'⟩ := floor_explicit (r := r) (y := 2 * r+1) (by omega) (by omega)
  exact h.trans_le h'

/-- The primes with a strict gain over the minimum factor. -/
def gainPrimes (D : Finset ℕ) :=
  (primesThrough (discriminant D)).filter fun p =>
    (residues D p).card < capacity D.card p

theorem mem_gainPrimes {D : Finset ℕ} {p : Nat.Primes} :
    p ∈ gainPrimes D ↔ (residues D p).card < capacity D.card p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hn : (residues D p).card < D.card := h.trans_le (min_le_left _ _)
  exact (mem_primesThrough _ _).mpr
    (Nat.le_of_dvd (discriminant_pos D) (collision_dvd hn.ne))

def gain (D : Finset ℕ) (p : Nat.Primes) : ℝ :=
  ((capacity D.card p : ℝ) - (residues D p).card) / (p.val - (capacity D.card p : ℝ))

def logSurplus (D : Finset ℕ) : ℝ := ∑ p ∈ gainPrimes D, Real.log (1 + gain D p)

theorem gain_pos {D : Finset ℕ} {p : Nat.Primes} (h : p ∈ gainPrimes D) :
    0 < gain D p :=
  div_pos (sub_pos.mpr (by exact_mod_cast mem_gainPrimes.mp h))
    (sub_pos.mpr (by exact_mod_cast capacity_lt D.card p))

theorem logSurplus_nonneg (D : Finset ℕ) : 0 ≤ logSurplus D :=
  sum_nonneg fun _ h => Real.log_nonneg (le_add_of_nonneg_right (gain_pos h).le)

private theorem gain_zero {D : Finset ℕ} (h : Admissible D) {p : Nat.Primes}
    (hp : p ∉ gainPrimes D) : gain D p = 0 := by
  have he := le_antisymm (h.le_capacity p) (le_of_not_gt (mt mem_gainPrimes.mpr hp))
  simp [gain, he]

/-- Exact finite correction, valid even when a pattern includes zero. -/
theorem series_exact {D : Finset ℕ} (h : Admissible D) :
    tupleSingularSeries D = seriesFloor D.card * Real.exp (logSurplus D) := by
  have hs : HasSum (fun p => Real.log (1 + gain D p)) (logSurplus D) := by
    apply hasSum_sum_of_ne_finset_zero (s := gainPrimes D)
    intro p hp
    simp [gain_zero h hp]
  refine (((hasProd_floor D.card).mul hs.rexp).congr_fun (g := localFactor D) ?_).tprod_eq
  intro p
  have hg : 0 ≤ gain D p := by
    by_cases hp : p ∈ gainPrimes D
    · exact (gain_pos hp).le
    · exact (gain_zero h hp).ge
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hc : (0:ℝ) < p.val - (capacity D.card p : ℝ) :=
    sub_pos.mpr (by exact_mod_cast capacity_lt D.card p)
  symm
  change leastFactor D.card p * Real.exp (Real.log (1 + gain D p)) = localFactor D p
  rw [Real.exp_log (by linarith : 0 < 1 + gain D p), leastFactor, localFactor,
    div_mul_eq_mul_div]
  congr 1
  unfold gain
  field_simp
  ring

theorem series_lower {D : Finset ℕ} (h : Admissible D) :
    seriesFloor D.card ≤ tupleSingularSeries D := by
  rw [series_exact h]
  exact le_mul_of_one_le_right (seriesFloor_pos _).le
    (Real.one_le_exp_iff.mpr (logSurplus_nonneg D))

/-- Equality requires maximal admissible occupancy at every prime. -/
theorem series_eq_iff {D : Finset ℕ} (h : Admissible D) :
    tupleSingularSeries D = seriesFloor D.card ↔
      ∀ p : Nat.Primes, (residues D p).card = capacity D.card p := by
  rw [series_exact h]
  constructor
  · intro he p
    apply le_antisymm (h.le_capacity p)
    by_contra! hlt
    have hp := mem_gainPrimes.mpr hlt
    have hl : 0 < logSurplus D := sum_pos
      (fun _ hq => Real.log_pos (lt_add_of_pos_right _ (gain_pos hq))) ⟨p,hp⟩
    exact (ne_of_gt (lt_mul_of_one_lt_right (seriesFloor_pos _)
      (Real.one_lt_exp_iff.mpr hl))) he
  · intro he
    have he' : gainPrimes D = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (mem_gainPrimes.mp hp).ne (he p)
    simp [logSurplus, he']

/--
info: 'RiemannResearch.Analysis.Gallagher.floor_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_explicit
/--
info: 'RiemannResearch.Analysis.Gallagher.series_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_exact
/--
info: 'RiemannResearch.Analysis.Gallagher.series_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_lower
/--
info: 'RiemannResearch.Analysis.Gallagher.series_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_eq_iff

end RiemannResearch.Analysis.Gallagher
