import RiemannResearch.Analysis.RunSlopeRecursion
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Translated full-stream intervals below the limiting exceptional-slope density

For q = 2^(2^e), take lengths q + ... + q^k with the left center
one past an even multiple of q^k. The exact deficit in the scaled
exceptional count is k. The extra endpoint is odd and costs nothing.
The shorter-scale remainder also gives uniform bounds for all starts.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

/-- Keep q symbolic even when the exponent e is known. -/
def thinLength (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => q * (thinLength q k + 1)

private theorem thin_even {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (k : ℕ) :
    2 ∣ thinLength q k := by
  cases k with
  | zero => exact dvd_zero _
  | succ k =>
    rw [thinLength, hq]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by positivity)) _

private theorem no_last {e a L : ℕ} (he : 1 ≤ e) (ha : 2 ∣ a) (hl : 2 ∣ L) :
    runCount (fun n => 3 + e < runSlope n) (a+1) (L+1) =
      runCount (fun n => 3 + e < runSlope n) (a+1) L := by
  classical
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hn,h₁,h₂⟩
    have hd := largeSlope_dvd (e := 1) (n := n) (by omega)
    norm_num at hd
    exact ⟨by omega,h₁,h₂⟩
  · rintro ⟨hn,h₁,h₂⟩
    exact ⟨by omega,h₁,h₂⟩

/-- An exact unbounded deficit on an explicit translated sequence. -/
theorem thinLength_exact {e q : ℕ} (he : 1 ≤ e) (hq : q = 2 ^ (2 ^ e)) (m k : ℕ) :
    (q-1) * runCount (fun n => 3 + e < runSlope n)
      (q^k * (2*m) + 1) (thinLength q k) + k = thinLength q k := by
  have hp : 0 < q := by rw [hq]; positivity
  induction k with
  | zero =>
    rw [thinLength]
    have hz : runCount (fun n => 3 + e < runSlope n) (q^0 * (2*m) + 1) 0 = 0 := by
      classical
      rw [count_filter]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h,h',_⟩ := Finset.mem_filter.mp hn
      exact (Finset.mem_range.mp h).not_ge h'
    rw [hz,mul_zero,add_zero]
  | succ k ih =>
    rw [thinLength, largeSlope_count_scale hq, pow_succ', Nat.mul_assoc,
      Nat.mul_div_cancel_left _ hp, no_last he (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (thin_even hq k), Nat.mul_add (q-1)]
    have h := Nat.succ_mul (q-1) (thinLength q k + 1)
    rw [show (q-1).succ = q by omega] at h
    omega

/-- One remainder count, at a scale selected without regard to the start. -/
theorem edge_scale_exact {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a k m : ℕ) :
    (q-1) * runCount (fun n => 3 + e < runSlope n) (a+1) (q^k*m) + m =
      q^k*m + (q-1) * runCount (fun n => 3 + e < runSlope n) (a/q^k+1) m := by
  have hp : 0 < q := by rw [hq]; positivity
  induction k generalizing a with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc, largeSlope_count_scale hq, Nat.mul_add (q-1),
      Nat.add_assoc, ih (a/q), Nat.div_div_eq_div_mul, ← Nat.add_assoc, ← Nat.succ_mul,
      show (q-1).succ = q by omega]

theorem edgeRise_zero (C : ℝ) :
    edgeRise C 0 = (fun n => C < sampled runReading (n+1) - sampled runReading n) := by
  funext n
  change (C * Real.exp (evenEdgeCenter n * 0) <
    sampled runReading (n+1) - sampled runReading n) = _
  rw [mul_zero,Real.exp_zero,mul_one]

/-- At a fixed threshold a band of small readings gives an injection
from rising edges into the uncontrolled centers in the enlarged interval. -/
theorem edge_charge {e : ℕ} {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e → |sampled runReading n - 1 / 2| < C / 2) :
    ∃ A : ℕ, ∀ a L : ℕ, A ≤ a → runCount (edgeRise C 0) a L ≤
      runCount (fun n => 3 + e < runSlope n) a (L+1) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp hb
  refine ⟨A,fun a L ha => ?_⟩
  let P := fun n => n < A ∨ 3 + e < runSlope n
  have hc := rise_count_le (f := sampled runReading) (c := 1/2) hC (P := P) (A := 0)
    (fun n _ hn => hA n (le_of_not_gt (fun h => hn (Or.inl h)))
      (le_of_not_gt (fun h => hn (Or.inr h)))) a L
  rw [zero_add] at hc
  rw [edgeRise_zero]
  refine hc.trans ?_
  rw [count_filter P, count_filter]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hr,hl,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hr,hl,hp.resolve_left (by omega)⟩

theorem edge_thin_blocks {e q : ℕ} (he : 1 ≤ e) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e → |sampled runReading n - 1 / 2| < C / 2) :
    ∃ A : ℕ, ∀ m k : ℕ, A ≤ q^k * (2*m) + 1 →
      (q-1) * runCount (edgeRise C 0) (q^k * (2*m) + 1) (thinLength q k) + k ≤
        thinLength q k := by
  obtain ⟨A,hA⟩ := edge_charge hC hb
  refine ⟨A,fun m k ha => ?_⟩
  have hc := hA _ (thinLength q k) ha
  rw [no_last he (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (thin_even hq k)] at hc
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _).trans_eq
    (thinLength_exact he hq m k)

/-- Padded intervals at scale D = q^k. The error term retains the cost of
the last, partially occupied block. -/
private theorem padded {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a k L : ℕ) :
    (q-1) * runCount (fun n => 3 + e < runSlope n) (a+1) L ≤
      L + q^k + (q-1)*(L/q^k+2) := by
  classical
  let D := q^k
  have hp : 0 < D := by unfold D; rw [hq]; positivity
  let P := fun n => 3 + e < runSlope n
  let m := L/D + 1
  have hm : D*m = D*(L/D) + D := Nat.mul_succ _ _
  have hle := Nat.mul_div_le L D
  have hhi : L ≤ D*m := by
    have hdiv := Nat.mod_add_div L D
    have hmod := Nat.mod_lt L hp
    omega
  have hs : runCount P (a+1) L ≤ runCount P (a+1) (D*m) := by
    rw [count_filter P, count_filter P]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hr,h⟩ := Finset.mem_filter.mp hn
    have := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  have h := edge_scale_exact hq a k m
  have ht : runCount P (a/D+1) m ≤ m+1 := by
    simpa only [Nat.div_one] using
      runCount_of_dvd (P := P) (by decide : 0 < 1) (fun n _ => one_dvd n) (a/D+1) m
  refine (Nat.mul_le_mul_left (q-1) hs).trans ?_
  apply le_trans (Nat.le_add_right _ m)
  rw [show (q-1)*runCount P (a+1) (D*m) + m = D*m + (q-1)*runCount P (a/D+1) m from h]
  exact Nat.add_le_add (show D*m ≤ L+D by omega) (Nat.mul_le_mul_left _ ht)

/-- No restriction on the left endpoint. The fixed prefix contributes once. -/
theorem edge_ceiling {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e → |sampled runReading n - 1 / 2| < C / 2)
    {ε : ℝ} (hε : 1 < ε * ((q-1 : ℕ) : ℝ)) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L → runFraction (edgeRise C 0) a L < ε := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp hb
  let P := fun n => 3 + e < runSlope n
  have charge (a L : ℕ) : runCount (edgeRise C 0) a L ≤ A+1 + runCount P (a+1) L := by
    have h := rise_count_le (f := sampled runReading) (c := 1/2) hC (P := P) (A := A)
      (fun n hn h => hA n hn (le_of_not_gt h)) a L
    rw [edgeRise_zero]
    have hh : runCount P a (L+1) ≤ 1 + runCount P (a+1) L := by
      let S := (Finset.range (a+1+L)).filter (fun n => a+1 ≤ n ∧ P n)
      have hi : (Finset.range (a+(L+1))).filter (fun n => a ≤ n ∧ P n) ⊆ insert a S := by
        intro n hn
        obtain ⟨hr,hl,hp⟩ := Finset.mem_filter.mp hn
        by_cases hn : n = a
        · exact Finset.mem_insert.mpr (Or.inl hn)
        have := Finset.mem_range.mp hr
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by omega,hp⟩))
      have ht := (Finset.card_le_card hi).trans (Finset.card_insert_le a S)
      rw [add_comm 1, count_filter P, count_filter P]
      exact ht
    omega
  let b := q-1
  have hq' : 1 < q := by rw [hq]; exact one_lt_pow₀ (by decide) (by positivity)
  have hbp : (0 : ℝ) < b := Nat.cast_pos.mpr (by unfold b; omega)
  let η := (ε*b-1)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hε)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((b : ℝ)/η)
    (show (1 : ℝ) < q by exact_mod_cast hq')
  let D := q^k
  have hD : (b : ℝ) ≤ η * D := by
    rw [mul_comm,← div_le_iff₀ hη]
    simpa only [D,Nat.cast_pow] using hk.le
  obtain ⟨M,hM⟩ := exists_nat_gt (((b : ℝ)*(A+3)+D)/η)
  refine ⟨M+1,fun a L hL => ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hconst : (b : ℝ)*(A+3)+D < L*η :=
    (div_lt_iff₀ hη).mp (hM.trans_le (Nat.cast_le.mpr (by omega : M ≤ L)))
  have hpart : (b : ℝ)*(↑(L/D) : ℝ) ≤ η*L := by
    refine (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le L D) hη.le
  have hc : b * runCount (edgeRise C 0) a L ≤ b*(A+1) + (L+D + b*(L/D+2)) := by
    refine (Nat.mul_le_mul_left b (charge a L)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add le_rfl (padded hq a k L)
  have hc' : (b : ℝ) * runCount (edgeRise C 0) a L ≤
      b*((A : ℝ)+1) + (L+(D : ℝ) + b*((↑(L/D) : ℝ)+2)) := by exact_mod_cast hc
  rw [runFraction, div_lt_iff₀ hL']
  apply lt_of_mul_lt_mul_left _ hbp.le
  unfold η at hpart hconst
  linarith only [hc',hpart,hconst]

#print axioms thinLength_exact
#print axioms edge_scale_exact
#print axioms edge_thin_blocks
#print axioms edge_ceiling
end RiemannResearch.Analysis.PrimeRuns
