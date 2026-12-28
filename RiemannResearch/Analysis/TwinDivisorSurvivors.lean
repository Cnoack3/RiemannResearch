import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinSurvivorSieve
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Proper-divisor losses among the rough companions

Source: the signed correction in the user's paper, equation (6).
We count the first proper divisor on the surviving rows. Only the
smaller factor of a semiprime is charged, including on a square.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer CalibratedTwins OneOrdinate.MobiusScreen PrimeWordSampling

def survivors (X : ℕ) := survivorRows X (cutoff X)

/-- This test uses just the least divisor of the companion. -/
def chargedRows (X : ℕ) :=
  (survivors X).filter fun p => (p+2).minFac ^ 2 ≤ p+2

theorem prime_rows_nat (X : ℕ) :
    OneOrdinate.primeRows X = (block X).filter Nat.Prime := by
  have h : (2:ℝ) * X = ↑(2*X : ℕ) := by push_cast; rfl
  simp only [OneOrdinate.primeRows, OneOrdinate.window, block, h, Nat.floor_natCast]

theorem mem_survivors {X p : ℕ} :
    p ∈ survivors X ↔ p ∈ block X ∧ p.Prime ∧ hits (cutoff X) p = 0 := by
  simp only [survivors, survivorRows, prime_rows_nat, mem_filter, and_assoc]

theorem least_sq_iff (p : ℕ) :
    (p+2).minFac ^ 2 ≤ p+2 ↔ ¬ (p+2).Prime := by
  constructor
  · intro he hp
    rw [hp.minFac_eq] at he
    nlinarith
  · exact Nat.minFac_sq_le_self (by omega)

/-- Exact integer accounting, before taking a limit or estimating any sum. -/
theorem survivor_split {X : ℕ} (hd : cutoff X ≤ X) :
    (survivors X).card = count (block X) + (chargedRows X).card := by
  have he : ((survivors X).filter fun p => (p+2).Prime) =
      ((block X).filter fun p => p.Prime ∧ (p+2).Prime) := by
    ext p
    rw [mem_filter, mem_survivors, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
    · rintro ⟨hh,hp,hq⟩
      have := (mem_Ioc.mp hh).1
      exact ⟨⟨hh,hp,hits_zero (by omega) hq⟩,hq⟩
  have hc : chargedRows X = ((survivors X).filter fun p => ¬ (p+2).Prime) := by
    ext p
    simp only [chargedRows,mem_filter,least_sq_iff]
  rw [count, ← he, hc, card_filter_add_card_filter_not]

theorem charged_shape {X p : ℕ} (hX : 2 * X + 2 < (cutoff X) ^ 3)
    (hp : p ∈ chargedRows X) :
    ∃ q r : ℕ, q = (p+2).minFac ∧ q.Prime ∧ r.Prime ∧
      cutoff X < q ∧ q ≤ r ∧ p+2 = q*r := by
  obtain ⟨hs,hle⟩ := mem_filter.mp hp
  obtain ⟨hb,_,hk⟩ := mem_survivors.mp hs
  have hu : p ≤ 2*X := (mem_Ioc.mp hb).2
  have hc := (least_sq_iff p).mp hle
  let q := (p+2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p+2 ≠ 1)
  have hgt := survivor_factor_gt hk hq (Nat.minFac_dvd _)
  obtain ⟨r,hr⟩ := Nat.minFac_dvd (p+2)
  change p+2 = q*r at hr
  have hr1 : 1 < r := by
    by_contra h
    rcases (show r = 0 ∨ r = 1 by omega) with h0 | h0
    · rw [h0,mul_zero] at hr
      omega
    · rw [h0,mul_one] at hr
      exact hc (hr.symm ▸ hq)
  have hd : r ∣ p+2 := hr.symm ▸ dvd_mul_left r q
  have hle' : q ≤ r := Nat.minFac_le_of_dvd hr1 hd
  refine ⟨q,r,rfl,hq,?_,hgt,hle',hr⟩
  by_contra hn
  have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : r ≠ 1)).two_le ((Nat.minFac_dvd _).trans hd)
  have he : (cutoff X) ^ 3 ≤ p+2 := by
    calc
      _ ≤ q^3 := Nat.pow_le_pow_left hgt.le _
      _ = q * q^2 := by ring
      _ ≤ q*r := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans
        (Nat.minFac_sq_le_self (by omega : 0 < r) hn))
      _ = _ := hr.symm
  omega

theorem signed_card_iff {X : ℕ} (hx : 2 ≤ X) (hd : cutoff X ≤ X) (C : ℝ) :
    properMass X - lower C X (cutoff X) <
      restore C X - signedError X (cutoff X) - leakage X ↔
        (chargedRows X).card < (survivors X).card := by
  rw [survivor_split hd,
    show (chargedRows X).card < count (block X) + (chargedRows X).card ↔
      0 < count (block X) by omega,
    ← charge_hit hx (hd.trans (Nat.le_succ _)),
    large_signed, properMass, lower, restore]
  constructor <;> intro h <;> linarith only [h]

def roughReading (X p : ℕ) : ℝ := if hits (cutoff X) p = 0 then 1 else 0

theorem debit_eq_cost (X : ℕ) :
    ((chargedRows X).card : ℝ) = OneOrdinate.cost X (roughReading X) := by
  rw [OneOrdinate.cost, chargedRows, survivors, survivorRows,
    ← sum_boole (R := ℝ), sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [least_sq_iff]
  by_cases h : hits (cutoff X) p = 0 <;> by_cases hp : (p+2).Prime <;>
    simp [OneOrdinate.excess, roughReading, h, primeBit, hp]

theorem sieve_debit {X R J : ℕ} (hr : 2 ≤ R) (ht : R ≤ cutoff X)
    (hd : cutoff X ≤ X) (hm : 2 * X + 2 ≤ (cutoff X * 2 ^ J) * (cutoff X * 2 ^ J)) :
    ((chargedRows X).card : ℝ) ≤ Real.log 4 / Real.log (cutoff X) *
      (J * (64 * (↑(2 * X + 2 : ℕ) : ℝ) / (Real.log R)^2) +
        2048 * (R:ℝ)^2 * ((R:ℝ)+1)^2 / (Real.log R)^4 *
          ((↑(cutoff X * 2 ^ J) : ℝ) - cutoff X)) := by
  rw [debit_eq_cost]
  apply terminal_cost_bound hr ht hm
  · intro p hp
    rw [prime_rows_nat] at hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    omega
  · intro p _
    unfold roughReading
    split <;> norm_num
  · intro p _ h
    simp [roughReading,h]

run_cmd do
  for decl in [``prime_rows_nat,
      ``mem_survivors,
      ``least_sq_iff,
      ``survivor_split,
      ``charged_shape,
      ``signed_card_iff,
      ``debit_eq_cost,
      ``sieve_debit] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
