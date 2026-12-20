/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSieveGram
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One upper sieve for the whole shift-two window

Source: user-provided argument. Use the complete means of TwinSieveGram
with auxiliary multiplier Q = R! + 1. At every sieve modulus k ≤ R,
Q² n − 2 has the same residue as n − 2. No assertion about primes in
progressions is needed.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

def survivorRows (x : ℝ) (z : ℕ) : Finset ℕ :=
  (primeRows x).filter fun p => hits z p = 0

lemma survivor_factor_gt {z p q : ℕ} (hk : hits z p = 0) (hq : q.Prime)
    (hd : q ∣ p + 2) : z < q := by
  by_contra! h
  have hh : 0 < hits z p := card_pos.mpr ⟨q,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq,hd⟩⟩
  omega

/-- Sieve the two forms simultaneously, once for all surviving rows.
The prime in the first column need only exceed R. -/
theorem survivorRows_log_bound {x : ℝ} {z R M : ℕ}
    (hr : 2 ≤ R) (hrz : R ≤ z)
    (hn : ∀ p ∈ primeRows x, R < p ∧ p + 2 ≤ M) :
    ((survivorRows x z).card : ℝ) ≤ 64 * (M : ℝ) / (Real.log R)^2 +
      2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  classical
  let F := Nat.factorial R
  let Q := F+1
  have hf : 0 < F := Nat.factorial_pos _
  have hq : 2 ≤ Q := by unfold Q; omega
  have hcop (k : ℕ) (hp : k.Prime) (hb : k ≤ R) : ¬ k ∣ Q := by
    intro hd
    have hF : k ∣ F := Nat.dvd_factorial hp.pos hb
    have h1 : k ∣ 1 := by simpa [Q] using Nat.dvd_sub hd hF
    exact hp.ne_one (Nat.dvd_one.mp h1)
  apply pair_count_log_bound hr (pairGram_le_weight_of_rough hq hcop)
  apply pair_survivor_sieve sieveWeight hq (fun _ => 1)
    (fun _ _ _ => sieveWeight_bound _ _)
  apply card_le_card_of_injOn (fun p : ℕ => p+1)
  · intro p hp
    obtain ⟨hp',hk⟩ := mem_filter.mp hp
    obtain ⟨hrp,hm⟩ := hn p hp'
    have hpp : p.Prime := (mem_filter.mp hp').2
    refine mem_pairSurvivors.mpr ⟨mem_range.mpr (show p+1 < M by omega),?_⟩
    intro d hd
    have hdR := (mem_Icc.mp hd).2
    apply eq_empty_iff_forall_notMem.mpr
    intro k hh
    obtain ⟨hi,_,h⟩ := mem_filter.mp hh
    obtain ⟨h2,hkd⟩ := mem_Icc.mp hi
    rcases h with h | h
    · have hm' := Nat.minFac_prime (show k ≠ 1 by omega)
      have hg := survivor_factor_gt hk hm' ((Nat.minFac_dvd k).trans h)
      have := Nat.le_of_dvd (show 0 < k by omega) (Nat.minFac_dvd k)
      omega
    · have e : Q*Q*(p+1+1)-2 = p + F*((F+2)*(p + 2)) := by
        unfold Q
        rw [show (F+1)*(F+1)*(p+1+1) = p + F*((F+2)*(p + 2)) + 2 by ring]
        omega
      rw [e] at h
      have hF : k ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have hpdiv : k ∣ p := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h
          (dvd_mul_of_dvd_left hF ((F+2)*(p + 2)))
      rcases hpp.eq_one_or_self_of_dvd k hpdiv with h | h <;> omega
  · intro a _ b _ he
    exact Nat.add_right_cancel he

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.survivorRows_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms survivorRows_log_bound

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
