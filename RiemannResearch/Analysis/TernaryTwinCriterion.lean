import RiemannResearch.Analysis.TernaryPairReadout
import RiemannResearch.Analysis.TernarySignedEnergy
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.TwinJointGram
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A finite one-hit threshold for the polarized ternary energy

Source: TP-06 signed Gauss sector question. The spectral sampling identity
is an explicit input, and cofinal strictness remains a separate input.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.TernaryTwinCriterion
open ParetoCharacterTrace TernarySignedEnergy TernaryPairReadout TwinJointGram

variable {h : ℕ} [NeZero h]

def candidates (X : ℕ) := (Ioc X (2*X)).filter fun n => 3 ∣ n + 1

def total (X : ℕ) (a r : ZMod h) (F : ℕ → Char h → ℂ) : ℝ :=
  ∑ n ∈ candidates X, paired (ζ a) (amp a r (F n)) (amp a r (F (n + 2)))

theorem three_dvd {n : ℕ} (hn : 3 < n) (hp : n.Prime) (hq : (n + 2).Prime) :
    3 ∣ n + 1 := by
  have h1 : ¬ 3 ∣ n := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have h2 : ¬ 3 ∣ n + 2 := fun hd => by
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  omega

theorem paired_indicator {a r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0)
    {n : ℕ} (hn : 3 ∣ n + 1)
    (hu : n.Prime → IsUnit (n : ZMod h)) (hv : (n + 2).Prime → IsUnit ((n + 2 : ℕ) : ZMod h)) :
    paired (ζ a) (amp a r (atom (n : ZMod h) (mask 0 n)))
      (amp a r (atom ((n + 2 : ℕ) : ZMod h) (mask 0 (n + 2)))) =
      mask 0 n * mask 2 n := by
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · have hq' : IsUnit ((n:ZMod h)+2) := by simpa using hv hq
      simpa [mask, hp, hq] using
        exact_pair ha hb hc hr h3 (hu hp) hq' (weight_two h3 hn) 1 1
    · simp [mask, hq, paired_eq, amp, sector, atom, ParetoJointPhase.projected]
  · simp [mask, hp, paired_eq, amp, sector, atom, ParetoJointPhase.projected]

theorem total_eq {X : ℕ} (hx : 3 ≤ X) (hh : h ≤ X)
    {a r : ZMod h} (ha : IsUnit a) (hb : IsUnit (a + r))
    (hc : IsUnit (a + r + r)) (hr : r ≠ 0) (h3 : r + r + r = 0)
    (F : ℕ → Char h → ℂ)
    (sample : ∀ n : ℕ, X < n → n ≤ 2*X+2 →
      amp a r (F n) = amp a r (atom (n : ZMod h) (mask 0 n))) :
    total X a r F = entry X (mask 0) (mask 2) := by
  have hu (n : ℕ) (hn : X < n) (hp : n.Prime) : IsUnit (n : ZMod h) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr (lt_of_le_of_lt hh hn)) (Nat.le_of_dvd (NeZero.pos h) hd)
  rw [total, candidates, sum_filter, entry]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn, hm⟩ := mem_Ioc.mp hn
  split
  · next hd =>
    rw [sample n hn (by omega), sample (n + 2) (by omega) (by omega)]
    exact paired_indicator ha hb hc hr h3 hd (hu n hn) (hu (n + 2) (by omega))
  · next hd =>
    by_cases hp : n.Prime
    · have hq : ¬ (n + 2).Prime := fun hq => hd (three_dvd (by omega) hp hq)
      simp [mask, hq]
    · simp [mask, hp]

theorem cofinal_of_energy (H : ℕ → ℕ) [∀ X, NeZero (H X)]
    (a r : ∀ X, ZMod (H X)) (F : ∀ X, ℕ → Char (H X) → ℂ)
    (sampled : ∀ X ≥ 3, total X (a X) (r X) (F X) = entry X (mask 0) (mask 2))
    (strict : ∀ N : ℕ, ∃ X ≥ N, 0 < total X (a X) (r X) (F X)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  intro N
  obtain ⟨X, hx, he⟩ := strict (max N 3)
  rw [sampled X (by omega)] at he
  obtain ⟨p, hp, hp1, hp2⟩ := (prime_entry_iff X).mp he
  exact ⟨p, lt_of_le_of_lt (by omega : N ≤ X) (mem_Ioc.mp hp).1, hp1, hp2⟩

end RiemannResearch.Analysis.TernaryTwinCriterion
