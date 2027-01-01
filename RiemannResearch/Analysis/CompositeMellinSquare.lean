import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinZero
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-!
# The exact width-zero screen

Source: the user's prime-square observation for the screened Mellin trace.
The least possible width forces the two proper factors to coincide. A square
can occur only at the right endpoint, and only above a start in class 23.
-/

noncomputable section
open Finset
open scoped Classical

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace

/-- Odd squares are one modulo eight. The factor at three then gives modulus 24. -/
theorem prime_square_mod_24 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ^ 2 % 24 = 1 := by
  change p ^ 2 ≡ 1 [MOD 8 * 3]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp
  constructor
  · change p ^ 2 % 8 = 1
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have he : 2 ∣ k * (k + 1) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    obtain ⟨j, hj⟩ := he
    have hsq : p ^ 2 = 8 * j + 1 := by
      rw [hk]
      nlinarith only [hj]
    omega
  · change p ^ 2 % 3 = 1
    have hu := prime_mod_ne hp (by omega : 1 < 3) hp3
    rw [pow_two, Nat.mul_mod]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> rw [h]

private theorem equal_factors {a b : ℕ} (h : (a + b) ^ 2 ≤ 4 * (a * b)) : a = b := by
  have hi : ((a : ℤ) + b) ^ 2 ≤ 4 * ((a : ℤ) * b) := by exact_mod_cast h
  have hz : ((a : ℤ) - b) ^ 2 = 0 :=
    le_antisymm (by nlinarith only [hi]) (sq_nonneg _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- A prime divisor is one of the equal proper factors in the composite case. -/
theorem narrow_zero_iff {m : ℕ} (hm : 3 < m) :
    Narrow 0 m ↔ m.Prime ∨ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ m = p ^ 2 := by
  constructor
  · intro hs
    by_cases hpr : m.Prime
    · exact Or.inl hpr
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hlt : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
      (fun h => hpr (h ▸ hp))
    have hp2 := hp.two_le
    have hp3 : 3 < p := by
      have ho := hs.1
      have hu := hs.2.1
      have hd' := Nat.mod_eq_zero_of_dvd hd
      by_contra! h
      rcases (show p = 2 ∨ p = 3 by omega) with e | e <;> rw [e] at hd' <;> omega
    obtain ⟨q, hq⟩ := hd
    have hqpos : 0 < q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hq
      omega
    have hql : q < m := by
      have := Nat.mul_le_mul_right q hp2
      omega
    have hb := hs.2.2 p q hlt hql hq.symm
    rw [hq] at hb
    have he : p = q := equal_factors (by simpa using hb)
    exact Or.inr ⟨p, hp, hp3, by rw [hq, ← he, pow_two]⟩
  · rintro (hp | ⟨p, hp, hp3, rfl⟩)
    · exact prime_narrow hm hp 0
    have hmod := prime_square_mod_24 hp hp3
    refine ⟨by omega, by omega, ?_⟩
    intro a b ha hb hab
    have ha1 : a ≠ 1 := by
      rintro rfl
      rw [one_mul] at hab
      omega
    have hb1 : b ≠ 1 := by
      rintro rfl
      rw [mul_one] at hab
      omega
    obtain ⟨rfl, rfl⟩ := (hp.mul_eq_prime_sq_iff ha1 hb1).mp hab
    nlinarith

/-- The left endpoint cannot be a prime square, since then three divides the right. -/
theorem narrow_zero_pair_iff {n : ℕ} (hn : 3 < n) :
    Narrow 0 n ∧ Narrow 0 (n + 2) ↔
      n.Prime ∧ ((n + 2).Prime ∨ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ n + 2 = p ^ 2) := by
  rw [← narrow_zero_iff (show 3 < n + 2 by omega)]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, hb⟩
    rcases (narrow_zero_iff hn).mp ha with hp | ⟨p, hp, hp3, he⟩
    · exact hp
    have hu := hb.2.1
    have hs := prime_square_mod_24 hp hp3
    omega
  · exact fun h => ⟨prime_narrow hn h.1 0, h.2⟩

def squareStarts (X : ℕ) : Finset ℕ := screened X 0 \ twinSites X

theorem mem_squareStarts {X n : ℕ} (hx : 6 ≤ X) :
    n ∈ squareStarts X ↔ X < n ∧ n ≤ 2 * X ∧ n.Prime ∧
      ∃ p : ℕ, p.Prime ∧ 3 < p ∧ n + 2 = p ^ 2 := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := mem_sdiff.mp h
    obtain ⟨hi, hab⟩ := mem_filter.mp hs
    obtain ⟨hl, hu, _⟩ := sites_mem hi
    obtain ⟨hp, hq⟩ := (narrow_zero_pair_iff (by omega : 3 < n)).mp hab
    exact ⟨hl, hu, hp, hq.resolve_left fun hq' =>
      ht (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, hp, hq'⟩)⟩
  · rintro ⟨hl, hu, hp, p, hpp, hp3, he⟩
    have hs := prime_square_mod_24 hpp hp3
    have hsite : n ∈ sites X := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, by omega⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hsite,
      (narrow_zero_pair_iff (by omega : 3 < n)).mpr
        ⟨hp, Or.inr ⟨p, hpp, hp3, he⟩⟩⟩, ?_⟩
    intro ht
    have hq : (n + 2).Prime := (mem_filter.mp ht).2.2
    rw [he] at hq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hq

theorem squareStarts_mod {X n : ℕ} (hx : 6 ≤ X) (hn : n ∈ squareStarts X) :
    n % 24 = 23 := by
  obtain ⟨_, _, _, p, hp, hp3, he⟩ := (mem_squareStarts hx).mp hn
  have hs := prime_square_mod_24 hp hp3
  omega

theorem squareStarts_imbalance {X n : ℕ} (hx : 6 ≤ X) (hn : n ∈ squareStarts X) :
    imbalance n = 1 := by
  obtain ⟨_, _, hp, p, _, _, he⟩ := (mem_squareStarts hx).mp hn
  have hq : ¬ (n + 2).Prime := by
    rw [he]
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  simp [imbalance, CalibratedTwins.indicator, hp, hq]

theorem squareStarts_disjoint (X : ℕ) : Disjoint (twinSites X) (squareStarts X) := by
  exact disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp hs).2 ht

theorem screened_zero_union {X : ℕ} (hx : 6 ≤ X) :
    screened X 0 = twinSites X ∪ squareStarts X := by
  ext n
  constructor
  · intro hs
    by_cases ht : n ∈ twinSites X
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs, ht⟩)
  · intro h
    rcases mem_union.mp h with ht | hs
    · obtain ⟨hl, _, ho, hu⟩ := twin_site_data hx ht
      obtain ⟨hi, hp, hq⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, by omega⟩,
        prime_narrow (by omega) hp 0, prime_narrow (by omega) hq 0⟩
    · exact (mem_sdiff.mp hs).1

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.narrow_zero_iff,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.narrow_zero_pair_iff,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.mem_squareStarts,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.squareStarts_mod,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.squareStarts_imbalance,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.screened_zero_union] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
