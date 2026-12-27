import RiemannResearch.Analysis.SignedWheelEnergy
import RiemannResearch.Analysis.DirichletTernaryTest
import RiemannResearch.Analysis.TernaryPairReadout
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.TwinJointGram
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact energy at a polynomial square level

The finite theorem uses the active even character equations explicitly.
The contour-corrected instance uses Dirichlet GRH. The application to the
smooth zero-only statistic in DirichletTernaryTest.md §4 is on paper.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.PolynomialWheelTest
open SignedWheelEnergy ParetoCharacterTrace TernaryPairReadout TwinJointGram
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletTernaryTest
variable {h : ℕ} [NeZero h]

def sites (X : ℕ) := (Ioc X (2 * X + 2)).filter Nat.Prime

def signed (P : Finset ℕ) := P.image (fun p : ℕ => (p : ℤ)) ∪ P.image (fun p : ℕ => -(p : ℤ))

lemma signed_iff (P : Finset ℕ) (n : ℤ) : n ∈ signed P ↔ n.natAbs ∈ P := by
  simp only [signed, mem_union, mem_image]
  constructor
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) <;> simpa using hp
  · intro hn
    by_cases hn' : 0 ≤ n
    · exact Or.inl ⟨n.natAbs, hn, by omega⟩
    · exact Or.inr ⟨n.natAbs, hn, by omega⟩

lemma split_signed {P : Finset ℕ} (hp : ∀ p ∈ P, 3 < p)
    {V : Type*} [AddCommMonoid V] (f : ℤ → V) :
    (∑ n ∈ signed P, f n) = ∑ p ∈ P, (f p + f (-(p : ℤ))) := by
  have hd : Disjoint (P.image (fun p : ℕ => (p : ℤ))) (P.image (fun p : ℕ => -(p : ℤ))) := by
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hn
    obtain ⟨q, _, he⟩ := mem_image.mp hm
    have := hp p hp'
    omega
  rw [signed, sum_union hd, sum_image (by intro p _ q _ he; simpa using he),
    sum_image (by intro p _ q _ he; simpa using he), sum_add_distrib]

lemma count (P : Finset ℕ) (hp : ∀ p ∈ P, 3 < p) :
    (∑ n ∈ signed P, pair (signed P) (fun _ => 1) n) =
      2 * ∑ p ∈ P, if p + 2 ∈ P then (1 : ℝ) else 0 := by
  rw [split_signed hp, sum_add_distrib]
  have hf : (∑ p ∈ P, pair (signed P) (fun _ => 1) (p : ℤ)) =
      ∑ p ∈ P, if p + 2 ∈ P then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro p _
    simp only [pair, signed_iff, show (-2 - (p : ℤ)).natAbs = p + 2 by omega, mul_one]
  have hg : (∑ p ∈ P, pair (signed P) (fun _ => 1) (-(p : ℤ))) =
      ∑ p ∈ P, if p - 2 ∈ P then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro p hpp
    have := hp p hpp
    simp only [pair, signed_iff, show (-2 - -(p : ℤ)).natAbs = p - 2 by omega, mul_one]
  rw [hf, hg, two_mul]
  congr 1
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun p _ => p - 2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hpp
    obtain ⟨h1,h2⟩ := mem_filter.mp hpp
    exact mem_filter.mpr ⟨h2, by rwa [Nat.sub_add_cancel (by have := hp p h1; omega)]⟩
  · intro p hpp q hqq he
    have := hp p (mem_filter.mp hpp).1
    have hq := hp q (mem_filter.mp hqq).1
    omega
  · intro p hpp
    obtain ⟨h1,h2⟩ := mem_filter.mp hpp
    exact ⟨p + 2, mem_filter.mpr ⟨h2, by simpa⟩, by simp⟩

lemma starts (X : ℕ) :
    (∑ p ∈ sites X, if p + 2 ∈ sites X then (1 : ℝ) else 0) = entry X (mask 0) (mask 2) := by
  have he : ((sites X).filter fun p => p + 2 ∈ sites X) =
      (Ioc X (2 * X)).filter fun p => p.Prime ∧ (p + 2).Prime := by
    ext n
    simp only [sites, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hl,_⟩,hp⟩,⟨_,hu⟩,hq⟩
      exact ⟨⟨hl, by omega⟩,hp,hq⟩
    · rintro ⟨⟨hl,hu⟩,hp,hq⟩
      exact ⟨⟨⟨hl,by omega⟩,hp⟩,⟨by omega,by omega⟩,hq⟩
  rw [← sum_filter, he, sum_filter, entry]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [mask, hp]

def reading (Z : Char h → ℂ) (a : ZMod h) := sector Z 1 a / (h.totient : ℂ)

lemma synthesis {P : Finset ℕ} (hp : ∀ p ∈ P, 3 < p)
    (hu : ∀ p ∈ P, IsUnit (p : ZMod h))
    (Z : Char h → ℂ) (hz : ∀ χ : Char h, χ (-1) = 1 → tau χ ≠ 0 →
      Z χ = -(∑ p ∈ P, χ p)) (a : ZMod h) (ha : IsUnit a) :
    reading Z a = wave (signed P) (fun _ => 1) a := by
  have he : sector Z 1 a = -(∑ p ∈ P, sector (atom (p : ZMod h) 1) 1 a) := by
    simp only [sector]
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro χ _
    rcases sign_square χ with h1 | h1
    · by_cases ht : tau χ = 0
      · simp [ht]
      · rw [hz χ h1 ht]
        simp only [atom, Complex.ofReal_one, mul_one, mul_neg, mul_sum]
    · simp [h1]
  rw [reading, he, neg_div, sum_div, wave, split_signed hp, neg_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro p hpp
  rw [even_atom ha (hu p hpp)]
  simp [evenWave, mode, TernarySignedEnergy.ζ]

theorem energy {X : ℕ} (hx : 12 ≤ X) (hh : (12 * X) ^ 2 = h)
    (Z : Char h → ℂ) (hz : ∀ χ : Char h, χ (-1) = 1 → tau χ ≠ 0 →
      Z χ = -(∑ p ∈ sites X, χ p)) :
    score (units h) (reading Z) = entry X (mask 0) (mask 2) := by
  have hp (p : ℕ) (hp : p ∈ sites X) : 3 < p := by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1
    omega
  have hu (p : ℕ) (hp : p ∈ sites X) : IsUnit (p : ZMod h) := by
    obtain ⟨hm,hhp⟩ := mem_filter.mp hp
    have ht := (mem_Ioc.mp hm).1
    rw [ZMod.isUnit_iff_coprime, ← hh]
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_right
    · exact hhp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by decide : 0 < 12) hd
        omega)
    · exact hhp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < X) hd
        omega)
  have ht : score (units h) (reading Z) =
      score (units h) (wave (signed (sites X)) (fun _ => 1)) := by
    unfold score
    have he : ∀ a ∈ units h, reading Z a = wave (signed (sites X)) (fun _ => 1) a :=
      fun a ha => synthesis hp hu Z hz a (mem_filter.mp ha).2
    exact congrArg (fun t : ℂ => (2 * t / ((units h).card : ℂ)).re)
      (sum_congr rfl (fun a ha => by rw [he a ha]))
  rw [ht, evaluate _ _ _ units_nonempty, count _ hp, starts]
  · ring
  · intro n hn m hm hk
    have hn' := (mem_Ioc.mp (mem_filter.mp ((signed_iff _ _).mp hn)).1).2
    have hm' := (mem_Ioc.mp (mem_filter.mp ((signed_iff _ _).mp hm)).1).2
    exact square_cancel hh _ hk (by omega)

def corrected (grh : GRH) (X : ℕ) (χ : Char h) :=
  -(∑ n ∈ Ioc X (2 * X + 2), clean grh n χ)

theorem contour_energy (grh : GRH) {X : ℕ} (hx : 12 ≤ X) (hh : (12 * X) ^ 2 = h) :
    score (units h) (reading (corrected grh X)) = entry X (mask 0) (mask 2) := by
  apply energy hx hh
  intro χ _ _
  rw [corrected, sites, sum_filter]
  congr 1
  apply sum_congr rfl
  intro n hn
  have := (mem_Ioc.mp hn).1
  rw [clean_eq grh (by omega : 3 ≤ n)]
  by_cases hp : n.Prime <;> simp [atom, mask, hp]

/--
info: 'RiemannResearch.Analysis.PolynomialWheelTest.contour_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contour_energy

end RiemannResearch.Analysis.PolynomialWheelTest
