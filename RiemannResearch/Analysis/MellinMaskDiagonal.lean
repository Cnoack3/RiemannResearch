/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZPrimeBlocks
import RiemannResearch.Analysis.MellinContourMask

/-!
# What a divisor mask on the prime starts costs

The left endpoint ranges over (X,2X] and the right endpoint can be 2X+2.
All formulas retain the composite loss with its sign. The asymptotic
uses only fixed-modulus prime theorems and a separate diagonal choice.
There is no assertion about a prescribed power of X as sieve level.
-/

noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinContourMask
open FMZPrimeBlocks ActualZeroOrdinate OneOrdinate

/-- One row of the mask is indexed by its prime start. -/
def divisorRow (D : Finset ℕ) (a : ℕ → ℝ) (p : ℕ) :=
  ∑ d ∈ D, hit 2 d p * a d

def diagonal (X : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) :=
  mass X (fun p => divisorRow D a p ^ 2)

def compositeLoss (X : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) :=
  mass X (fun p => if (p+2).Prime then 0 else divisorRow D a p ^ 2)

def mainForm (D : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ D, ∑ e ∈ D, density (Nat.lcm d e) * (a d * a e)

/-- Exact identity, including the right boundary. -/
theorem prime_balance {X : ℕ} {D : Finset ℕ} {a : ℕ → ℝ}
    (h1 : 1 ∈ D) (ha : a 1 = 1) (hx : ∀ d ∈ D, d ≤ X) :
    diagonal X D a - compositeLoss X D a = pairMass X 2 := by
  unfold diagonal compositeLoss mass pairMass shiftSet
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  rw [show (((P X).filter fun p => (p+2).Prime ∧ p+2 ≤ 2*X+2).card : ℝ) =
      ∑ _p ∈ (P X).filter (fun p => (p+2).Prime ∧ p+2 ≤ 2*X+2), (1:ℝ) by simp,
      sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have hu' : p+2 ≤ 2*X+2 := by omega
  by_cases hq : (p+2).Prime
  · have hrow : divisorRow D a p = 1 := by
      unfold divisorRow
      rw [sum_eq_single_of_mem 1 h1]
      · simp [hit,ha]
      · intro d hd hne
        have hn : ¬d ∣ p+2 := by
          intro h
          rcases (Nat.dvd_prime hq).mp h with he|he
          · exact hne he
          · have := hx d hd
            omega
        simp [hit,hn]
    simp [hq,hu',hrow]
  · simp [hq]

theorem lower_iff_loss {X : ℕ} {D : Finset ℕ} {a : ℕ → ℝ}
    (h1 : 1 ∈ D) (ha : a 1 = 1) (hx : ∀ d ∈ D, d ≤ X) (b : ℝ) :
    b ≤ pairMass X 2 ↔ compositeLoss X D a ≤ diagonal X D a - b := by
  rw [← prime_balance h1 ha hx]
  constructor <;> intro h <;> linarith

/-- Exact arithmetic expansion, with no restrictions on the sieve level. -/
theorem diagonal_expand (X : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) :
    diagonal X D a =
      ∑ d ∈ D, ∑ e ∈ D, mass X (hit 2 (Nat.lcm d e)) * (a d * a e) := by
  have hrow (p : ℕ) : divisorRow D a p ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, hit 2 (Nat.lcm d e) p * (a d * a e) := by
    rw [divisorRow,sq,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ p+2 <;> by_cases he : e ∣ p+2 <;>
      simp [hit,Nat.lcm_dvd_iff,hd,he]
  simp only [diagonal,hrow,mass_sum,mass_right]

/-- A quantitative reduction for arbitrary moving coefficients. -/
theorem diagonal_error (X : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) (ε : ℝ)
    (hε : ∀ d ∈ D, ∀ e ∈ D,
      |mass X (hit 2 (Nat.lcm d e)) - density (Nat.lcm d e)| ≤ ε) :
    |diagonal X D a - mainForm D a| ≤ ε * (∑ d ∈ D, |a d|)^2 := by
  rw [diagonal_expand,mainForm,sq,← mul_assoc,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [← sum_sub_distrib,mul_right_comm,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  rw [← sub_mul,abs_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hε d hd e he) (by positivity)

/-- The AP convergence below can be used only with a fixed finite support. -/
def Admissible (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, Nat.lcm d e = 1 ∨
    (2 < Nat.lcm d e ∧ Nat.Coprime 2 (Nat.lcm d e))

theorem diagonal_limit {D : Finset ℕ} (hD : Admissible D) (a : ℕ → ℝ) :
    Tendsto (fun X => diagonal X D a) atTop (𝓝 (mainForm D a)) := by
  simp only [diagonal_expand,mainForm]
  apply tendsto_finsetSum
  intro d hd
  apply tendsto_finsetSum
  intro e he
  have ht : Tendsto (fun X => mass X (hit 2 (Nat.lcm d e))) atTop
      (𝓝 (density (Nat.lcm d e))) := by
    rcases hD d hd e he with h|h
    · rw [h]
      have he : hit 2 1 = fun _ => 1 := by funext p; simp [hit]
      rw [he]
      simpa [density] using mass_one
    · exact hit_limit (by decide) h.1 h.2
  exact ht.mul_const _

theorem loss_limit {D : Finset ℕ} (hD : Admissible D) (h1 : 1 ∈ D)
    {a : ℕ → ℝ} (ha : a 1 = 1) :
    Tendsto (fun X => compositeLoss X D a) atTop (𝓝 (mainForm D a)) := by
  have ht := (diagonal_limit hD a).sub (sparse_pairs (h:=2) (by decide))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (D.sup id)] with X hx
  have hd : ∀ d ∈ D, d ≤ X := fun d h => (show d ≤ D.sup id from le_sup (f:=id) h).trans hx
  change diagonal X D a - pairMass X 2 = _
  rw [← prime_balance h1 ha hd]
  ring

/-- One unbounded schedule for both errors, even after amplification by
an arbitrary prescribed function of the mask index. No rate in X follows. -/
theorem joint_slow_limit (D : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hd : ∀ m, Admissible (D m)) (h1 : ∀ m, 1 ∈ D m) (ha : ∀ m, a m 1 = 1) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun X => c (r X) *
        (|diagonal X (D (r X)) (a (r X)) - mainForm (D (r X)) (a (r X))| +
         |compositeLoss X (D (r X)) (a (r X)) - mainForm (D (r X)) (a (r X))|))
        atTop (𝓝 0) := by
  let u := fun m X => c m * (|diagonal X (D m) (a m) - mainForm (D m) (a m)| +
    |compositeLoss X (D m) (a m) - mainForm (D m) (a m)|)
  have h (m : ℕ) : Tendsto (u m) atTop (𝓝 0) := by
    have hD := ((diagonal_limit (hd m) (a m)).sub_const (mainForm (D m) (a m))).abs
    have hE := ((loss_limit (hd m) (h1 m) (ha m)).sub_const (mainForm (D m) (a m))).abs
    simpa [u] using (hD.add hE).const_mul (c m)
  simpa only [u, sub_zero] using slow_exhaustion u (fun _ => 0) h

/-- The terminal window for partners is (X+1,2X+2]. The extra prime at
the lower end cannot match any shifted start. -/
def dyadicRead (A T : ℝ) (X : ℕ) :=
  shifted A T (P X) ((window ((X : ℝ) + 1)).filter Nat.Prime) (fun _ => 1)

theorem dyadic_exact {A T : ℝ} {X : ℕ} (h : Resolves A T ((X : ℝ) + 1)) :
    dyadicRead A T X = ((shiftSet X 2).card:ℝ) := by
  have hw : window ((X : ℝ) + 1) = Ioc (X+1) (2*X+2) := by
    have h₁ : (X:ℝ)+1 = ((X+1:ℕ):ℝ) := by push_cast; rfl
    have h₂ : 2*((X : ℝ) + 1) = ((2*X+2:ℕ):ℝ) := by push_cast; ring
    unfold window
    rw [h₂,h₁,Nat.floor_natCast,Nat.floor_natCast]
  have hp : ∀ p ∈ P X, p+2 ∈ window ((X : ℝ) + 1) := by
    intro p hh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hh).1
    rw [hw,mem_Ioc]
    omega
  unfold dyadicRead
  rw [h.shifted_eq hp (filter_subset _ _)]
  have he : ((P X).filter fun p => p+2 ∈ (window ((X : ℝ) + 1)).filter Nat.Prime) =
      shiftSet X 2 := by
    apply filter_congr
    intro p hh
    have hu := (mem_Ioc.mp (mem_filter.mp hh).1).2
    have hx : p+2 ≤ 2*X+2 := by omega
    simp [hp p hh,hx]
  rw [he]
  simp

theorem contour_balance (rh : RiemannHypothesis) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ X : ℕ in atTop, ∀ A : ℝ, 0 < A → cutoff A = ∅ →
      ∀ (D : Finset ℕ) (a : ℕ → ℝ), 1 ∈ D → a 1 = 1 → (∀ d ∈ D, d ≤ X) →
        diagonal X D a - compositeLoss X D a =
          FMZPrimeBlocks.scale X * dyadicRead A (L*((X : ℝ) + 1)) X := by
  obtain ⟨L,hL,hh⟩ := linear_height rh
  have ht : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun X : ℕ => (X:ℝ)) (g := fun X => (X:ℝ)+1)
      (fun X => by change (X : ℝ) ≤ (X : ℝ) + 1; linarith) tendsto_natCast_atTop_atTop
  refine ⟨L,hL,?_⟩
  filter_upwards [ht.eventually hh] with X h
  intro A ha hb D a h1 h2 h3
  rw [prime_balance h1 h2 h3,dyadic_exact (h A ha hb)]
  rfl

end RiemannResearch.Analysis.MellinContourMask
