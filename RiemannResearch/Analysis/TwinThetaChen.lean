/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinRoughArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import RiemannResearch.Analysis.TwinThetaPowers
import RiemannResearch.Analysis.TwinThetaBeforeAverage
import RiemannResearch.Analysis.TwinThetaGram
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# A centered Chen correlation for stationary theta moments

The enlarged row comes from P. Lewulis, Chen primes in arithmetic progressions,
Theorem 1.3, https://arxiv.org/pdf/1601.02873. We use the relative cut
y ≤ r^8 for each prime factor r of y. This only weakens the lower cutoff in
that theorem on its interval. The sieve bound and analytic centering are
paper inputs. The identities here hold before averaging over any primes,
characters or moduli. See TwinThetaChen.md for the remaining sign.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinThetaChen
open TwinThetaGram TwinThetaBeforeAverage TwinThetaPowers

variable (d : ℕ) [Fact d.Prime] {B : ℕ}

/-- The first and second prime-factor layers, counted with multiplicity. -/
def eligible (y : ℕ) : Prop :=
  y % 18480 = 1 ∧ legendreSym d (y : ℤ) = -1 ∧
  (y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 2) ∧
  ∀ r ∈ y.primeFactorsList, y ≤ r ^ 8

open scoped Classical in
def pairs (τ : (ZMod B)ˣ) (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun z => z.1.Prime ∧ eligible d (z.2 + 2) ∧
    partner τ z.1 = partner τ z.2

def parity (y : ℕ) : ℝ := (-1 : ℝ) ^ y.primeFactorsList.length

/-- The constants are +1 on semiprimes and -b on primes. -/
def contrast (b : ℝ) (y : ℕ) : ℝ :=
  ((1 - b) + (1 + b) * parity y) / 2

theorem prime_layer (y : ℕ) (hy : 1 < y) :
    eligible d y ∧ y.primeFactorsList.length = 1 ↔
    y % 18480 = 1 ∧ y.Prime ∧ legendreSym d (y : ℤ) = -1 := by
  constructor
  · rintro ⟨⟨hc,hl,_,_⟩,ho⟩
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp ho
    have hp := Nat.prime_of_mem_primeFactorsList
      (show r ∈ y.primeFactorsList by simp [hr])
    have he := Nat.prod_primeFactorsList (by omega : y ≠ 0)
    simp only [hr, List.prod_cons, List.prod_nil, mul_one] at he
    exact ⟨hc, he ▸ hp, hl⟩
  · rintro ⟨hc,hp,hl⟩
    have ho := Nat.primeFactorsList_prime hp
    have h1 : y.primeFactorsList.length = 1 := by simp [ho]
    refine ⟨⟨hc,hl,Or.inl h1,?_⟩,h1⟩
    intro r hr
    have he : r = y := by simpa [ho] using hr
    rw [he]
    simpa using (Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 8))

theorem prime_pairs (τ : (ZMod B)ˣ) (s : Finset ℕ) :
    (pairs d τ s).filter (fun z => (z.2 + 2).primeFactorsList.length = 1) =
      fibre d τ s := by
  classical
  ext ⟨i,j⟩
  have hr : rightRow d j = 1 ↔ eligible d (j + 2) ∧
      (j + 2).primeFactorsList.length = 1 := by
    rw [prime_layer d _ (by omega), ← weight_test d (show 1 < j + 2 by omega)]
    simp [rightRow, curvature_eq]
  simp only [pairs, fibre, mem_filter, hr]
  tauto

/-- One kernel on all ordered pairs, allowing a signed right-row weight. -/
def readout (τ : (ZMod B)ˣ) (s : Finset ℕ) (f : ℕ → ℝ) (t η : ℝ) : ℝ :=
  ∑ z ∈ pairs d τ s, f (z.2 + 2) * kernel 2 t (-1) η z.1 z.2

def harmonic (τ : (ZMod B)ˣ) (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ z ∈ pairs d τ s, f (z.2 + 2) * wave t z.1 z.2

theorem stationary_five (τ : (ZMod B)ˣ) (s : Finset ℕ) (f : ℕ → ℝ) (t η : ℝ) :
    readout d τ s f t η =
      (35 / 8 - η ^ 4) * harmonic d τ s f 0 +
      7 * harmonic d τ s f t + 7 / 2 * harmonic d τ s f (2 * t) +
      harmonic d τ s f (3 * t) + 1 / 8 * harmonic d τ s f (4 * t) := by
  unfold readout harmonic
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [kernel, wave, zero_mul, Real.cos_zero, mul_assoc]
  simp only [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, Real.cos_two_mul, Real.cos_three_mul]
  ring

theorem centered_exact (τ : (ZMod B)ˣ) (s : Finset ℕ) (b t η : ℝ) :
    readout d τ s 1 t η - readout d τ s (contrast b) t η =
      (1 + b) * mixed d τ s (kernel 2 t (-1) η) := by
  classical
  unfold readout mixed
  rw [← prime_pairs, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have he := (mem_filter.mp hz).2.2.1
  rcases he.2.2.1 with h | h <;> norm_num [contrast, parity, h]
  ring

theorem strict_iff_gap {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    (hH : X ≤ B + H) {t : ℝ} (ht : t * Real.log 2 = Real.pi)
    (hc : (2 * (H : ℝ) + 1) * flatRadius X H t ^ (2 * 2) < 2 ^ (2 * 2)) :
    readout d τ (Ioc X (2 * X)) (contrast (Real.log 7)) t (flatRadius X H t) <
      readout d τ (Ioc X (2 * X)) 1 t (flatRadius X H t) ↔
      0 < gap d (Ioc X (2 * X)) := by
  rw [← sub_pos, centered_exact, ← flat_iff d τ hB hH 2 ht hc]
  have hp : 0 < 1 + Real.log 7 := by
    have := Real.log_pos (show (1 : ℝ) < 7 by norm_num)
    linarith
  exact mul_pos_iff_of_pos_left hp

#print axioms stationary_five
#print axioms centered_exact
#print axioms strict_iff_gap

/-- Both the enlarged and the original source have the same geometry. -/
def extras (τ : (ZMod B)ˣ) (s : Finset ℕ) :=
  (pairs d τ s).filter (fun z => z.1 ≠ z.2)

def count (τ : (ZMod B)ˣ) (s : Finset ℕ) : ℕ :=
  ((pairs d τ s).filter (fun z => z.1 = z.2)).card

theorem split_reference (τ : (ZMod B)ˣ) (s : Finset ℕ) (t η : ℝ) :
    readout d τ s 1 t η = (count d τ s : ℝ) * (16 - η ^ 4) +
      ∑ z ∈ extras d τ s, kernel 2 t (-1) η z.1 z.2 := by
  unfold readout extras count
  simp only [Pi.one_apply, one_mul]
  rw [← sum_filter_add_sum_filter_not (pairs d τ s) (fun z => z.1 = z.2)
    (fun z => kernel 2 t (-1) η z.1 z.2)]
  congr 1
  have hd (z : ℕ × ℕ) (hz : z ∈ (pairs d τ s).filter (fun z => z.1 = z.2)) :
      kernel 2 t (-1) η z.1 z.2 = 16 - η ^ 4 := by
    rw [(mem_filter.mp hz).2]
    norm_num [kernel, wave, angle]
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul]

theorem extra_geometry {X : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    {z : ℕ × ℕ} (hz : z ∈ extras d τ (Ioc X (2 * X))) :
    (X < z.1 ∧ z.1 ≤ 2 * X) ∧ (X < z.2 ∧ z.2 ≤ 2 * X) ∧
      (z.2 = z.1 + B ∨ z.1 = z.2 + B) := by
  classical
  obtain ⟨hz₁,hne⟩ := mem_filter.mp hz
  obtain ⟨hm,_,_,h⟩ := mem_filter.mp hz₁
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  refine ⟨mem_Ioc.mp hi, mem_Ioc.mp hj, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (partner_step τ hB hi hj hlt h)
  · exact Or.inr (partner_step τ hB hj hi hgt h.symm)

theorem extra_card {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    (hH : X ≤ B + H) : (extras d τ (Ioc X (2 * X))).card ≤ 2 * H := by
  let ends := Ioc X (X + H) ∪ Ioc (X + B) (2 * X)
  have h : (extras d τ (Ioc X (2 * X))).card ≤ ends.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
    · intro z hz
      have hh := extra_geometry d τ hB hz
      change z.1 ∈ ends
      simp only [ends, mem_union, mem_Ioc]
      omega
    · intro z hz w hw heq
      have h₁ := extra_geometry d τ hB hz
      have h₂ := extra_geometry d τ hB hw
      change z.1 = w.1 at heq
      exact Prod.ext heq (by omega)
  apply h.trans
  exact (card_union_le _ _).trans (by rw [Nat.card_Ioc, Nat.card_Ioc]; omega)
theorem extra_close {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B) (hH : X ≤ B + H)
    {t : ℝ} (ht : t * Real.log 2 = Real.pi) {z : ℕ × ℕ}
    (hz : z ∈ extras d τ (Ioc X (2 * X))) :
    |wave t z.1 z.2 - (-1)| ≤ flatRadius X H t := by
  have key (i j : ℕ) (hi : X < i) (hj : j ≤ 2 * X) (he : j = i + B) :
      |wave t i j - (-1)| ≤ flatRadius X H t := by
    let y := t * (angle i j - Real.log 2)
    have hy : |y| ≤ |t| * (((H : ℝ) + 1) / (X + 1)) := by
      rw [show y = t * (angle i j - Real.log 2) from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left (short_log hH hi hj he) (abs_nonneg _)
    have hp : Real.cos y = -wave t i j := by
      simp only [y, mul_sub, ht, Real.cos_sub, Real.cos_pi, Real.sin_pi, wave]
      ring
    rw [show wave t i j - (-1) = 1 - Real.cos y by linarith,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one y))]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hs
    unfold flatRadius
    have hw := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := y / 2)) 2
    rw [sq_abs, sq_abs] at hw
    have hc : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have hh := Real.cos_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at hh
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    linarith
  obtain ⟨hi,hj,h|h⟩ := extra_geometry d τ hB hz
  · exact key _ _ hi.1 hj.2 h
  · have heq : wave t z.1 z.2 = wave t z.2 z.1 := by
      unfold wave angle
      rw [← neg_sub ((Real.log (z.1 + 2 : ℕ))) (Real.log (z.2 + 2 : ℕ)), mul_neg, Real.cos_neg]
    rw [heq]
    exact key _ _ hj.1 hi.2 h


theorem reference_bounds {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B)
    (hH : X ≤ B + H) {t : ℝ} (ht : t * Real.log 2 = Real.pi) :
    let s := Ioc X (2 * X)
    let η := flatRadius X H t
    (count d τ s : ℝ) * (16 - η ^ 4) - 2 * H * η ^ 4 ≤ readout d τ s 1 t η ∧
    readout d τ s 1 t η ≤ (count d τ s : ℝ) * (16 - η ^ 4) := by
  intro s η
  rw [split_reference]
  have hk (z : ℕ × ℕ) (hz : z ∈ extras d τ s) :
      -(η ^ 4) ≤ kernel 2 t (-1) η z.1 z.2 ∧ kernel 2 t (-1) η z.1 z.2 ≤ 0 :=
    signed (k := 2) (extra_close d τ hB hH ht hz)
  have h₁ := sum_le_sum fun z hz => (hk z hz).1
  have h₂ := sum_nonpos fun z hz => (hk z hz).2
  simp only [sum_const, nsmul_eq_mul, mul_neg] at h₁
  have hn : 0 ≤ η ^ 4 := by positivity
  have hc : ((extras d τ s).card : ℝ) ≤ 2 * H := by
    exact_mod_cast extra_card d τ hB hH
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc hn]

#print axioms reference_bounds

/-- The last dyadic detail, doubled to avoid denominators. -/
def lastDetail (R : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (t η : ℝ) : ℝ :=
  2 * readout d (1 : (ZMod (2 * R))ˣ) s f t η -
    readout d (1 : (ZMod R)ˣ) s f t η

def sibling (R : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (t η : ℝ) : ℝ :=
  readout d (1 : (ZMod R)ˣ) s f t η -
    readout d (1 : (ZMod (2 * R))ˣ) s f t η

theorem detail_identity (R : ℕ) (s : Finset ℕ) (b t η : ℝ) :
    readout d (1 : (ZMod (2 * R))ˣ) s 1 t η -
      lastDetail d R s (contrast b) t η - sibling d R s (contrast b) t η =
      (1 + b) * mixed d (1 : (ZMod (2 * R))ˣ) s (kernel 2 t (-1) η) := by
  rw [← centered_exact]
  unfold lastDetail sibling
  ring

/-- Only a one-sided upper bound on the centered last detail is needed.
The sibling correction must be accounted for at the chosen precision. -/
theorem twin_of_detail {X H R : ℕ} (hB : X < 2 * (2 * R))
    (hH : X ≤ 2 * R + H) {t : ℝ} (ht : t * Real.log 2 = Real.pi)
    (h : let s := Ioc X (2 * X)
         let η := flatRadius X H t
         lastDetail d R s (contrast (Real.log 7)) t η +
           sibling d R s (contrast (Real.log 7)) t η <
         (count d (1 : (ZMod (2 * R))ˣ) s : ℝ) * (16 - η ^ 4) - 2 * H * η ^ 4) :
    ∃ p ∈ Ioc X (2 * X), hit d p := by
  let τ : (ZMod (2 * R))ˣ := 1
  have hl := (reference_bounds d τ hB hH ht).1
  have hpos := lt_of_lt_of_le h hl
  have he := detail_identity d R (Ioc X (2 * X)) (Real.log 7) t (flatRadius X H t)
  have hp : 0 < 1 + Real.log 7 := by
    linarith [Real.log_pos (show (1 : ℝ) < 7 by norm_num)]
  apply hit_of_positive d τ _ 2 t (-1) (flatRadius X H t)
    (fun _ hz => flat_close d τ hB hH ht hz)
  apply (mul_pos_iff_of_pos_left hp).mp
  rw [← he]
  unfold τ at hpos
  linarith only [hpos]

#print axioms detail_identity
#print axioms twin_of_detail

open scoped Classical in
/-- Prime starts whose upper neighbor is in the enlarged layer. -/
def starts (X : ℕ) : Finset ℕ :=
  ((Ioc X (2 * X)).filter Nat.Prime).filter fun p => eligible d (p + 2)

theorem count_eq (τ : (ZMod B)ˣ) (X : ℕ) :
    count d τ (Ioc X (2 * X)) = (starts d X).card := by
  classical
  have he : (pairs d τ (Ioc X (2 * X))).filter (fun z => z.1 = z.2) =
      (starts d X).image (fun p => (p, p)) := by
    ext ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simp [pairs, starts, and_assoc]
    · simp [h, Ne.symm h, Finset.mem_image]
  unfold count
  rw [he, card_image_of_injective]
  intro i j h
  exact congrArg Prod.fst h

open scoped Classical in
def centeredRow (b : ℝ) (m : ℕ) : ℝ :=
  if eligible d m then contrast b m else 0

/-- Unnormalized real Fourier pairing with the positive translation by two. -/
def spectrum (X : ℕ) (b α : ℝ) : ℝ :=
  ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, ∑ m ∈ Ioc (X + 2) (2 * X + 2),
    centeredRow d b m * TwinRoughLiouville.wave p m α

theorem fourier_diagonal (X : ℕ) (b : ℝ) :
    (∫ α in (0 : ℝ)..1, spectrum d X b α) =
      ∑ p ∈ starts d X, contrast b (p + 2) := by
  classical
  unfold spectrum starts
  rw [intervalIntegral.integral_finsetSum (by
    intro p _
    apply Continuous.intervalIntegrable
    unfold TwinRoughLiouville.wave
    fun_prop)]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl ?_
  intro p hp
  have hi := mem_Ioc.mp (mem_filter.mp hp).1
  have hm : p + 2 ∈ Ioc (X + 2) (2 * X + 2) := mem_Ioc.mpr (by omega)
  rw [intervalIntegral.integral_finsetSum (by
    intro m _
    apply Continuous.intervalIntegrable
    unfold TwinRoughLiouville.wave
    fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, TwinRoughLiouville.wave_integral]
  simp [mul_ite, hm, eq_comm (a := p + 2), centeredRow]

theorem fourier_exact (X : ℕ) (b : ℝ) :
    (∫ α in (0 : ℝ)..1, spectrum d X b α) =
      ((starts d X).card : ℝ) -
        (1 + b) * cross (Ioc X (2 * X)) leftRow (rightRow d) := by
  classical
  have he : (starts d X).filter (fun p => (p + 2).primeFactorsList.length = 1) =
      (Ioc X (2 * X)).filter (hit d) := by
    ext p
    simp only [starts, mem_filter, hit, and_assoc, prime_layer d (p + 2) (by omega)]
  rw [fourier_diagonal, mixed_count, ← he]
  have hw (p : ℕ) (hp : p ∈ starts d X) : contrast b (p + 2) =
      1 - (1 + b) * (if (p + 2).primeFactorsList.length = 1 then (1 : ℝ) else 0) := by
    have hh := (mem_filter.mp hp).2
    rcases hh.2.2.1 with h | h <;> norm_num [contrast, parity, h]
    ring
  rw [sum_congr rfl hw, sum_sub_distrib, ← mul_sum]
  simp

/-- The inequality on an unbounded family remains an arithmetic hypothesis. -/
theorem twins_of_fourier
    (h : ∀ N : ℕ, ∃ X ≥ N,
      (∫ α in (0 : ℝ)..1, spectrum d X (Real.log 7) α) < ((starts d X).card : ℝ)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  classical
  apply twins_of_gap d
  intro N
  obtain ⟨X,hX,hlt⟩ := h N
  rw [fourier_exact, mixed_count] at hlt
  refine ⟨X,hX,?_⟩
  rw [strict_iff, ← filter_nonempty_iff, ← card_pos]
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, sub_zero] at hlt
  exact lt_irrefl _ hlt

#print axioms count_eq
#print axioms fourier_exact
#print axioms twins_of_fourier

end RiemannResearch.Analysis.TwinThetaChen
