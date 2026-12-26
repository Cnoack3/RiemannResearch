/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoCharacterTrace

/-!
# Exact local loss in the primitive gap-two trace

The nontrivial frequencies on a three-point fiber have zero total.
The area of the triangle of their values measures the deficit from
one half of the energy. We also retain the three orientations of a
covariance kernel supported on the diagonal and at distance two.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.ParetoTernaryTrace

variable {h : ℕ}

theorem fiber_zero (r : ZMod h) (hr : r^3 = 1)
    (c : DirichletCharacter ℂ h → ℂ)
    (I : Finset (DirichletCharacter ℂ h)) (hi : ∀ χ ∈ I, χ r ≠ 1)
    (a : ZMod h) :
    (∑ χ ∈ I, c χ * χ a) + (∑ χ ∈ I, c χ * χ (a*r)) +
      (∑ χ ∈ I, c χ * χ (a*r^2)) = 0 := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun χ hχ => ?_
  have ht : (χ r)^3 = 1 := by rw [← map_pow, hr, map_one]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hi χ hχ))
  simp only [map_mul, map_pow, mul_zero]
  linear_combination (c χ * χ a) * ht

theorem phase_square {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    (a b c : ℝ) :
    ‖(a:ℂ) + ω * b + conj ω * c‖^2 =
      a^2 + b^2 + c^2 - a*b - a*c - b*c := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_add, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  calc
    _ = (a:ℂ)^2 + a*(b+c)*(ω + conj ω) + (b-c)^2*(ω*conj ω) +
        b*c*(ω + conj ω)^2 := by ring
    _ = _ := by rw [hs, hp]; ring

def trace3 (ω x y z : ℂ) : ℂ :=
  ((‖x‖^2 : ℝ):ℂ) + ω * ((‖y‖^2 : ℝ):ℂ) + conj ω * ((‖z‖^2 : ℝ):ℂ)

theorem loss {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    {x y z : ℂ} (ht : x+y+z = 0) :
    (‖x‖^2 + ‖y‖^2 + ‖z‖^2)^2 - 4 * ‖trace3 ω x y z‖^2 =
      12 * (x.re * y.im - x.im * y.re)^2 := by
  have hz : z = -(x+y) := by linear_combination ht
  rw [trace3, phase_square hs hp, hz, norm_neg]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

theorem half {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    {x y z : ℂ} (ht : x+y+z = 0) :
    2 * ‖trace3 ω x y z‖ ≤ ‖x‖^2 + ‖y‖^2 + ‖z‖^2 := by
  have h0 : 0 ≤ ‖x‖^2 + ‖y‖^2 + ‖z‖^2 := by positivity
  have h1 := loss hs hp ht
  nlinarith [sq_nonneg (x.re * y.im - x.im * y.re)]

theorem sharp {ω : ℂ} (hs : ω + conj ω = -1) :
    trace3 ω 2 (-1) (-1) = 3 := by
  norm_num [trace3]
  linear_combination hs

theorem half_sum {ι : Type*} (I : Finset ι) (u x y z : ι → ℂ)
    {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    (hu : ∀ i ∈ I, ‖u i‖ = 1) (ht : ∀ i ∈ I, x i + y i + z i = 0) :
    2 * ‖∑ i ∈ I, u i * trace3 ω (x i) (y i) (z i)‖ ≤
      ∑ i ∈ I, (‖x i‖^2 + ‖y i‖^2 + ‖z i‖^2) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, hu i hi, one_mul]
  exact half hs hp (ht i hi)

def cov (d b : ℕ → ℂ) (n m : ℕ) : ℂ :=
  (if n = m then d n else 0) + (if n+2 = m then b n else 0) +
    (if m+2 = n then b m else 0)

/-- Retain all three contributions before using the Ramanujan zeros. -/
theorem cov_trace (I : Finset ℕ) (d b : ℕ → ℂ) (R : ℤ → ℂ) :
    (∑ n ∈ I, ∑ m ∈ I, R ((n:ℤ)-m+2) * cov d b n m) =
    R 2 * (∑ n ∈ I, d n) +
      (R 0 + R 4) * ∑ n ∈ I, if n+2 ∈ I then b n else 0 := by
  classical
  simp only [cov, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [add_mul, ← add_assoc]
  congr 1
  · congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      simp [hn]
    · rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      simp [mul_ite]
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    simp [mul_ite]

theorem cov_forward (I : Finset ℕ) (d b : ℕ → ℂ) {R : ℤ → ℂ}
    (h0 : R 0 = 1) (h2 : R 2 = 0) (h4 : R 4 = 0) :
    (∑ n ∈ I, ∑ m ∈ I, R ((n:ℤ)-m+2) * cov d b n m) =
      ∑ n ∈ I, if n+2 ∈ I then b n else 0 := by
  rw [cov_trace, h0, h2, h4]
  ring

/--
info: 'RiemannResearch.Analysis.ParetoTernaryTrace.fiber_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiber_zero

/--
info: 'RiemannResearch.Analysis.ParetoTernaryTrace.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loss

/--
info: 'RiemannResearch.Analysis.ParetoTernaryTrace.half_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_sum

/--
info: 'RiemannResearch.Analysis.ParetoTernaryTrace.cov_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cov_trace

end RiemannResearch.Analysis.ParetoTernaryTrace
end
