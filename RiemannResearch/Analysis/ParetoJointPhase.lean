/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoCharacterTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Fourier.ZMod

/-!
# Joint residue tests and two-ordinate phases

For the gap-two program, the transform on residue classes has a bound
independent of their number after averaging. The zero transform uses
a complete finite critical-line window for each Dirichlet character.
The asymptotic character average is a separate analytic obligation.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.ParetoJointPhase
open ParetoCharacterTrace

variable {D : ℕ} [NeZero D]

theorem additive_dot (i j : ZMod D) :
    (∑ v : ZMod D, ZMod.stdAddChar (i*v) * conj (ZMod.stdAddChar (j*v))) =
      if i = j then (D:ℂ) else 0 := by
  simp only [add_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  by_cases h : i = j
  · subst i
    simp [ZMod.card]
  rw [if_neg h]
  simpa only [AddChar.mulShift_apply, mul_comm] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D (sub_ne_zero.mpr h))

/-- Finite character transform of a single folded row. -/
def wave (f : ZMod D → ℂ) (v : ZMod D) := ∑ i, ZMod.stdAddChar (i*v) * f i

theorem wave_parseval (f : ZMod D → ℂ) :
    (∑ v, ‖wave f v‖^2) = D * ∑ i, ‖f i‖^2 := by
  have hh : (∑ v, wave f v * conj (wave f v)) =
      (D:ℂ) * ∑ i, f i * conj (f i) := by
    simp only [wave, map_sum, map_mul, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    calc
      _ = ∑ j, (∑ v : ZMod D, ZMod.stdAddChar (i*v) * conj (ZMod.stdAddChar (j*v))) *
          (f i * conj (f j)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun v _ => by ring
      _ = _ := by simp [additive_dot, ite_mul]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using hh

/-- The index includes the alternating sign in the coefficient. -/
def foldRow {ι : Type*} (J : Finset ι) (r : ι → ZMod D) (w : ι → ℂ) (b : ZMod D) :=
  ∑ i ∈ J, if r i = b then w i else 0

theorem fold_wave {ι : Type*} (J : Finset ι) (r : ι → ZMod D) (w : ι → ℂ) (v : ZMod D) :
    wave (foldRow J r w) v = ∑ j ∈ J, ZMod.stdAddChar (r j * v) * w j := by
  simp only [wave, foldRow, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

theorem weighted_budget (f g m : ZMod D → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) :
    (∑ v, ‖m v * wave f v * conj (wave g v)‖)^2 ≤
      (D:ℝ)^2 * (∑ i, ‖f i‖^2) * ∑ i, ‖g i‖^2 := by
  calc
    _ ≤ (∑ v, ‖wave f v‖ * ‖wave g v‖)^2 := by
      refine pow_le_pow_left₀ (by positivity) (sum_le_sum fun v _ => ?_) 2
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hm _)) (norm_nonneg _)
    _ ≤ _ := by
      have h := sum_mul_sq_le_sq_mul_sq univ (fun v => ‖wave f v‖) (fun v => ‖wave g v‖)
      rw [wave_parseval, wave_parseval] at h
      exact h.trans (le_of_eq (by ring))

/-- Every translate of a zero-mean weight on the unit classes sums to zero. -/
theorem orbit_cancel (m : (ZMod D)ˣ → ℂ) (hm : ∑ a, m a = 0) (s : (ZMod D)ˣ) :
    ∑ a, m (s*a) = 0 := by
  exact (Equiv.sum_comp (Equiv.mulLeft s) m).trans hm

/-- The weighted twist on each triple, with the orientation of the gap +2. -/
def projected (ω x y z : ℂ) := (x + ω*y + conj ω*z) / 3

theorem bilinear_triple {ω x y z p q r : ℂ}
    (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    (h : x + y + z = 0) (k : p + q + r = 0) :
    (x*p + conj ω*y*q + ω*z*r)/3 = projected ω x y z * projected ω p q r := by
  have ha : conj ω = -1 - ω := by linear_combination hs
  have hb : ω^2 + ω + 1 = 0 := by linear_combination ω * hs - hp
  have hz : z = -(x+y) := by linear_combination h
  have hr : r = -(p+q) := by linear_combination k
  rw [projected, projected, hz, hr, ha]
  linear_combination -((x+2*y)*(p+2*q)/9) * hb

theorem real_triple {ω x y z : ℂ}
    (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    (h : x + y + z = 0) (hx : conj x = x) (hy : conj y = y) (hz : conj z = z) :
    (x*conj x + conj ω*y*conj y + ω*z*conj z)/3 =
      (conj (projected (conj ω) x y z))^2 := by
  rw [hx, hy, hz, bilinear_triple hs hp h h, sq]
  simp only [projected, map_div₀, map_add, map_mul, starRingEnd_self_apply,
    hx, hy, hz, map_ofNat]

variable {h : ℕ} [NeZero h]

/-- Complete finite lists on the critical line, without multiplicity.
The analytic interpretation as the full zero packet uses GRH and simplicity. -/
structure Window (h : ℕ) [NeZero h] (M : ℝ) where
  ords : Char h → Finset ℝ
  exact_mem : ∀ (χ : Char h) (t : ℝ), t ∈ ords χ ↔
    |t| ≤ M ∧ DirichletCharacter.LFunction χ ((1:ℂ)/2 + Complex.I * t) = 0

def osc (s t : ℝ) : ℂ := Complex.exp (Complex.I * (s:ℂ) * (t:ℂ))

theorem osc_diff (s t u : ℝ) :
    osc s t * osc (-s) u = osc s (t-u) := by
  rw [osc, osc, osc, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 1
  ring

variable {M : ℝ}

def packet (W : Window h M) (G : ℝ → ℂ) (L s : ℝ) (χ : Char h) :=
  ∑ t ∈ W.ords χ, (G t * osc L t) * osc s t

def factor (a : ZMod h) (χ : Char h) : ℂ :=
  ((1 + χ (-1)) / 2) * (χ a * tau χ) / (h.totient : ℂ)

def evenRow (W : Window h M) (G : ℝ → ℂ) (L s : ℝ) (a : ZMod h) :=
  ∑ χ, factor a χ * packet W G L s χ

theorem sector_eq (W : Window h M) (G : ℝ → ℂ) (L s : ℝ) (a : ZMod h) :
    evenRow W G L s a = sector (packet W G L s) 1 a / (h.totient:ℂ) := by
  rw [evenRow, sector, sum_div]
  refine sum_congr rfl fun χ _ => ?_
  unfold factor
  ring

def coeff (ω : ℂ) (a b c : ZMod h) (χ : Char h) :=
  projected ω (factor a χ) (factor b χ) (factor c χ)

def joint (W : Window h M) (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ) (K : ℝ → ℂ) :=
  ∑ χ, ∑ ψ, ∑ t ∈ W.ords χ, ∑ u ∈ W.ords ψ,
    (v χ * (G t * osc L t)) * (v ψ * (G u * osc L u)) * K (t-u)

theorem joint_osc (W : Window h M) (G : ℝ → ℂ) (L s : ℝ) (v : Char h → ℂ) :
    joint W G L v (osc s) =
      (∑ χ, v χ * packet W G L s χ) * (∑ ψ, v ψ * packet W G L (-s) ψ) := by
  rw [joint, sum_mul_sum]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
  simp only [packet, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  rw [← osc_diff]
  ring

theorem projected_packet (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    (ω : ℂ) (a b c : ZMod h) :
    (∑ χ, coeff ω a b c χ * packet W G L s χ) =
      projected ω (evenRow W G L s a) (evenRow W G L s b) (evenRow W G L s c) := by
  simp only [evenRow, projected, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun χ _ => ?_
  unfold coeff projected
  ring

theorem joint_triple (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1) (a b c : ZMod h)
    (he : ∀ t : ℝ, evenRow W G L t a + evenRow W G L t b + evenRow W G L t c = 0) :
    joint W G L (coeff ω a b c) (osc s) =
      (evenRow W G L s a * evenRow W G L (-s) a +
       conj ω * evenRow W G L s b * evenRow W G L (-s) b +
       ω * evenRow W G L s c * evenRow W G L (-s) c) / 3 := by
  rw [joint_osc, projected_packet, projected_packet, bilinear_triple hs hp (he s) (he (-s))]

theorem root_cycle {r : ZMod h} (hr : r ≠ 0) (h3 : r + r + r = 0) :
    1 + ZMod.stdAddChar r + (ZMod.stdAddChar r)^2 = 0 := by
  have hn : ZMod.stdAddChar r ≠ 1 := by
    intro he
    apply hr
    apply ZMod.injective_stdAddChar
    simpa using he
  have ht : (ZMod.stdAddChar r)^3 = 1 := by
    rw [pow_succ, sq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, h3]
    simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_zero]
  linear_combination ht

theorem gauss_cycle (a b c : (ZMod h)ˣ) {r : ZMod h}
    (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hb : (b : ZMod h) = a.val + r) (hc : (c : ZMod h) = b.val + r)
    (χ : Char h) :
    χ a * tau χ + χ b * tau χ + χ c * tau χ = 0 := by
  have hg (d : (ZMod h)ˣ) :
      χ d * tau χ = ∑ n : ZMod h, χ⁻¹ n * ZMod.stdAddChar (d.val * n) := by
    simpa [gaussSum, tau, AddChar.mulShift_apply, mul_comm] using
      (gaussSum_mulShift_eq χ⁻¹ ZMod.stdAddChar d).symm
  rw [hg, hg, hg, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun n _ => ?_
  by_cases hu : IsUnit n
  · have hn : r*n ≠ 0 := fun he => hr (hu.mul_right_cancel (by simpa using he : r*n = 0*n))
    have ht := root_cycle hn (by rw [← add_mul, ← add_mul, h3, zero_mul])
    simp only [hc, hb, add_mul, AddChar.map_add_eq_mul]
    linear_combination (χ⁻¹ n * ZMod.stdAddChar (a.val*n)) * ht
  · simp [MulChar.map_nonunit _ hu]

theorem even_cycle (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    (a b c : (ZMod h)ˣ) {r : ZMod h} (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hb : (b : ZMod h) = a.val + r) (hc : (c : ZMod h) = b.val + r) :
    evenRow W G L s a + evenRow W G L s b + evenRow W G L s c = 0 := by
  rw [evenRow, evenRow, evenRow, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun χ _ => ?_
  rw [← add_mul, ← add_mul, factor, factor, factor, ← add_div, ← add_div,
    ← mul_add, ← mul_add, gauss_cycle a b c hr h3 hb hc]
  simp

theorem exact_joint (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    {ω : ℂ} (hs : ω + conj ω = -1) (hp : ω * conj ω = 1)
    (a b c : (ZMod h)ˣ) {r : ZMod h} (hr : r ≠ 0) (h3 : r + r + r = 0)
    (hb : (b : ZMod h) = a.val + r) (hc : (c : ZMod h) = b.val + r) :
    joint W G L (coeff ω a b c) (osc s) =
      (evenRow W G L s a * evenRow W G L (-s) a +
       conj ω * evenRow W G L s b * evenRow W G L (-s) b +
       ω * evenRow W G L s c * evenRow W G L (-s) c) / 3 :=
  joint_triple W G L s hs hp a b c (fun t => even_cycle W G L t a b c hr h3 hb hc)

open MeasureTheory

/-- Integrate the relative phase with any kernel for which each frequency
is integrable. This includes the inverse transforms used for narrow bands. -/
theorem joint_integral (W : Window h M) (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ)
    (p : ℝ → ℂ) (hi : ∀ t, Integrable (fun s => p s * osc s t)) :
    joint W G L v (fun t => ∫ s, p s * osc s t) =
      ∫ s, p s * joint W G L v (osc s) := by
  simp only [joint, mul_sum, mul_left_comm (p _)]
  simp_rw [← integral_const_mul]
  symm
  rw [integral_finsetSum]
  · refine sum_congr rfl fun χ _ => ?_
    rw [integral_finsetSum]
    · refine sum_congr rfl fun ψ _ => ?_
      rw [integral_finsetSum]
      · refine sum_congr rfl fun t _ => ?_
        rw [integral_finsetSum]
        intro u _
        exact (hi _).const_mul _
      · exact fun _ _ => integrable_finsetSum _ (fun _ _ => (hi _).const_mul _)
    · exact fun _ _ => integrable_finsetSum _ (fun _ _ =>
        integrable_finsetSum _ (fun _ _ => (hi _).const_mul _))
  · exact fun _ _ => integrable_finsetSum _ (fun _ _ =>
      integrable_finsetSum _ (fun _ _ =>
        integrable_finsetSum _ (fun _ _ => (hi _).const_mul _)))

theorem gaussian_product (x s : ℝ) :
    Real.exp (-(x-s)^2/2) * Real.exp (-(x+s)^2/2) =
      Real.exp (-x^2) * Real.exp (-s^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/--
info: 'RiemannResearch.Analysis.ParetoJointPhase.weighted_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_budget

/--
info: 'RiemannResearch.Analysis.ParetoJointPhase.real_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_triple

/--
info: 'RiemannResearch.Analysis.ParetoJointPhase.joint_osc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_osc

/--
info: 'RiemannResearch.Analysis.ParetoJointPhase.exact_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_joint

/--
info: 'RiemannResearch.Analysis.ParetoJointPhase.joint_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_integral

end RiemannResearch.Analysis.ParetoJointPhase
end
