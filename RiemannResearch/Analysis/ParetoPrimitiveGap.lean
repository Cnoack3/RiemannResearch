/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoOddHarmonics
import Mathlib.Tactic.Linarith

/-!
# Primitive additive harmonics at gap two

Regroup the Pareto inverse on unit residues, discard the principal
component, and evaluate the signed energy with phase two. No arithmetic
limit or zero estimate is assumed in the finite identities.
-/

noncomputable section
open Finset Filter Topology
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.ParetoPrimitiveGap
open ParetoFourierTwins ParetoAlternatingLayers

def units (q : ℕ) := (range (2 * q)).filter (fun a => a.Coprime (2 * q))

def wave (z : ℂ) (J : Finset ℕ) (u : ℕ → ℂ) :=
  ∑ n ∈ J, u n * z^n

def mass (q : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ n ∈ I, if n % (2 * q) = r then
    ((w n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0

def paretoWave (N : ℕ) (z : ℂ) (I : Finset ℕ) (w : ℕ → ℝ) :=
  wave z I (fun n => ((w n * mangoldt N n : ℝ) : ℂ))

def energy (J : Finset ℕ) (z : ℂ) (v : ℕ → ℂ) :=
  ∑ a ∈ J, (z^a)^2 * v a * conj (v a)

def response (q : ℕ) (z : ℂ) (v : ℕ → ℂ) (a : ℕ) :=
  wave (z^a) (units q) v

theorem principal_zero {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    {z : ℂ} (hz : IsPrimitiveRoot z (2 * q)) :
    ∑ r ∈ units q, z^r = 0 := by
  have aux (r : ℕ) : r.Coprime (2 * q) ↔ r.Coprime q := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun h => ⟨h.of_dvd_right he,h⟩⟩
  rw [units, sum_filter, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_eq_zero fun r _ => ?_
  rw [← two_mul]
  simp only [aux, Nat.add_comm q r, Nat.coprime_add_self_left, pow_add, half_root hq hz]
  split <;> ring

theorem regroup {I : Finset ℕ} {N q : ℕ} {z : ℂ} (hq : 0 < q)
    (hz : IsPrimitiveRoot z (2 * q)) (w : ℕ → ℝ)
    (hi : ∀ n ∈ I, 0 < n ∧ n ≤ N ∧ n.Coprime (2 * q)) :
    paretoWave N z I w = wave z (units q) (mass q I w) := by
  unfold paretoWave wave mass
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu,hc⟩ := hi n hn
  have hm : n % (2 * q) ∈ units q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)),?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  have hp : z^n = z^(n % (2 * q)) := by
    calc
      z^n = z^(n%(2 * q) + (2 * q) * (n/(2 * q))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  simp [ite_mul, hm, mangoldt_exact hl hu, hp]

/-- Centering on the units does not change any primitive coefficient. -/
theorem remove_mean {q : ℕ} (hq : 0 < q) (he : 2 ∣ q) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 * q)) (v : ℕ → ℂ) (c : ℂ) :
    wave z (units q) (fun r => v r - c) = wave z (units q) v := by
  simp only [wave, sub_mul, sum_sub_distrib, ← mul_sum, principal_zero hq he hz,
    mul_zero, sub_zero]

/-- A finite character expansion need only hold on the units. -/
theorem synthesize {ι : Type*} (D : Finset ι) (u : ι → ℕ → ℂ) (c : ι → ℂ)
    {q : ℕ} {v : ℕ → ℂ} (h : ∀ r ∈ units q, v r = ∑ i ∈ D, c i * u i r)
    (z : ℂ) (a : ℕ) :
    response q z v a = ∑ i ∈ D, c i * response q z (u i) a := by
  unfold response wave
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [h r hr, sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem split_matrix {ι : Type*} (D : Finset ι) (c : ι → ℂ)
    (v : ι → ℕ → ℂ) (J : Finset ℕ) (z : ℂ) :
    energy J z (fun a => ∑ i ∈ D, c i * v i a) =
      ∑ i ∈ D, ∑ j ∈ D, c i * conj (c j) *
        (∑ a ∈ J, (z^a)^2 * v i a * conj (v j a)) := by
  simp only [energy, map_sum, map_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [mul_assoc, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

/-- The two independent indices are preserved, even if their frequencies coincide. -/
theorem pareto_matrix {ι : Type*} (D : Finset ι) (u : ι → ℕ → ℂ) (c : ι → ℂ)
    {q N : ℕ} (hq : 0 < q) (he : 2 ∣ q) {z : ℂ} (hz : IsPrimitiveRoot z (2 * q))
    (I : Finset ℕ) (w : ℕ → ℝ) (b : ℂ)
    (hi : ∀ n ∈ I, 0 < n ∧ n ≤ N ∧ n.Coprime (2 * q))
    (hs : ∀ r ∈ units q, mass q I w r - b = ∑ i ∈ D, c i * u i r) :
    energy (units q) z (fun a => paretoWave N (z^a) I w) =
      ∑ i ∈ D, ∑ j ∈ D, c i * conj (c j) *
        ∑ a ∈ units q, (z^a)^2 * response q z (u i) a * conj (response q z (u j) a) := by
  rw [← split_matrix D c (fun i => response q z (u i)) (units q) z]
  have h (a : ℕ) (ha : a ∈ units q) : paretoWave N (z^a) I w =
      ∑ i ∈ D, c i * response q z (u i) a := by
    have hz' := hz.pow_of_coprime a (mem_filter.mp ha).2
    rw [regroup hq hz' w hi, ← remove_mean hq he hz' (mass q I w) b]
    exact synthesize D u c (v := fun r => mass q I w r - b) hs z a
  refine sum_congr rfl fun a ha => ?_
  dsimp only
  rw [h a ha]

theorem energy_difference (J : Finset ℕ) (z : ℂ) (v u : ℕ → ℂ) :
    energy J z v - energy J z u =
      ∑ a ∈ J, (z^a)^2 * ((v a - u a) * conj (v a) + u a * conj (v a - u a)) := by
  rw [energy, energy, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sub]
  ring

theorem energy_budget (J : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1) (v u : ℕ → ℂ) :
    ‖energy J z v - energy J z u‖^2 ≤
      (∑ a ∈ J, ‖v a - u a‖^2) * ∑ a ∈ J, (‖v a‖ + ‖u a‖)^2 := by
  rw [energy_difference]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq J (fun a => ‖v a - u a‖)
    (fun a => ‖v a‖ + ‖u a‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_pow, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact le_of_eq (by ring)

/-- First fix the height index, then go far enough in X. The X cutoff
may depend on both accuracy and the chosen height. -/
def smallWindows (F : ℕ → ℕ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ x in atTop, ‖F m x‖ < ε

theorem windows_iff (B : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, ∀ᶠ x in atTop, ‖F m x - B x‖ ≤ err m) :
    Tendsto B atTop (𝓝 0) ↔ smallWindows F := by
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right]
  constructor
  · intro hb ε hp
    have he' := he.eventually (gt_mem_nhds (half_pos hp))
    filter_upwards [h, he'] with m hm hme
    filter_upwards [hm, hb (ε/2) (half_pos hp)] with x hx hxb
    have ht := norm_add_le (F m x - B x) (B x)
    rw [sub_add_cancel] at ht
    change err m < ε / 2 at hme
    linarith
  · intro hf ε hp
    have he' := he.eventually (gt_mem_nhds (half_pos hp))
    obtain ⟨m,hm,hme,hmf⟩ := (h.and (he'.and (hf (ε/2) (half_pos hp)))).exists
    filter_upwards [hm, hmf] with x hx hxf
    have ht := norm_sub_le (F m x) (F m x - B x)
    rw [sub_sub_cancel] at ht
    change err m < ε / 2 at hme
    linarith

/-- Exact diagonal and inter-label terms of the signed quadratic form. -/
theorem energy_split {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (c : ι → ℂ) (v : ι → ℕ → ℂ) (J : Finset ℕ) (z : ℂ) :
    energy J z (fun a => ∑ i ∈ D, c i * v i a) =
      (∑ i ∈ D, c i * conj (c i) * energy J z (v i)) +
      ∑ i ∈ D, ∑ j ∈ D.erase i, c i * conj (c j) *
        ∑ a ∈ J, (z^a)^2 * v i a * conj (v j a) := by
  rw [split_matrix, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  exact (add_sum_erase _ _ hi).symm

theorem units_sum {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q) :
    (∑ r ∈ (range q).filter (fun r => r.Coprime q), z^r) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have ind (r : ℕ) :
      (if r.Coprime q then z^r else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if d ∣ r then z^r else 0) := by
    have hg := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right r q) hq
    have hh : (q.divisors.filter (fun d => d ∣ r)) = (r.gcd q).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,hg.ne'⟩, fun h => ⟨⟨h.1.2,hq.ne'⟩,h.1.1⟩⟩
    simp only [mul_ite, mul_zero, ← sum_filter, hh, ← sum_mul]
    simp only [Nat.coprime_iff_gcd_eq_one]
    by_cases e : r.gcd q = 1
    · simp [e]
    · have hs : (∑ d ∈ (r.gcd q).divisors, (ArithmeticFunction.moebius d : ℂ)) = 0 := by
        rw [← Nat.sum_div_divisors (r.gcd q) (fun d => (ArithmeticFunction.moebius d : ℂ))]
        have hj := RiemannResearch.RH.Pareto.sum_moebius_div (r.gcd q) (by omega)
        simpa using congrArg Complex.ofReal hj
      rw [if_neg e, hs, zero_mul]
  have inner (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ r ∈ range q, if d ∣ r then z^r else 0) = if d = q then 1 else 0 := by
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdq := (Nat.mem_divisors.mp hd).1
    have hm := Nat.mul_div_cancel' hdq
    have he : (∑ k ∈ range (q/d), (z^d)^k) =
        ∑ r ∈ range q, if d ∣ r then z^r else 0 := by
      rw [← sum_filter]
      refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ ?_
      · intro k hk
        refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d k⟩
        exact (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hd0).trans_eq hm
      · intro i _ j _ heq
        exact Nat.eq_of_mul_eq_mul_left hd0 heq
      · intro r hr
        obtain ⟨hrq,k,rfl⟩ := mem_filter.mp hr
        refine ⟨k, mem_range.mpr ?_, rfl⟩
        apply Nat.lt_of_mul_lt_mul_left (a := d)
        rw [hm]
        exact mem_range.mp hrq
      · intro i _
        exact (pow_mul _ _ _).symm
    rw [← he]
    split
    next h => subst d; simp [Nat.div_self hq]
    next h =>
      have hne : z^d ≠ 1 := by
        intro hv
        exact h (le_antisymm (Nat.divisor_le hd) (Nat.le_of_dvd hd0 (hz.dvd_of_pow_eq_one d hv)))
      have ht := geom_sum_mul (z^d) (q/d)
      rw [← pow_mul, hm, hz.pow_eq_one, sub_self] at ht
      exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne)
  rw [sum_filter]
  simp_rw [ind]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d = q then 1 else 0) := by
      exact sum_congr rfl fun d hd => by rw [← mul_sum, inner d hd]
    _ = _ := by simp [mul_ite, Nat.mem_divisors, hq.ne']

theorem phase_two {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    {z : ℂ} (hz : IsPrimitiveRoot z (2 * q)) :
    (∑ a ∈ units q, (z^a)^2) = 2 * (ArithmeticFunction.moebius q : ℂ) := by
  have aux (r : ℕ) : r.Coprime (2 * q) ↔ r.Coprime q := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun h => ⟨h.of_dvd_right he,h⟩⟩
  have hs : IsPrimitiveRoot (z^2) q := hz.pow (by omega) rfl
  rw [← units_sum hq hs, units, sum_filter, sum_filter]
  simp only [aux]
  rw [two_mul q, sum_range_add, two_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.add_comm q r, Nat.coprime_add_self_left, pow_add, half_root hq hz]
  split <;> simp [pow_right_comm z r 2]

theorem flat_self {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    {z : ℂ} (hz : IsPrimitiveRoot z (2 * q)) (v : ℕ → ℂ) (C : ℝ)
    (hv : ∀ a ∈ units q, ‖v a‖ = C) :
    energy (units q) z v = 2 * (ArithmeticFunction.moebius q : ℂ) * (C:ℂ)^2 := by
  rw [energy, ← phase_two hq he hz, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv a ha]
  norm_cast

/-- A bound for any deleted set of pairs. The row and column hypotheses
apply to the absolute kernel restricted to that set. -/
theorem discard_pairs {ι : Type*} (D : Finset ι) (v : ι → ℂ)
    (K : ι → ι → ℂ) (r : ℝ)
    (hr : ∀ i ∈ D, ∑ j ∈ D, ‖K i j‖ ≤ r)
    (hc : ∀ j ∈ D, ∑ i ∈ D, ‖K i j‖ ≤ r) :
    ‖∑ i ∈ D, ∑ j ∈ D, K i j * v i * conj (v j)‖ ≤ r * ∑ i ∈ D, ‖v i‖^2 := by
  have h1 : (∑ i ∈ D, ∑ j ∈ D, ‖K i j‖ * ‖v i‖^2) ≤ r * ∑ i ∈ D, ‖v i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have h2 : (∑ i ∈ D, ∑ j ∈ D, ‖K i j‖ * ‖v j‖^2) ≤ r * ∑ j ∈ D, ‖v j‖^2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  have h3 : (∑ i ∈ D, ∑ j ∈ D, ‖K i j * v i * conj (v j)‖) ≤
      ((∑ i ∈ D, ∑ j ∈ D, ‖K i j‖ * ‖v i‖^2) +
        (∑ i ∈ D, ∑ j ∈ D, ‖K i j‖ * ‖v j‖^2)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    linarith only [mul_nonneg (norm_nonneg (K i j)) (sq_nonneg (‖v i‖ - ‖v j‖))]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  linarith only [h1,h2,h3]

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.principal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms principal_zero

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.pareto_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_matrix

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.energy_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_budget

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.windows_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms windows_iff

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.energy_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_split

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.phase_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phase_two

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.flat_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_self

/--
info: 'RiemannResearch.Analysis.ParetoPrimitiveGap.discard_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discard_pairs

end RiemannResearch.Analysis.ParetoPrimitiveGap
