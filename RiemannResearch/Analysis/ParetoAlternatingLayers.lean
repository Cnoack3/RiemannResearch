/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoWheelCovariance
import RiemannResearch.RH.ParetoPrimePackets
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Alternating residue sums and the common bias of their divisor layers

The physical signed row is the one in Mixed Research paper 2287.
The finite transform below acts on cumulative contributions at multiples
of each index s. Only odd s are used in the application, by zero extension.
No analytic cancellation or prime-distribution assumption is built in.
-/

noncomputable section
open Finset Filter Topology

namespace RiemannResearch.Analysis.ParetoAlternatingLayers
open PrimeWordSampling ParetoWheelCovariance

def row (Q : ℕ) (J : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ n ∈ J, (-1 : ℝ) ^ (n / Q) * u n

def alternating (Q : ℕ) (I : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range Q, row Q (cell I Q a) u * row Q (cell I Q a) v

def off (Q : ℕ) (J : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ J, ∑ m ∈ J.erase n,
    ((-1 : ℝ) ^ (n/Q) * u n) * ((-1 : ℝ) ^ (m/Q) * v m)

theorem row_split (Q : ℕ) (J : Finset ℕ) (u v : ℕ → ℝ) :
    row Q J u * row Q J v = (∑ n ∈ J, u n * v n) + off Q J u v := by
  rw [row, row, sum_mul, off, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum, ← add_sum_erase _ _ hn]
  have hs : ((-1 : ℝ) ^ (n/Q)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (n/Q), pow_mul]
    norm_num
  congr 1
  linear_combination (u n * v n) * hs

theorem alternating_split {Q : ℕ} (hq : 0 < Q) (I : Finset ℕ) (u v : ℕ → ℝ) :
    alternating Q I u v = (∑ n ∈ I, u n * v n) +
      ∑ a ∈ range Q, off Q (cell I Q a) u v := by
  unfold alternating
  simp_rw [row_split]
  rw [sum_add_distrib]
  congr 1
  simp_rw [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp [Nat.mod_lt n hq]

theorem alternating_twins {Q : ℕ} (hq : 0 < Q) (I : Finset ℕ) :
    alternating Q I primeBit (fun n => primeBit (n+2)) = (twinCount I : ℝ) +
      ∑ a ∈ range Q, off Q (cell I Q a) primeBit (fun n => primeBit (n+2)) := by
  rw [alternating_split hq, count_bits]

/-- Each positive s contributes μ(s/d) F(s) at each divisor d. -/
def layers (N : ℕ) (F : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 N, ∑ k ∈ s.divisors,
    if k = d then (ArithmeticFunction.moebius (s/k) : ℝ) * F s else 0

theorem layers_total {N : ℕ} (hn : 1 ≤ N) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 N, layers N F d = F 1 := by
  unfold layers
  rw [sum_comm]
  have h (s : ℕ) (hs : s ∈ Icc 1 N) :
      ∑ d ∈ Icc 1 N, ∑ k ∈ s.divisors,
        (if k = d then (ArithmeticFunction.moebius (s/k) : ℝ) * F s else 0) =
      if s = 1 then F 1 else 0 := by
    rw [sum_comm]
    have hk (k : ℕ) (hks : k ∈ s.divisors) : k ∈ Icc 1 N :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hks,
        (Nat.divisor_le hks).trans (mem_Icc.mp hs).2⟩
    calc
      _ = ∑ k ∈ s.divisors, (ArithmeticFunction.moebius (s/k) : ℝ) * F s := by
        refine sum_congr rfl fun k hks => ?_
        simp [hk k hks]
      _ = _ := by
        rw [← sum_mul]
        by_cases he : s = 1
        · simp [he]
        · have hp := (mem_Icc.mp hs).1
          rw [RiemannResearch.RH.Pareto.sum_moebius_div s (by omega), zero_mul, if_neg he]
  rw [sum_congr rfl h]
  simp [hn]

theorem layers_linear (N : ℕ) (F G : ℕ → ℝ) (x : ℝ) (d : ℕ) :
    layers N (fun s => F s - x * G s) d = layers N F d - x * layers N G d := by
  simp only [layers, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun k _ => ?_
  split <;> ring

/-- Total variation cost of passing from cumulative sums to exact layers. -/
theorem layers_l1 (N : ℕ) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 N, |layers N F d| ≤
      ∑ s ∈ Icc 1 N, (s.divisors.card : ℝ) * |F s| := by
  unfold layers
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ∑ s ∈ Icc 1 N, ∑ k ∈ s.divisors,
        |if k = d then (ArithmeticFunction.moebius (s/k) : ℝ) * F s else 0| := by
      apply sum_le_sum
      intro d _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      have hh : (s.divisors.card : ℝ) * |F s| = ∑ _k ∈ s.divisors, |F s| := by simp
      rw [hh]
      refine sum_le_sum fun k hk => ?_
      have hkn : k ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
        (Nat.divisor_le hk).trans (mem_Icc.mp hs).2⟩
      rcases ArithmeticFunction.moebius_eq_or (s/k) with h|h|h <;>
        simp [h, apply_ite abs, hkn]

theorem profile (N : ℕ) (F G : ℕ → ℝ) (x : ℝ) :
    ∑ d ∈ Icc 1 N, |layers N F d - x * layers N G d| ≤
      ∑ s ∈ Icc 1 N, (s.divisors.card : ℝ) * |F s - x * G s| := by
  simpa only [layers_linear] using layers_l1 N (fun s => F s - x * G s)

/-- Contrasts orthogonal to the model profile remove the bias exactly. -/
theorem contrast (N : ℕ) (F G c : ℕ → ℝ) (x : ℝ)
    (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1)
    (hz : ∑ d ∈ Icc 1 N, c d * layers N G d = 0) :
    |∑ d ∈ Icc 1 N, c d * layers N F d| ≤
      ∑ s ∈ Icc 1 N, (s.divisors.card : ℝ) * |F s - x * G s| := by
  have h : ∑ d ∈ Icc 1 N, c d * layers N F d =
      ∑ d ∈ Icc 1 N, c d * (layers N F d - x * layers N G d) := by
    simp only [mul_sub, sum_sub_distrib]
    simp_rw [mul_left_comm (c _) x, ← mul_sum, hz, mul_zero, sub_zero]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (profile N F G x))
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc d hd)

/-- If residual errors are small relative to the weight of a single layer,
that layer estimates the common scalar. This uses the whole error budget. -/
theorem one_layer (N d : ℕ) (hd : d ∈ Icc 1 N) (F G : ℕ → ℝ) (x : ℝ)
    (hp : 0 < layers N G d) :
    |layers N F d / layers N G d - x| ≤
      (∑ s ∈ Icc 1 N, (s.divisors.card : ℝ) * |F s - x * G s|) / layers N G d := by
  have hid : layers N F d / layers N G d - x =
      (layers N F d - x * layers N G d) / layers N G d := by field_simp
  rw [hid, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (single_le_sum (f := fun j => |layers N F j - x * layers N G j|)
    (fun j _ => abs_nonneg _) hd).trans (profile N F G x)

/-- With an all-layer error small *at the relative scale*, cancellation
of the rescaled selected layer is equivalent to cancellation of the bias. -/
theorem single_layer_iff (N d : ℕ → ℕ) (F G : ℕ → ℕ → ℝ) (x w : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Icc 1 (N i))
    (hp : ∀ i, 0 < layers (N i) (G i) (d i))
    (hw : ∀ i, 0 ≤ w i)
    (he : Tendsto (fun i => w i *
      ((∑ s ∈ Icc 1 (N i), (s.divisors.card : ℝ) * |F i s - x i * G i s|) /
        layers (N i) (G i) (d i))) atTop (𝓝 0)) :
    Tendsto (fun i => w i * (layers (N i) (F i) (d i) / layers (N i) (G i) (d i)))
      atTop (𝓝 0) ↔ Tendsto (fun i => w i * x i) atTop (𝓝 0) := by
  let y := fun i => layers (N i) (F i) (d i) / layers (N i) (G i) (d i)
  have hz : Tendsto (fun i => w i * (y i - x i)) atTop (𝓝 0) := by
    have hl := he.neg
    rw [neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl he ?_ ?_
    · intro i
      change -(w i * _) ≤ w i * _
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mp (one_layer _ _ (hd i) (F i) (G i) (x i) (hp i))).1 (hw i)
    · intro i
      exact mul_le_mul_of_nonneg_left
        (abs_le.mp (one_layer _ _ (hd i) (F i) (G i) (x i) (hp i))).2 (hw i)
  constructor
  · intro h
    have hh := h.sub hz
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards with i
    dsimp [y]
    ring
  · intro h
    have hh := hz.add h
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards with i
    dsimp [y]
    ring

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.alternating_twins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_twins

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.layers_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layers_total

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms profile

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contrast

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.one_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_layer

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.single_layer_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms single_layer_iff

end RiemannResearch.Analysis.ParetoAlternatingLayers
