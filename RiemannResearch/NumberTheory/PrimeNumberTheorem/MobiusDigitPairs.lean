/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MobiusPowerSamples

/-!
# Bounded weights on pairs of squarefree prime products

Source for the square cutoff identity: H. A. Helfgott and L. Thompson,
*Summing μ(n): a faster elementary algorithm*, §2, (2.1).

The finite hyperbola identity retains the entire complementary square. At the
two cutoffs N² and 4 N², a common factor bound 2 N turns the difference into
a sum with coefficients in {0,1,2,3}. The linear boundary term is essential.
The inverse estimate uses only the ordinary prime number theorem to remove
the homogeneous solution of the dilation equation.
-/

noncomputable section
open Finset Filter Asymptotics
open scoped ArithmeticFunction.Moebius Topology

namespace RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- The signed floor weight for an ordered pair of prime products. -/
def mobiusFloorPair (X d e : ℕ) : ℝ :=
  (μ d : ℝ) * (μ e : ℝ) * ((X / (d * e) : ℕ) : ℝ)

private theorem pair_row (X d : ℕ) (hd : d ∈ Ioc 0 X) :
    ∑ e ∈ Ioc 0 X, mobiusFloorPair X d e = (μ d : ℝ) := by
  obtain ⟨hd0, hdX⟩ := mem_Ioc.mp hd
  have hq : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd0).2 (by simpa)
  have hm := sum_mobius_floor ((X / d : ℕ) : ℝ) (by exact_mod_cast hq)
  rw [Nat.floor_natCast] at hm
  have sub : Icc 1 (X / d) ⊆ Ioc 0 X := by
    intro e he
    exact mem_Ioc.mpr ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2.trans (Nat.div_le_self X d)⟩
  calc
    _ = ∑ e ∈ Icc 1 (X / d), mobiusFloorPair X d e := by
      symm
      apply sum_subset sub
      intro e he hn
      have hlt : X / d < e := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Ioc.mp he).1, h⟩)
      simp [mobiusFloorPair, ← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hlt]
    _ = (μ d : ℝ) * ∑ e ∈ Icc 1 (X / d), (μ e : ℝ) * (⌊((X / d : ℕ) : ℝ) / e⌋ : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro e _
      have hf : (⌊((X / d : ℕ) : ℝ) / e⌋ : ℤ) = ((X / d / e : ℕ) : ℤ) := by
        rw [← Int.natCast_floor_eq_floor (by positivity : (0 : ℝ) ≤ ((X / d : ℕ) : ℝ) / e),
          Nat.floor_div_natCast, Nat.floor_natCast]
      rw [hf, Int.cast_natCast, Nat.div_div_eq_div_mul, ← mul_assoc]
      rfl
    _ = _ := by rw [hm, mul_one]

private theorem interval_split (X U : ℕ) (h : U ≤ X) (f : ℕ → ℝ) :
    ∑ i ∈ Ioc 0 X, f i = (∑ i ∈ Ioc 0 U, f i) + ∑ i ∈ Ioc U X, f i := by
  have he : Ioc 0 X = Ioc 0 U ∪ Ioc U X := by
    ext i
    simp only [mem_Ioc, mem_union]
    omega
  rw [he, sum_union]
  exact disjoint_left.mpr fun i hi hi' => (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1

private theorem M_pos_sum (X : ℕ) :
    M (X : ℝ) = ∑ d ∈ Ioc 0 X, (μ d : ℝ) := by
  have hz : M (0 : ℝ) = 0 := by
    have hi : Iic (0:ℕ) = {0} := by ext i; simp
    simp [M, hi]
  simpa [hz] using M_nat_difference 0 X (Nat.zero_le X)

/-- Exact floor identity at every split, including the upper square. -/
theorem mobius_floor_pair_split (X U : ℕ) (h : U ≤ X) :
    M (X : ℝ) = 2 * M (U : ℝ) -
      (∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc 0 U, mobiusFloorPair X d e) +
      ∑ d ∈ Ioc U X, ∑ e ∈ Ioc U X, mobiusFloorPair X d e := by
  have ha : M (U : ℝ) =
      (∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc 0 U, mobiusFloorPair X d e) +
      ∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc U X, mobiusFloorPair X d e := by
    rw [M_pos_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [← interval_split X U h, pair_row X d (mem_Ioc.mpr
      ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans h⟩)]
  have hb : M (X : ℝ) - M (U : ℝ) =
      (∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc U X, mobiusFloorPair X d e) +
      ∑ d ∈ Ioc U X, ∑ e ∈ Ioc U X, mobiusFloorPair X d e := by
    rw [M_nat_difference U X h, sum_comm (s := Ioc 0 U), ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hc : (∑ e ∈ Ioc 0 U, mobiusFloorPair X e d) =
        ∑ e ∈ Ioc 0 U, mobiusFloorPair X d e := by
      apply sum_congr rfl
      intro e _
      simp only [mobiusFloorPair, Nat.mul_comm e d, mul_comm (μ e : ℝ) (μ d : ℝ)]
    rw [hc, ← interval_split X U h, pair_row X d (mem_Ioc.mpr
      ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩)]
  linarith

/-- No complementary contribution when two factors above the split exceed X. -/
theorem mobius_floor_pair_square (X U : ℕ) (h : U ≤ X) (hs : X ≤ U ^ 2) :
    (∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc 0 U, mobiusFloorPair X d e) =
      2 * M (U : ℝ) - M (X : ℝ) := by
  have hz : (∑ d ∈ Ioc U X, ∑ e ∈ Ioc U X, mobiusFloorPair X d e) = 0 := by
    apply sum_eq_zero
    intro d hd
    apply sum_eq_zero
    intro e he
    have hlt : X < d * e := hs.trans_lt (by
      rw [sq]
      exact Nat.mul_lt_mul_of_lt_of_lt (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1)
    simp [mobiusFloorPair, Nat.div_eq_of_lt hlt]
  linarith [mobius_floor_pair_split X U h]

/-- The weight is just the last base-four digit of a nonnegative quotient. -/
def mobiusDigitPair (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 (2*N), ∑ e ∈ Ioc 0 (2*N),
    (μ d : ℝ) * (μ e : ℝ) * ((((2*N)^2 / (d*e)) % 4 : ℕ) : ℝ)

/-- The signed dilation defect with its exact linear boundary. -/
theorem mobius_digit_pair_eq (N : ℕ) (hN : 2 ≤ N) :
    mobiusDigitPair N + 6 * M ((2*N : ℕ) : ℝ) =
      4 * M ((N^2 : ℕ) : ℝ) - M (((2*N)^2 : ℕ) : ℝ) := by
  have he : mobiusDigitPair N =
      (∑ d ∈ Ioc 0 (2*N), ∑ e ∈ Ioc 0 (2*N), mobiusFloorPair ((2*N)^2) d e) -
      4 * ∑ d ∈ Ioc 0 (2*N), ∑ e ∈ Ioc 0 (2*N), mobiusFloorPair (N^2) d e := by
    unfold mobiusDigitPair
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    have hq : (2*N)^2 / (d*e) / 4 = N^2 / (d*e) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm (d*e), ← Nat.div_div_eq_div_mul,
        mul_pow, show (2:ℕ)^2 = 4 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hu := Nat.mod_add_div ((2*N)^2 / (d*e)) 4
    rw [hq] at hu
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hu
    push_cast at hr
    unfold mobiusFloorPair
    linear_combination (μ d : ℝ) * (μ e : ℝ) * hr
  rw [he, mobius_floor_pair_square _ _ (by nlinarith) le_rfl,
    mobius_floor_pair_square _ _ (by nlinarith) (by nlinarith)]
  ring

/-- A one-sided bound along *one* doubling orbit suffices at its initial
point. The prime number theorem rules out a positive homogeneous remainder. -/
theorem mobius_digit_orbit_bound (N : ℕ) (hN : 2 ≤ N) (a : ℝ)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k)
    (h : ∀ j : ℕ, let k := 2^j * N
      a * (mobiusDigitPair k + 6 * M ((2*k : ℕ) : ℝ)) ≤ 4 * A k - A (2*k)) :
    a * M ((N^2 : ℕ) : ℝ) ≤ A N := by
  let k (j : ℕ) := 2^j * N
  have hk (j : ℕ) : 2 ≤ k j :=
    hN.trans (Nat.le_mul_of_pos_left N (by positivity))
  have hk2 (j : ℕ) : k (j+1) = 2 * k j := by
    dsimp only [k]
    ring
  let E := a * M ((N^2 : ℕ) : ℝ) - A N
  have growth (j : ℕ) :
      (4:ℝ)^j * E ≤ a * M (((k j)^2 : ℕ) : ℝ) - A (k j) := by
    induction j with
    | zero => simp [k, E]
    | succ j ih =>
      have hj : a * (mobiusDigitPair (k j) + 6 * M ((2*k j : ℕ) : ℝ)) ≤
          4 * A (k j) - A (2*k j) := h j
      rw [mobius_digit_pair_eq (k j) (hk j)] at hj
      rw [pow_succ, hk2]
      linarith
  have ht : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (2:ℕ)^j)
    · intro j
      exact Nat.le_mul_of_pos_right _ (by omega)
    · exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hx : Tendsto (fun j => (((k j)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht)
  have hl : Tendsto (fun j => a * (M (((k j)^2 : ℕ) : ℝ) / (((k j)^2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (M_isLittleO.tendsto_div_nhds_zero.comp hx).const_mul a
  have hn : 0 < N := by omega
  have hnp : (0 : ℝ) < ((N^2 : ℕ) : ℝ) := by positivity
  have he : E / ((N^2 : ℕ) : ℝ) ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards with j
    have hp : 0 < k j := lt_of_lt_of_le (by decide) (hk j)
    have heq : (((k j)^2 : ℕ) : ℝ) = (4:ℝ)^j * ((N^2 : ℕ) : ℝ) := by
      dsimp only [k]
      rw [mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul]
      norm_num
    rw [← mul_div_assoc, div_le_div_iff₀ hnp (by positivity)]
    conv_lhs => rw [heq, ← mul_assoc E, mul_comm E]
    exact mul_le_mul_of_nonneg_right ((growth j).trans (sub_le_self _ (hA _))) hnp.le
  exact sub_nonpos.mp ((div_le_iff₀ hnp).mp he |>.trans_eq (zero_mul _))

private theorem M_le_nat (n : ℕ) : |M (n : ℝ)| ≤ (n : ℝ) := by
  rw [M_pos_sum]
  calc
    _ ≤ ∑ d ∈ Ioc 0 n, |(μ d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Ioc 0 n, (1 : ℝ) := sum_le_sum fun d _ => by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = _ := by simp [Nat.card_Ioc]

private theorem scale_two (k : ℕ) (s : ℝ) :
    (((2*k)^2 : ℕ) : ℝ)^s = (4:ℝ)^s * ((k^2 : ℕ) : ℝ)^s := by
  rw [mul_pow, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  norm_num

private theorem boundary_estimate (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs : 1 / 2 ≤ s) :
    |6 * M ((2*k : ℕ) : ℝ)| ≤ 12 * ((k^2 : ℕ) : ℝ)^s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hb : (k : ℝ) ≤ ((k^2 : ℕ) : ℝ)^s := by
    calc
      _ = ((k^2 : ℕ) : ℝ)^((1:ℝ)/2) := by
        rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by push_cast; nlinarith) hs
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have ht := M_le_nat (2*k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at ht ⊢
  linarith

/-- Explicit one-sided conversion, with no bound required away from
the indices N, 2N, 4N, ... . Either sign may be used independently. -/
theorem mobius_digit_signed_power (N : ℕ) (hN : 2 ≤ N)
    (a s C : ℝ) (ha : |a| ≤ 1) (hs : 1 / 2 ≤ s) (ht : s < 1) (hC : 0 ≤ C)
    (h : ∀ j : ℕ, let k := 2^j * N
      a * mobiusDigitPair k ≤ C * ((k^2 : ℕ) : ℝ)^s) :
    a * M ((N^2 : ℕ) : ℝ) ≤ (C + 12) / (4 - (4:ℝ)^s) * ((N^2 : ℕ) : ℝ)^s := by
  have hp : 0 < 4 - (4:ℝ)^s := sub_pos.mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) ht)
  let D := (C + 12) / (4 - (4:ℝ)^s)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  refine mobius_digit_orbit_bound N hN a (fun k => D * ((k^2 : ℕ) : ℝ)^s)
    (fun k => by positivity) ?_
  intro j
  let k := 2^j * N
  have hk : 2 ≤ k := hN.trans (Nat.le_mul_of_pos_left _ (by positivity))
  let b := 6 * M ((2*k : ℕ) : ℝ)
  have hb : a * b ≤ 12 * ((k^2 : ℕ) : ℝ)^s := by
    calc
      _ ≤ |a * b| := le_abs_self _
      _ ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg b) ha
      _ ≤ _ := boundary_estimate k hk s hs
  change a * (mobiusDigitPair k + b) ≤
    4 * (D * ((k^2 : ℕ) : ℝ)^s) - D * (((2*k)^2 : ℕ) : ℝ)^s
  rw [mul_add, scale_two]
  refine (add_le_add (h j) hb).trans_eq ?_
  change C * ((k^2 : ℕ) : ℝ)^s + _ = _
  have hD : D * (4 - (4:ℝ)^s) = C + 12 := div_mul_cancel₀ _ hp.ne'
  linear_combination - ((k^2 : ℕ) : ℝ)^s * hD

/-- A bounded-weight cancellation estimate implies a Mertens estimate at
all integer cutoffs, with the exponent unchanged. -/
theorem mertens_power_of_digit_pairs (s C : ℝ) (hs : 1 / 2 ≤ s) (ht : s < 1) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, 2 ≤ k → |mobiusDigitPair k| ≤ C * ((k^2 : ℕ) : ℝ)^s)
    (n : ℕ) (hn : 0 < n) :
    |M (n : ℝ)| ≤ ((C + 12) / (4 - (4:ℝ)^s) + 3) * (n : ℝ)^s := by
  let D := (C + 12) / (4 - (4:ℝ)^s)
  have hp : 0 < 4 - (4:ℝ)^s := sub_pos.mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) ht)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hm (k : ℕ) (hk : 0 < k) : |M ((k^2 : ℕ) : ℝ)| ≤
      (D + 1) * ((k^2 : ℕ) : ℝ)^s := by
    by_cases hk2 : 2 ≤ k
    · have ha (j : ℕ) := abs_le.mp
        (h (2^j*k) (hk2.trans (Nat.le_mul_of_pos_left _ (by positivity))))
      have hi := mobius_digit_signed_power k hk2 1 s C (by norm_num) hs ht hC
        (fun j => by simpa using (ha j).2)
      have lo := mobius_digit_signed_power k hk2 (-1) s C (by norm_num) hs ht hC
        (fun j => by simp only [neg_one_mul]; linarith [(ha j).1])
      have hh : |M ((k^2 : ℕ) : ℝ)| ≤ D * ((k^2 : ℕ) : ℝ)^s := by
        dsimp only [D]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have h1 : k = 1 := by omega
      subst k
      simpa using (M_le_nat 1).trans (show ((1:ℕ):ℝ) ≤ D + 1 by norm_num; linarith)
  have hr := mertens_power_of_perfect_power_samples 2 (by decide) s (D+1)
    (by linarith) (by norm_num; linarith) (by positivity) hm n hn
  rw [show D + 1 + ((2:ℕ):ℝ) = D + 3 by push_cast; ring] at hr
  exact hr

/-- Equality of the two power tests. No power saving is assumed in the
proof of this equivalence. -/
theorem mobius_digit_power_iff (s : ℝ) (hs : 1 / 2 ≤ s) (ht : s < 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      |mobiusDigitPair k| ≤ C * ((k^2 : ℕ) : ℝ)^s) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → |M (n : ℝ)| ≤ C * (n : ℝ)^s) := by
  constructor
  · rintro ⟨C, hC, h⟩
    have hp : 0 < 4 - (4:ℝ)^s := sub_pos.mpr (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) ht)
    exact ⟨(C+12)/(4-(4:ℝ)^s)+3, by positivity, mertens_power_of_digit_pairs s C hs ht hC h⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨4*C + C * (4:ℝ)^s + 12, by positivity, ?_⟩
    intro k hk
    have hk0 : 0 < k := by omega
    have h1 := abs_le.mp (h (k^2) (by positivity))
    have h2 := h ((2*k)^2) (by positivity)
    rw [scale_two] at h2
    have h3 := abs_le.mp (boundary_estimate k hk s hs)
    have h4 := abs_le.mp h2
    have he := mobius_digit_pair_eq k hk
    apply abs_le.mpr
    constructor <;> linarith

/-- Unconditional cancellation for the bounded weights from the ordinary
prime number theorem. This has no fixed power saving. -/
theorem mobius_digit_pair_subquadratic :
    (fun k : ℕ => mobiusDigitPair k) =o[atTop] (fun k => ((k^2 : ℕ) : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound ?_
  intro ε hε
  have hz := M_isLittleO.bound (show 0 < ε/20 by positivity)
  obtain ⟨x, hx⟩ := eventually_atTop.1 hz
  obtain ⟨m, hm⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m] with k hk hkm
  have hn : k ≤ k^2 := by nlinarith
  have h (t : ℕ) (ht : k ≤ t) : |M (t : ℝ)| ≤ ε/20 * (t : ℝ) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)] using
      hx (t : ℝ) (hm.le.trans (Nat.cast_le.mpr (hkm.trans ht)))
  have h1 := abs_le.mp (h (k^2) hn)
  have h2 := abs_le.mp (h ((2*k)^2) (by nlinarith))
  have h3 := abs_le.mp (h (2*k) (by omega))
  have he := mobius_digit_pair_eq k hk
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (k^2) : (0:ℝ) ≤ ((k^2:ℕ):ℝ))]
  have he' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) hε.le
  push_cast at h1 h2 h3 he he' ⊢
  apply abs_le.mpr
  constructor <;> linarith

end RiemannResearch.NumberTheory.PrimeNumberTheorem
