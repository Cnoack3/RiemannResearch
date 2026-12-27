/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import RiemannResearch.RH.MertensEnergyRH
import RiemannResearch.RH.MertensEnergyEndpoint
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.MertensWeightedEnergy
open RiemannResearch.Analysis.Cesaro RiemannResearch.NumberTheory.PrimeNumberTheorem

/-!
# The cubic threshold for Pareto Mertens energy

Source: the user's Pareto Fourier question. Compare the stronger weak Mertens
conjecture in Goldston and Suriajaya, https://arxiv.org/abs/2007.16099, (1.14).
We keep every prefix, including its inherited value. The first - difference
Mellin series evaluates the Fourier transform in logarithmic coordinates
multiplied by s. The subcubic input remains open.
-/

/-- The uniform condition involves actual finite sums, so no divergent
series can satisfy it through totalization. -/
def AbelCubic : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ N : ℕ, h ^ 3 * finiteEnergy h N ≤ δ

private theorem abel_bound (P w : ℕ → ℝ) (A : ℝ)
    (hP : P 0 = 0) (hw : w 0 = 1) (hm : Antitone w) (hp : ∀ n, 0 ≤ w n)
    (hb : ∀ n, P (n + 1) * w n ≤ A) (hA : 0 ≤ A) (N : ℕ) :
    ∑ n ∈ Finset.range N, (P (n + 1) - P n) * w n ^ 2 ≤ 2 * A := by
  suffices h : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, (P (n + 1) - P n) * w n ^ 2) ≤
        P m * w m ^ 2 + 2 * A * (1 - w m) by
    have hN : P N * w N ≤ A := by
      cases N with
      | zero => simpa [hP] using hA
      | succ n =>
        by_cases hn : 0 ≤ P (n + 1)
        · exact (mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) hn).trans (hb n)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (hp _)).trans hA
    nlinarith only [h N, mul_le_mul_of_nonneg_right hN (hp N), mul_nonneg hA (hp N)]
  intro m
  induction m with
  | zero => simp [hP, hw]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : P (n + 1) * (w n + w (n + 1)) ≤ 2 * A := by
      by_cases hn : 0 ≤ P (n + 1)
      · nlinarith only [hb n, mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) hn]
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
          (add_nonneg (hp n) (hp (n + 1)))).trans (by positivity)
    nlinarith only [ih, mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hm (Nat.le_succ n)))]

private theorem cubic_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 * Real.exp (-u) ≤ 27 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h : u ≤ 3 * Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have he : Real.exp (u / 3) ^ 3 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  simpa only [mul_pow, he, show (3 : ℝ) ^ 3 = 27 by norm_num] using
    pow_le_pow_left₀ hu h 3

/-- An additive constant absorbs the short initial segment. -/
def PrefixCubic : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, finiteEnergy 0 (N + 1) ≤ C + δ * Real.log ((N : ℝ) + 1) ^ 3

private theorem damped_bound {δ C h : ℝ} (hd : 0 < δ) (hc : 0 ≤ C) (hh : 0 < h)
    (H : ∀ N : ℕ, finiteEnergy 0 (N + 1) ≤ C + δ * Real.log ((N : ℝ) + 1) ^ 3)
    (N : ℕ) : h ^ 3 * finiteEnergy h N ≤ 2 * (h ^ 3 * C + 27 * δ) := by
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (-h)
  let P (n : ℕ) := h ^ 3 * finiteEnergy 0 n
  have hp (n : ℕ) : 0 < w n := Real.rpow_pos_of_pos (by positivity) _
  have hm : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i : ℝ) + 1)
      (by gcongr) (by linarith : -h ≤ 0)
  have hw : w 0 = 1 := by simp [w]
  have hb (n : ℕ) : P (n + 1) * w n ≤ h ^ 3 * C + 27 * δ := by
    have hw1 := (hm (Nat.zero_le n)).trans_eq hw
    have hL : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
    have he : w n = Real.exp (-(h * Real.log ((n : ℝ) + 1))) := by
      unfold w
      rw [Real.rpow_def_of_pos (by positivity)]
      ring_nf
    have ht := cubic_exp (mul_nonneg hh.le hL)
    rw [← he] at ht
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_left (H n)
      (mul_nonneg (pow_nonneg hh.le 3) (hp n).le),
      mul_le_mul_of_nonneg_left hw1 (mul_nonneg (pow_nonneg hh.le 3) hc),
      mul_le_mul_of_nonneg_right ht hd.le]
  have h0 : P 0 = 0 := by
    simp [P, finiteEnergy, RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy]
  refine le_trans (le_of_eq ?_) (abel_bound P w _ h0 hw hm (fun n => (hp n).le) hb
    (by positivity) N)
  unfold P finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_range_succ]
  have he : weight h n = weight 0 n * w n ^ 2 := by
    unfold weight w
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [pow_two, ← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    ring
  rw [he]
  ring

theorem PrefixCubic.abel (H : PrefixCubic) : AbelCubic := by
  intro δ hd
  obtain ⟨C, hc, hb⟩ := H (δ / 108) (by positivity)
  have ht : Tendsto (fun h : ℝ => h ^ 3 * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 3).mul_const C
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))]
    with h hh hC
  intro N
  exact (damped_bound (δ := δ / 108) (by positivity) hc hh hb N).trans (by linarith)

/-- Sharp cutoff in the original x variable. -/
def paretoEnergy (X : ℝ) : ℝ := ∫ x in (1 : ℝ)..X, |M x|^2 / x ^ 2

private theorem cell (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => |M x|^2 / x ^ 2) volume
        ((n : ℝ) + 1) (n + 1 + 1) ∧
    (∫ x in ((n : ℝ) + 1)..(n + 1 + 1), |M x|^2 / x ^ 2) =
      mertensPrefix (n + 1) ^ 2 / (((n : ℝ) + 1) * (n + 1 + 1)) := by
  let a := (n : ℝ) + 1
  let b := mertensPrefix (n + 1) ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ a + 1 := by linarith
  have he : EqOn (fun x : ℝ => |M x|^2 / x ^ 2) (fun x => b / x ^ 2) (Ioo a (a + 1)) := by
    intro x hx
    have hf : ⌊x⌋₊ = n + 1 := (Nat.floor_eq_iff (ha.trans hx.1).le).mpr
      (by simpa [a] using And.intro hx.1.le hx.2)
    dsimp [b]
    rw [sq_abs, mertensPrefix_eq_M_nat]
    simp only [M, hf, Nat.floor_natCast]
  have hi : IntervalIntegrable (fun x : ℝ => b / x ^ 2) volume a (a + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne')
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
    exact hi.congr_fun he.symm measurableSet_Ioo
  · have he' : EqOn (fun x : ℝ => |M x|^2 / x ^ 2) (fun x => b / x ^ 2)
        (uIoo a (a + 1)) := by simpa [uIoo, min_eq_left hab, max_eq_right hab] using he
    rw [intervalIntegral.integral_congr_uIoo he']
    have hd (x : ℝ) (hx : x ∈ uIcc a (a + 1)) :
        HasDerivAt (fun y : ℝ => (-b) * y⁻¹) (b / x ^ 2) x := by
      rw [uIcc_of_le hab] at hx
      rw [show b / x ^ 2 = (-b) * (-(x ^ 2)⁻¹) by simp [div_eq_mul_inv]]
      exact (hasDerivAt_inv (ha.trans_le hx.1).ne').const_mul (-b)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    change -b * (a + 1)⁻¹ - -b * a⁻¹ = b / (a * (a + 1))
    field_simp
    ring

theorem paretoEnergy_cells (N : ℕ) :
    IntervalIntegrable (fun x : ℝ => |M x|^2 / x ^ 2) volume 1 (N + 1 : ℝ) ∧
    paretoEnergy (N + 1 : ℝ) = ∑ n ∈ Finset.range N,
      mertensPrefix (n + 1) ^ 2 / (((n : ℝ) + 1) * (n + 1 + 1)) := by
  induction N with
  | zero => simp [paretoEnergy]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.1.trans (cell n).1, ?_⟩
    unfold paretoEnergy
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 (cell n).1,
      (cell n).2, Finset.sum_range_succ]
    exact congrArg (· + _) ih.2

theorem prefix_le_pareto (N : ℕ) :
    finiteEnergy 0 N ≤ 2 * paretoEnergy (N + 1 : ℝ) := by
  rw [(paretoEnergy_cells N).2, Finset.mul_sum]
  unfold finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
  apply Finset.sum_le_sum
  intro n _
  have hw : weight 0 n = (((n : ℝ) + 1) ^ 2)⁻¹ := by
    unfold weight
    norm_num [Real.rpow_neg, Real.rpow_two]
  rw [hw]
  change (((n : ℝ) + 1) ^ 2)⁻¹ * mertensPrefix (n + 1) ^ 2 ≤ _
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (mertensPrefix (n + 1)))]

theorem prefixCubic_of_integral
    (H : paretoEnergy =o[atTop] (fun X : ℝ => Real.log X ^ 3)) : PrefixCubic := by
  intro δ hd
  obtain ⟨X, hX⟩ := eventually_atTop.1 (H.bound (show 0 < δ / 16 by positivity))
  obtain ⟨k, hk⟩ := exists_nat_gt X
  refine ⟨finiteEnergy 0 (k + 1), finiteEnergy_nonneg _ _, ?_⟩
  intro n
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  by_cases hn : n ≤ k
  · exact (finiteEnergy_monotone 0 (Nat.succ_le_succ hn)).trans (le_add_of_nonneg_right
      (by positivity))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : X ≤ (n : ℝ) + 1 + 1 := by
    have hkn : (k : ℝ) < n := by exact_mod_cast lt_of_not_ge hn
    linarith
  have hlog : Real.log ((n : ℝ) + 1 + 1) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have hh := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1 + 1)
      (show (n : ℝ) + 1 + 1 ≤ (n + 1) ^ 2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  have hp := prefix_le_pareto (n + 1)
  rw [Nat.cast_succ] at hp
  have hb := hX _ h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg
    (Real.log_nonneg (by linarith : 1 ≤ (n : ℝ) + 1 + 1)) 3)] at hb
  nlinarith only [hp, hb, le_abs_self (paretoEnergy ((n : ℝ) + 1 + 1)),
    finiteEnergy_nonneg 0 (k + 1), mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 3) hd.le]

/-- The discrete prefix also controls a real endpoint in the last cell. -/
theorem pareto_le_prefix {X : ℝ} {N : ℕ} (hx : 1 ≤ X) (hN : X ≤ (N : ℝ) + 1) :
    paretoEnergy X ≤ finiteEnergy 0 N := by
  have hm : paretoEnergy X ≤ paretoEnergy ((N : ℝ) + 1) := by
    let f (x : ℝ) := |M x|^2 / x ^ 2
    have hi := (paretoEnergy_cells N).1
    have hn : 1 ≤ (N : ℝ) + 1 := hx.trans hN
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp hi
    have h1 : IntervalIntegrable f volume 1 X :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
        (hi'.mono_set (Icc_subset_Icc le_rfl hN))
    have h2 : IntervalIntegrable f volume X ((N : ℝ) + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hN).mpr
        (hi'.mono_set (Icc_subset_Icc hx le_rfl))
    unfold paretoEnergy
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hN
      (fun x _ => by unfold f; positivity))
  refine hm.trans ?_
  rw [(paretoEnergy_cells N).2]
  unfold finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
  apply Finset.sum_le_sum
  intro n _
  have hw : weight 0 n = (((n : ℝ) + 1) ^ 2)⁻¹ := by
    unfold weight
    norm_num [Real.rpow_neg, Real.rpow_two]
  rw [hw, inv_mul_eq_div]
  unfold mertensPrefix
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem AbelCubic.integral (H : AbelCubic) :
    paretoEnergy =o[atTop] (fun X : ℝ => Real.log X ^ 3) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro δ hd
  have ht : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    ht.eventually (H (δ / Real.exp 2) (by positivity))] with X hx hb
  let N := ⌊X⌋₊
  have hN : X ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one X).le
  have hl := Real.log_pos hx
  have hp : 0 ≤ paretoEnergy X :=
    intervalIntegral.integral_nonneg hx.le (fun x _ => by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_pos (pow_pos hl 3)]
  have he : finiteEnergy 0 N ≤ Real.exp 2 * finiteEnergy (Real.log X)⁻¹ N := by
    unfold finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hn' : (n : ℝ) + 1 ≤ X := le_trans
      (by exact_mod_cast (Finset.mem_range.mp hn : n + 1 ≤ N) : (n : ℝ) + 1 ≤ N)
      (Nat.floor_le (by linarith : 0 ≤ X))
    have hv := Real.log_le_log (by positivity) hn'
    unfold weight
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      ← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith
  refine (pareto_le_prefix hx.le hN).trans (he.trans ?_)
  have hu := hb N
  rw [inv_pow, inv_mul_eq_div] at hu
  have hh := (div_le_div_iff₀ (by positivity) (Real.exp_pos _)).mp hu
  rwa [mul_comm (Real.exp 2)]

/-- Exact equivalence between sharp cutoff and uniform damping at cubic scale. -/
theorem integral_iff_abel :
    (paretoEnergy =o[atTop] (fun X : ℝ => Real.log X ^ 3)) ↔ AbelCubic :=
  ⟨fun h => (prefixCubic_of_integral h).abel, AbelCubic.integral⟩

private theorem pseries {h : ℝ} (hh : 0 < h) (ht : h ≤ 1) (N : ℕ) :
    h * (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-1 - 2 * h)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    let r := -1 - 2 * h
    have hm : AntitoneOn (fun x : ℝ => x ^ r) (Icc 1 (1 + (n : ℝ))) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy
        (by dsimp [r]; linarith)
    have hk : (0 : ℝ) ∉ uIcc 1 (1 + (n : ℝ)) := by
      rw [uIcc_of_le (by simp)]
      simp
    have hi := hm.sum_le_integral
    rw [integral_rpow (Or.inr ⟨by dsimp [r]; linarith, hk⟩),
        show r + 1 = -2 * h by dsimp [r]; ring, Real.one_rpow] at hi
    have hx : 0 ≤ (1 + (n : ℝ)) ^ (-2 * h) := by positivity
    have hr := (le_div_iff_of_neg (by linarith : -2 * h < 0)).mp hi
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow]
    change h * ((∑ i ∈ Finset.range n, ((i : ℝ) + 1 + 1) ^ r) + 1) ≤ 2
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (_ + 1)] at hr
    nlinarith only [ht, hx, hr]

/-- The diagonal costs at most 2h² on the cubic scale, uniformly in cutoff. -/
theorem diagonal_cubic {h : ℝ} (hh : 0 < h) (ht : h ≤ 1) (N : ℕ) :
    h ^ 3 * diagonal h N ≤ 2 * h ^ 2 := by
  have hu := RiemannResearch.LinearAlgebra.CumulativeCellEnergy.diagonalEnergy_le_linear_weight
    (weight h) mobiusCoefficients (fun n => (weight_pos h n).le)
    mobiusCoefficients_sq_le_one N
  simp only [weight_mul_index] at hu
  unfold diagonal
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hh.le 3)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (pseries hh ht N) (sq_nonneg h)]

/-- Only an upper bound for the signed pairs is required. All weights
and boundary terms are those in `offDiagonal_pair_sum`. -/
theorem integral_iff_signed :
    (paretoEnergy =o[atTop] (fun X : ℝ => Real.log X ^ 3)) ↔
    ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ N, h ^ 3 * offDiagonal h N ≤ δ := by
  rw [integral_iff_abel]
  constructor
  · intro H δ hd
    filter_upwards [H δ hd, self_mem_nhdsWithin] with h hb hh
    change 0 < h at hh
    intro N
    have hu := hb N
    rw [finiteEnergy_identity] at hu
    nlinarith only [hu, mul_nonneg (pow_nonneg hh.le 3) (diagonal_nonneg h N)]
  · intro H δ hd
    have ht : Tendsto (fun h : ℝ => 2 * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 2).const_mul 2
    filter_upwards [H (δ / 2) (by positivity), self_mem_nhdsWithin,
        ht.eventually_lt_const (by positivity : 0 < δ / 2),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with h hb hh ht' hu
    intro N
    rw [finiteEnergy_identity, mul_add]
    linarith [hb N, diagonal_cubic (h := h) hh (le_of_lt hu) N]

/-- Pointwise transform estimate from the *same* common cutoff bound for
all N. The factor h ^ 4 is what detects even a double zero. -/
theorem transform_bound {h δ : ℝ} (hh : 0 < h) (ht : h ≤ 1)
    (hb : ∀ N, h ^ 3 * finiteEnergy h N ≤ δ)
    {s : ℂ} (hs : s.re = 1 / 2 + 2 * h) (hne : s ≠ 1) :
    h ^ 4 * ‖(riemannZeta s)⁻¹‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 * δ := by
  have hE : HasFiniteEnergy h := (hasFiniteEnergy_iff_bounded_finiteEnergy h).2
    ⟨δ / h ^ 3, fun n => (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hb n)⟩
  have hs0 : 0 < s.re := by linarith
  have hs1 : 1 / 2 + h < s.re := by linarith
  rw [← mertensTransform_eq_inv_zeta_of_hasFiniteEnergy h hh.le hE hs1 hne]
  have hl := (mertensTransform_summable h hE hs0 hs1).hasSum.tendsto_sum_nat
  apply le_of_tendsto ((hl.norm.pow 2).const_mul (h ^ 4))
  filter_upwards with N
  let a (n : ℕ) := |mertensPrefix (n + 1)| * ((n : ℝ) + 1) ^ (-1 - h)
  let b (n : ℕ) := ((n : ℝ) + 1) ^ (-1 / 2 - h)
  have he : ∑ n ∈ Finset.range N, a n ^ 2 = finiteEnergy h N := by
    unfold finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
    apply Finset.sum_congr rfl
    intro n _
    unfold a weight mertensPrefix
    rw [mul_pow, sq_abs, pow_two (((n : ℝ) + 1) ^ (-1 - h)), ← Real.rpow_add (by positivity),
      show -1 - h + (-1 - h) = -2 - 2 * h by ring, mul_comm]
  have hp : h * (∑ n ∈ Finset.range N, b n ^ 2) ≤ 2 := by
    unfold b
    refine le_trans (le_of_eq ?_) (pseries hh ht N)
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [pow_two, ← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hn :
      ‖∑ n ∈ Finset.range N, mellinFirst s (n + 1) * (mertensPrefix (n + 1) : ℂ)‖ ≤
        ‖s‖ * ∑ n ∈ Finset.range N, a n * b n := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (mellinFirst_norm_le s hs0 (n + 1)
      (Nat.succ_pos _)) (abs_nonneg _)).trans_eq ?_
    dsimp [a, b]
    simp only [Nat.cast_add, Nat.cast_one, hs]
    rw [mul_assoc (|mertensPrefix _|), ← Real.rpow_add (by positivity),
      show -1 - h + (-1 / 2 - h) = -(1 / 2 + 2 * h) - 1 by ring]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  rw [he] at hc
  have hd := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (pow_nonneg hh.le 3) (finiteEnergy_nonneg h N))
  have hu : h ^ 4 * (∑ i ∈ Finset.range N, a i * b i) ^ 2 ≤ 2 * δ := by
    nlinarith only [hd, mul_le_mul_of_nonneg_left hc (pow_nonneg hh.le 4), hb N]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (by positivity : 0 ≤ h ^ 4)).trans ?_
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg ‖s‖)]

private theorem abel_finite {h δ : ℝ} (hh : 0 < h)
    (hb : ∀ N, h ^ 3 * finiteEnergy h N ≤ δ) : HasFiniteEnergy h :=
  (hasFiniteEnergy_iff_bounded_finiteEnergy h).2
    ⟨δ / h ^ 3, fun n => (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hb n)⟩

/-- Only a frequent common bound is used to exclude multiple zeros. -/
theorem simple_of_frequent
    (H : ∀ δ : ℝ, 0 < δ → ∃ᶠ h in 𝓝[>] (0 : ℝ), ∀ N, h ^ 3 * finiteEnergy h N ≤ δ)
    {ρ : ℂ} (hr : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0) :
    deriv riemannZeta ρ ≠ 0 := by
  have h1 : ρ ≠ 1 := by intro he; norm_num [he] at hr
  let s (h : ℝ) : ℂ := ρ + ((2 * h : ℝ) : ℂ)
  have hs : Tendsto s (𝓝[>] 0) (𝓝 ρ) := by
    have hc : Continuous s := by unfold s; fun_prop
    simpa [s] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hre (h : ℝ) : (s h).re = 1 / 2 + 2 * h := by simp [s, hr]
  have hne : ∀ᶠ h in 𝓝[>] (0 : ℝ), s h ≠ 1 := hs.eventually (eventually_ne_nhds h1)
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hnt : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta z = 0 := by
    intro he
    obtain ⟨h, hb, hh, hne', he'⟩ := ((H 1 one_pos).and_eventually
      (hpos.and (hne.and (hs.eventually he)))).exists
    exact zeta_ne_zero_of_hasFiniteEnergy h hh.le (abel_finite hh hb)
      (show 1 / 2 + h < (s h).re by rw [hre]; linarith) hne' he'
  obtain ⟨m, g, hg, hg0, hfac⟩ :=
    (analyticAt_riemannZeta h1).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnt
  have hm : m = 1 := by
    have hm0 : m ≠ 0 := by
      intro he
      have hu := hfac.self_of_nhds
      apply hg0
      simpa [he, hz] using hu.symm
    by_contra hn
    have hm2 : 2 ≤ m := by omega
    let B := ‖g ρ‖ + 1
    let D := ‖ρ‖ + 1
    have hp : 0 < B := by unfold B; positivity
    have hd : 0 < D := by unfold D; positivity
    have hg' : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖g (s h)‖ < B :=
      (hg.continuousAt.tendsto.comp hs).norm.eventually_lt_const (by unfold B; linarith)
    have hs' : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖s h‖ < D :=
      hs.norm.eventually_lt_const (by unfold D; linarith)
    have ht : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 / 2 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
    let δ := 1 / (64 * B ^ 2 * D ^ 2)
    have hd' : 0 < δ := by unfold δ; positivity
    obtain ⟨h, hb, hh, hne', he, hu, hv, hw⟩ := ((H δ hd').and_eventually
      (hpos.and (hne.and ((hs.eventually hfac).and (hg'.and (hs'.and ht)))))).exists
    have ht' := transform_bound hh (by linarith) hb (hre h) hne'
    have hnz := zeta_ne_zero_of_hasFiniteEnergy h hh.le (abel_finite hh hb)
      (show 1 / 2 + h < (s h).re by rw [hre]; linarith) hne'
    have hbz : ‖riemannZeta (s h)‖ ≤ (2 * h) ^ 2 * B := by
      rw [he, smul_eq_mul, norm_mul, norm_pow, show s h - ρ = ((2 * h : ℝ) : ℂ) by
        unfold s; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul (pow_le_pow_of_le_one (by positivity) (by linarith) hm2)
        hu.le (norm_nonneg _) (by positivity)
    rw [norm_inv, inv_pow, ← div_eq_mul_inv] at ht'
    have hle := (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hnz) 2)).mp ht'
    have hu' := hle.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hv.le 2) (by norm_num : (0:ℝ) ≤ 2)) hd'.le)
      (pow_le_pow_left₀ (norm_nonneg _) hbz 2) (by positivity) (by positivity))
    have heq : 2 * D ^ 2 * δ * ((2 * h) ^ 2 * B) ^ 2 = h ^ 4 / 2 := by
      unfold δ
      field_simp
      ring
    rw [heq] at hu'
    linarith [pow_pos hh 4]
  have he : riemannZeta =ᶠ[𝓝 ρ] fun z => (z - ρ) * g z := by
    filter_upwards [hfac] with z hz'
    simpa [hm, smul_eq_mul] using hz'
  have hd := (((hasDerivAt_id' ρ).sub_const ρ).mul
    hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  rw [hd.deriv]
  simpa using hg0

/-- Both zero location and simplicity follow from the integral input alone. -/
theorem rh_and_simple_of_integral
    (H : paretoEnergy =o[atTop] (fun X : ℝ => Real.log X ^ 3)) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 → deriv riemannZeta ρ ≠ 0 := by
  have hp := prefixCubic_of_integral H
  have hr : RiemannHypothesis := by
    apply riemannHypothesis_of_hasFiniteEnergy_forall
    intro h hh
    obtain ⟨C, hc, hb⟩ := hp 1 one_pos
    exact abel_finite hh (damped_bound one_pos hc hh hb)
  refine ⟨hr, fun ρ hz hn h1 => ?_⟩
  exact simple_of_frequent (fun δ hd => (hp.abel δ hd).frequently) (hr ρ hz hn h1) hz

end RiemannResearch.RH.MertensWeightedEnergy
