/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinFreeMellinSupport
import RiemannResearch.Analysis.FMZPrimeBlocks
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Uniform Mellin comparison after deleting all twin starts

Source: user-provided dyadic sparsity argument. The cutoff is on the source.
The quantitative variant keeps its extra sieve hypothesis explicit.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinFreeMellinSupport
open RiemannResearch.RH MontgomeryPrimeTrace FMZPrimeBlocks

theorem moved_iff (p : ℕ) : move p ≠ p ↔ (p+2).Prime := by
  by_cases h : p = 3
  · subst p
    decide
  rw [move, if_neg h]
  split <;> simp_all

def movedWeight (p : ℕ) : ℝ :=
  if p.Prime ∧ (p+2).Prime then Real.log p / p else 0

def movedSum (N : ℕ) : ℝ := ∑ p ∈ range (N+1), movedWeight p

def movedMass (T : ℝ) : ℝ := movedSum ⌊T⌋₊ / Real.log T

theorem movedWeight_nonneg (p : ℕ) : 0 ≤ movedWeight p := by
  unfold movedWeight
  split
  · rename_i h
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (by positivity)
  · exact le_rfl

theorem movedSum_mono : Monotone movedSum := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun p _ _ => movedWeight_nonneg p)

theorem movedSum_nonneg (N : ℕ) : 0 ≤ movedSum N :=
  sum_nonneg fun p _ => movedWeight_nonneg p

theorem signed_difference (T g : ℝ) :
    relocated T g - primeOnlyKernel T g =
      ∑ p ∈ range (⌊T⌋₊+1), ((movedWeight p / Real.log T : ℝ) : ℂ) *
        (centeredLogPhase T g (move p) - centeredLogPhase T g p) := by
  rw [relocated, primeOnlyKernel, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hq : (p+2).Prime
    · simp [← mul_sub, movedWeight, primeSquareWeight, hp, hq]
    · have he : move p = p := by simpa only [ne_eq, not_not] using mt (moved_iff p).mp hq
      simp [he]
  · simp [primeSquareWeight, movedWeight, hp]

theorem uniform_bound {T : ℝ} (ht : 1 < T) (g : ℝ) :
    ‖relocated T g - primeOnlyKernel T g‖ ≤ 2 * movedMass T := by
  rw [signed_difference, movedMass, movedSum, Finset.sum_div, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  have hw := div_nonneg (movedWeight_nonneg p) (Real.log_pos ht).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hw
  simp only [centeredLogPhase, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem block_identity (X : ℕ) :
    movedSum (2*X) - movedSum X = ∑ p ∈ shiftSet X 2, Real.log p / p := by
  have hd : Disjoint (range (X+1)) (Ioc X (2*X)) := by
    simp only [disjoint_left, mem_range, mem_Ioc]
    omega
  have he : range (2*X+1) = range (X+1) ∪ Ioc X (2*X) := by
    ext p
    simp only [mem_union, mem_range, mem_Ioc]
    omega
  rw [movedSum, movedSum, he, sum_union hd, add_sub_cancel_left, shiftSet,
    P, sum_filter, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hu : p+2 ≤ 2*X+2 := Nat.add_le_add_right (mem_Ioc.mp hp).2 2
  by_cases h : p.Prime <;> simp [movedWeight, h, hu]

theorem block_bound {X : ℕ} (hx : 2 ≤ X) :
    movedSum (2*X) - movedSum X ≤ 2 * pairMass X 2 := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  rw [block_identity, pairMass, ← mul_assoc, mul_comm _ ((shiftSet X 2).card : ℝ),
    ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hl' : (X:ℝ) ≤ p := by exact_mod_cast hl.le
  have hu' : (p:ℝ) ≤ 2*X := by exact_mod_cast hu
  have hp0 := hx0.trans_le hl'
  have hh := Real.log_le_log hp0 hu'
  rw [Real.log_mul (by norm_num) hx0.ne'] at hh
  rw [scale, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hx0 hl').trans
    (div_le_div_of_nonneg_right (by linarith [Real.log_le_log (by norm_num) hx']) hx0.le)

theorem small_blocks :
    Tendsto (fun X => movedSum (2*X) - movedSum X) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun X => 2 * pairMass X 2) atTop (𝓝 0) by
    simpa using (sparse_pairs (h:=2) (by decide)).const_mul 2)
  · exact Eventually.of_forall fun X => sub_nonneg.mpr (movedSum_mono (by omega))
  · exact (eventually_ge_atTop 2).mono fun _ hx => block_bound hx

/-- Discrete summation, allowing the last dyadic interval to overshoot. -/
theorem dyadic_majorant (f : ℕ → ℝ)
    (h : ∀ᶠ k : ℕ in atTop,
      movedSum (2 * 2 ^ k) - movedSum (2 ^ k) ≤ f (k + 1) - f k) :
    ∃ C : ℝ, ∀ k : ℕ, movedSum (2 ^ k) ≤ C + f k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨C,hC⟩ := ((Set.finite_Iic N).image (fun k => movedSum (2 ^ k) - f k)).bddAbove
  refine ⟨C, fun k => ?_⟩
  induction k with
  | zero => exact sub_le_iff_le_add.mp (hC ⟨0, Nat.zero_le _, rfl⟩)
  | succ k ih =>
    by_cases hk : k < N
    · exact sub_le_iff_le_add.mp (hC ⟨k + 1, hk, rfl⟩)
    · have h' := hN k (le_of_not_gt hk)
      rw [pow_succ']
      linarith

private theorem dyadic_index {T : ℝ} (ht : 2 ≤ T) :
    let k := Nat.log 2 ⌊T⌋₊
    ⌊T⌋₊ ≤ 2^(k + 1) ∧ 1 ≤ k ∧ (k:ℝ) * Real.log 2 ≤ Real.log T := by
  let k := Nat.log 2 ⌊T⌋₊
  have hn : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ht)
  have hp : 2 ^ k ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hb : (2:ℝ)^k ≤ T :=
    (show (2:ℝ)^k ≤ ⌊T⌋₊ by exact_mod_cast hp).trans (Nat.floor_le (by linarith))
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le, ?_, ?_⟩
  · exact Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  · simpa only [Real.log_pow] using Real.log_le_log (by positivity) hb

theorem movedMass_limit : Tendsto movedMass atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := small_blocks.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let a := ε / 2 * Real.log 2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC⟩ := dyadic_majorant (fun k => a * k) (by
    filter_upwards [hs.eventually (gt_mem_nhds ha)] with k hk
    push_cast
    exact hk.le.trans (by apply le_of_eq; ring))
  have hz := Real.tendsto_log_atTop.const_div_atTop (C+a)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    hz.eventually (gt_mem_nhds (half_pos hε))] with T ht hsmall
  have hlog := Real.log_pos (show 1 < T by linarith)
  let k := Nat.log 2 ⌊T⌋₊
  obtain ⟨hu,_,hb⟩ := dyadic_index ht
  have hsum := (movedSum_mono hu).trans (hC (k + 1))
  have hb' : a * (k:ℝ) ≤ ε / 2 * Real.log T := by
    rw [show a * (k:ℝ) = ε / 2 * ((k:ℝ)*Real.log 2) by unfold a; ring]
    exact mul_le_mul_of_nonneg_left hb (half_pos hε).le
  rw [Real.dist_eq,sub_zero,movedMass,
    abs_of_nonneg (div_nonneg (movedSum_nonneg _) hlog.le),div_lt_iff₀ hlog]
  have hsmall' := (div_lt_iff₀ hlog).mp hsmall
  push_cast at hsum
  linarith

theorem uniform_relocation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, ‖relocated T g - primeOnlyKernel T g‖ < ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    movedMass_limit.eventually (gt_mem_nhds (half_pos hε))] with T ht hm
  exact fun g => (uniform_bound ht g).trans_lt (by linarith)

/-- A dyadic twin sieve estimate suffices for the quantitative rate.
The hypothesis is stronger than the qualitative fixed-modulus theorem.
For the external sieve input see Pascadi, arXiv:2505.00653, Corollary 1.4. -/
theorem rate_of_sieve {B : ℝ} (hB : 0 ≤ B)
    (hsieve : ∀ᶠ X : ℕ in atTop, pairMass X 2 ≤ B / Real.log X) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      movedMass T ≤ (C + (4*B/Real.log 2) * Real.log (Real.log T)) / Real.log T := by
  let D := 4*B/Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := div_nonneg (by positivity) hl.le
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  obtain ⟨C,hC⟩ := dyadic_majorant (fun k => D * Real.log k) (by
    filter_upwards [ht.eventually hsieve,ht.eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 1] with k hs hk hk1
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0:ℝ) < k := by linarith
    refine (block_bound hk).trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans ?_)
    push_cast
    rw [Real.log_pow, ← mul_sub]
    have hg : 1 / ((k:ℝ)+1) ≤ Real.log ((k:ℝ)+1) - Real.log k := by
      have hg' := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
      rw [Real.log_div hk0.ne' (by positivity)] at hg'
      have hsum : (k:ℝ)/(k+1) + 1/(k+1) = 1 := by
        rw [← add_div, div_self (by positivity)]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hD)
    unfold D
    field_simp
    nlinarith)
  refine ⟨C+D*Real.log (2/Real.log 2), fun T ht' => ?_⟩
  let k := Nat.log 2 ⌊T⌋₊
  obtain ⟨hu,hk,hk'⟩ := dyadic_index ht'
  have ht0 := Real.log_pos (show 1 < T by linarith)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hupper : (k:ℝ)+1 ≤ 2/Real.log 2 * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  have hlog := Real.log_le_log (by positivity) hupper
  rw [Real.log_mul (by positivity) ht0.ne'] at hlog
  apply div_le_div_of_nonneg_right _ ht0.le
  have hsum := (movedSum_mono hu).trans (hC (k+1))
  push_cast at hsum
  change movedSum ⌊T⌋₊ ≤ C + D*Real.log (2/Real.log 2) + D*Real.log (Real.log T)
  linarith [mul_le_mul_of_nonneg_left hlog hD]

private theorem prod_comparison {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 2) (hg : ∀ i, ‖g i‖ ≤ 2)
    {d : ℝ} (hd : ∀ i, ‖f i - g i‖ ≤ 2 * d) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card * (2:ℝ)^s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hb : ‖∏ j ∈ s, g j‖ ≤ (2:ℝ)^s.card := by
      refine (Finset.norm_prod_le _ _).trans ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun j _ => norm_nonneg (g j)) (fun j _ => hg j)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi,
      show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, pow_succ, Nat.cast_add, Nat.cast_one]
    have h₁ := mul_le_mul (hf i) ih (norm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hb (hd i) (norm_nonneg _) (by positivity)
    linarith

private theorem kernel_norms {T : ℝ} (ht : 1 < T) (g : ℝ) :
    ‖relocated T g‖ ≤ ‖primeOnlyKernel T 0‖ ∧
    ‖primeOnlyKernel T g‖ ≤ ‖primeOnlyKernel T 0‖ := by
  have h0 : primeOnlyKernel T 0 =
      ((∑ p ∈ range (⌊T⌋₊+1), primeSquareWeight p / Real.log T : ℝ) : ℂ) := by
    simp [primeOnlyKernel, centeredLogPhase]
  have bound (u : ℕ → ℕ) :
      ‖∑ p ∈ range (⌊T⌋₊+1), ((primeSquareWeight p / Real.log T : ℝ) : ℂ) *
        centeredLogPhase T g (u p)‖ ≤ ‖primeOnlyKernel T 0‖ := by
    rw [h0, Complex.norm_real, Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun p _ => ?_) (le_abs_self _))
    have hw : 0 ≤ primeSquareWeight p / Real.log T := by
      apply div_nonneg _ (Real.log_pos ht).le
      by_cases hp : p.Prime
      · rw [primeSquareWeight, if_pos hp]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
      · simp [primeSquareWeight, hp]
    simp only [norm_mul, centeredLogPhase, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, le_refl]
  exact ⟨bound move, bound id⟩

/-- The same bound covers arbitrary square cross-minors and moving sites.
The elementary Leibniz constant suffices for every fixed index type. -/
theorem det_comparison (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ T : ℝ in atTop, ∀ x y : ι → ℝ,
      ‖Matrix.det (Matrix.of fun i j => relocated T (x i - y j)) -
        Matrix.det (Matrix.of fun i j => primeOnlyKernel T (x i - y j))‖ ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        (Fintype.card ι * (2:ℝ)^Fintype.card ι * movedMass T) := by
  have hm : Tendsto (fun T => ‖primeOnlyKernel T 0‖) atTop (𝓝 1) := by
    simpa using (primeOnlyKernel_tendsto 0).norm
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with T ht hb
  intro x y
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib, ← card_univ,
    ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
  have hsign : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [← mul_sub, norm_mul, hsign, one_mul]
  simp only [Matrix.of_apply]
  simpa only [Finset.card_univ] using prod_comparison (univ : Finset ι)
    (fun i => relocated T (x (σ i) - y i)) (fun i => primeOnlyKernel T (x (σ i) - y i))
    (fun i => (kernel_norms ht (x (σ i) - y i)).1.trans hb.le)
    (fun i => (kernel_norms ht (x (σ i) - y i)).2.trans hb.le)
    (fun i => uniform_bound ht (x (σ i) - y i))

theorem uniform_determinants (ι : Type*) [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x y : ι → ℝ,
      ‖Matrix.det (Matrix.of fun i j => relocated T (x i - y j)) -
        Matrix.det (Matrix.of fun i j => primeOnlyKernel T (x i - y j))‖ < ε := by
  have h := (movedMass_limit.const_mul (Fintype.card ι * (2:ℝ)^Fintype.card ι)).const_mul
    (Fintype.card (Equiv.Perm ι) : ℝ)
  rw [mul_zero, mul_zero] at h
  filter_upwards [det_comparison ι, h.eventually (gt_mem_nhds hε)] with T hb he
  exact fun x y => (hb x y).trans_lt he

end RiemannResearch.Analysis.TwinFreeMellinSupport
