/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotCompleteRows
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotRealCutoff
import RiemannResearch.Analysis.ConreyBaluyotMovingMain

/-!
# Upper bound for the complete residue term

The complete mean has a nonpositive bulk term, an exact diagonal
square tail, and an endpoint error. The diagonal tail is at most
the centered Euler-product coefficient energy. The square gcd bound
sums the half-step error over every divisor pair at the sharp length.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open SelbergMollifier ActualZeroOrdinate

def principalRows (T σ y : ℝ) (N J X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    mellinRealCoeff σ y d * mellinRealCoeff σ y e * completeEntry T (2 * σ) J X d e

def squareEndpoint (σ y : ℝ) (N X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    mellinRealCoeff σ y d * mellinRealCoeff σ y e *
      multiplesPowerTail (2 * σ) X (Nat.lcm d e)

theorem squareEndpoint_eq {σ : ℝ} (hσ : 1 / 2 < σ) (y : ℝ) (N X : ℕ) :
    squareEndpoint σ y N X =
      firstPoleFactor σ y N - ∑ n ∈ Finset.Icc 1 X, productSquare σ y N n := by
  have hp : (∑ n ∈ Finset.Icc 1 X, productSquare σ y N n) =
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        mellinRealCoeff σ y d * mellinRealCoeff σ y e *
          ((Nat.lcm d e : ℝ) ^ (-(2 * σ)) * rowPowerHead (2 * σ) (X / Nat.lcm d e)) := by
    have he (m : ℕ) : productSquare σ y N m =
        ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
          mellinRealCoeff σ y d * mellinRealCoeff σ y e *
            (if Nat.lcm d e ∣ m then (m : ℝ) ^ (-(2 * σ)) else 0) := by
      unfold productSquare productDivisorCoeff
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;> simp [Nat.lcm_dvd_iff, hd, he]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he'
    have hl := Nat.lcm_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he').1
    rw [← Finset.mul_sum, sum_on_multiples hl (fun m => (m : ℝ) ^ (-(2 * σ))), rowPowerHead]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm]
  rw [hp, eq_sub_iff_add_eq]
  unfold squareEndpoint firstPoleFactor gcdForm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd0 := (Finset.mem_Icc.mp hd).1
  have he0 := (Finset.mem_Icc.mp he).1
  have hg : 0 < (Nat.gcd d e : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left e hd0)
  have hl : (Nat.lcm d e : ℝ) = (d : ℝ) * e / (Nat.gcd d e : ℝ) := by
    rw [eq_div_iff hg.ne', mul_comm]
    exact_mod_cast Nat.gcd_mul_lcm d e
  rw [multiplesPowerTail, ← mul_add, ← mul_add, add_comm (rowPowerTail _ _),
    rowPower_total (by linarith), show 2 * σ / 2 = σ by ring, hl,
    Real.div_rpow (by positivity) hg.le, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.rpow_neg hg.le, div_inv_eq_mul]
  unfold poleCoeff
  ring

theorem squareEndpoint_le {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N X : ℕ} (hn : 1 ≤ N) (hx : 1 ≤ X) :
    squareEndpoint σ y N X ≤ firstPoleFactor σ y N - 1 := by
  rw [squareEndpoint_eq hσ]
  apply sub_le_sub_left
  have h1 : productSquare σ y N 1 = 1 := by
    simp [productSquare, productDivisorCoeff, Nat.dvd_one, mellinRealCoeff, hn,
      (weight_re_pos_of_pos hσ hy).ne']
  exact h1.ge.trans (Finset.single_le_sum (f := productSquare σ y N)
    (fun n _ => by unfold productSquare; positivity) (Finset.mem_Icc.mpr ⟨le_refl _, hx⟩))

def principalBulk (T σ y : ℝ) (N J X : ℕ) : ℝ :=
  completeBase T (2 * σ) J X *
    gcdForm (2 - 2 * σ) N (fun d => mellinRealCoeff σ y d / d)

theorem principalBulk_nonpos {T σ : ℝ} (ht : 0 < T) (hσ : σ < 1) (y : ℝ)
    (N : ℕ) {J X : ℕ} (hX : (X : ℝ) ≤ T * J) :
    principalBulk T σ y N J X ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (completeBase_nonpos ht _ hX)
    (gcdForm_nonneg (by linarith : 0 < 2 - 2 * σ) N _)

theorem principalRows_error {T σ y : ℝ} (ht : 0 < T) (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N J X : ℕ} (hn : 1 ≤ N) (hx : N * N ≤ X) (hX : (X : ℝ) ≤ T * J) :
    |principalRows T σ y N J X - (principalBulk T σ y N J X + squareEndpoint σ y N X)| ≤
      (2 * (N : ℝ) ^ 2 + T * (32 * N)) * (X : ℝ) ^ (-(2 * σ)) := by
  let S := Finset.Icc 1 N
  let cost := fun d e : ℕ => (Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * e)
  trans ∑ d ∈ S, ∑ e ∈ S, (2 + T * cost d e) * (X : ℝ) ^ (-(2 * σ))
  · unfold principalRows principalBulk gcdForm squareEndpoint
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hd0, hdN⟩ := Finset.mem_Icc.mp hd
    obtain ⟨he0, heN⟩ := Finset.mem_Icc.mp he
    have hl : Nat.lcm d e ≤ X :=
      (Nat.lcm_le_mul hd0 he0).trans ((Nat.mul_le_mul hdN heN).trans hx)
    have hu := completeEntry_bound ht (by linarith : 1 < 2 * σ) hd0 he0 hl hX
    have hm (j : ℕ) (hj : 0 < j) : |mellinRealCoeff σ y j| ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_mellinRealCoeff_le_one hσ hy hj
    apply le_trans _ hu
    have hf : |mellinRealCoeff σ y d * mellinRealCoeff σ y e| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hm _ hd0) (abs_nonneg _) (hm _ he0)
    apply le_trans _ (mul_le_of_le_one_left (abs_nonneg _) hf)
    rw [← abs_mul]
    exact le_of_eq (congrArg abs (by ring))
  · simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := gcd_square_mass_le hn
    change (∑ d ∈ S, ∑ e ∈ S, cost d e) ≤ _ at h
    simp only [Finset.sum_const, nsmul_eq_mul, show S.card = N by simp [S, Nat.card_Icc]]
    linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem movingSharp_lengths {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      let N := movingLength T k
      let X := eulerProductCut T N
      1 / 2 < movingSigma T k ∧ movingSigma T k < 1 ∧
      1 ≤ N ∧ 0 < movingScale T k ∧ N * N ≤ X ∧
      T * (N : ℝ) ≤ X ∧ (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingLength_bounds hB,
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with T ht hl hr
  intro k hk hb
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have hk0 : 0 < k := by omega
  rw [← mul_div_assoc] at hr
  have hq := (div_le_div_of_nonneg_right hb hlog.le).trans hr
  obtain ⟨hy, hn, _, hnT⟩ := hl k hk hb
  have hu : T ≤ (⌈8 * T⌉₊ : ℝ) := (show T ≤ 8 * T by linarith).trans (Nat.le_ceil _)
  have hv : (⌈8 * T⌉₊ : ℝ) ≤ 9 * T :=
    by linarith only [ht, Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * T)]
  refine ⟨lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T),
    by unfold movingSigma; linarith only [hq], hn, by linarith only [hy],
    Nat.mul_le_mul_right _ (Nat.cast_le.mp (hnT.trans hu)), ?_, ?_⟩
  · rw [eulerProductCut, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
  · rw [eulerProductCut, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (movingLength T k))]

/-- Uniform principal-row bound before choosing a smoothing scale. -/
theorem principalRows_at_strike {T y : ℝ} {N J X k : ℕ} (ht : 1 < T)
    (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k < 1)
    (hy : 0 < y) (hn : 1 ≤ N) (hx : N * N ≤ X)
    (hlo : T * (N : ℝ) ≤ X) (hhi : (X : ℝ) ≤ T * J) :
    principalRows T (movingSigma T k) y N J X ≤
      firstPoleFactor (movingSigma T k) y N - 1 + 34 * Real.exp (-2 * (k : ℝ)) := by
  let σ := movingSigma T k
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have hn' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have hx' : (N : ℝ) ^ 2 ≤ X := by rw [sq]; exact_mod_cast hx
  have htX : T ≤ X := (le_mul_of_one_le_right ht0.le hn').trans hlo
  have hx0 := ht0.trans_le htX
  have hX : 1 ≤ X := Nat.one_le_cast.mp (ht.le.trans htX)
  have ha : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤ Real.exp (-2 * (k : ℝ)) := by
    have he : (X : ℝ) ^ (1 - 2 * σ) = (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    rw [← he]
    change 1 / 2 < σ at hs
    apply (Real.rpow_le_rpow_of_nonpos ht0 htX (by linarith only [hs] : 1 - 2 * σ ≤ 0)).trans_eq
    rw [Real.rpow_def_of_pos ht0]
    congr 1
    unfold σ movingSigma
    field_simp
    ring
  have hc : (2 * (N : ℝ) ^ 2 + T * (32 * N)) * (X : ℝ) ^ (-(2 * σ)) ≤
      34 * Real.exp (-2 * (k : ℝ)) := by
    have hq : 2 * (N : ℝ) ^ 2 + T * (32 * N) ≤ 34 * X := by
      change T * (N : ℝ) ≤ X at hlo
      linarith only [hlo, hx']
    linarith only [ha, mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (X : ℝ) ^ (-(2 * σ)))]
  have he := (abs_le.mp (principalRows_error ht0 hs hy hn hx hhi)).2.trans hc
  have hd := squareEndpoint_le hs hy hn hX
  have hq := principalBulk_nonpos ht0 hs1 y N hhi
  linarith only [he, hd, hq]

def movingPrincipalRows (T : ℝ) (k : ℕ) : ℝ :=
  let N := movingLength T k
  principalRows T (movingSigma T k) (movingScale T k) N (9 * N) (eulerProductCut T N)

theorem principalRows_uniform {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingPrincipalRows T k ≤ (8 * Real.exp 2 + 42) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingSharp_lengths hB, moving_firstPole_bound hB]
    with T ht hl hp
  intro k hk hb
  let N := movingLength T k
  let X := eulerProductCut T N
  let σ := movingSigma T k
  let y := movingScale T k
  have ht0 := zero_lt_one.trans ht
  obtain ⟨hs, hs1, hn, hy, hx, hlo, hhi⟩ := hl k hk hb
  have ha := principalRows_at_strike ht hs hs1 hy hn hx hlo hhi
  have hf : firstPoleFactor σ y N - 1 ≤ (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    have hh := hp k hk hb
    unfold movingFirstPole at hh
    unfold σ y N
    linarith only [hh]
  change principalRows T σ y N (9 * N) X ≤ _
  dsimp only [σ, y, N, X] at *
  linarith only [ha, hf]

end RiemannResearch.Analysis.ConreyBaluyot
