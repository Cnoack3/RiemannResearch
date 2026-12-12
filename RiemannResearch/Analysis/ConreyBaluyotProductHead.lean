/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.SelbergWeightedRadical
import RiemannResearch.Analysis.SelbergRadicalDiagonal
import RiemannResearch.Analysis.DirichletPolynomialMeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The product coefficients through the full height

Source: the moving-energy handoff. Expanding the divisor sum over every
positive integer gives the first arithmetic factor exactly. After the
unit coefficient is removed, the entire remaining coefficient energy
is O(exp(-2k)). The Dirichlet polynomial mean inequality therefore
handles all product indices up to T unconditionally. There is no use
of a Dirichlet series for zeta inside the critical strip.
-/
noncomputable section
open Complex Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open SelbergMollifier ActualZeroOrdinate

def productDivisorCoeff (σ y : ℝ) (N m : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, if d ∣ m then mellinRealCoeff σ y d else 0

def productSquare (σ y : ℝ) (N m : ℕ) : ℝ :=
  (productDivisorCoeff σ y N m) ^ 2 * (m : ℝ) ^ (-(2 * σ))

private theorem multiples_mass {a : ℝ} (ha : 1 < a) {l : ℕ} (hl : 0 < l) :
    HasSum (fun n : ℕ => if l ∣ n then (n : ℝ) ^ (-a) else 0)
      ((l : ℝ) ^ (-a) * diagonalZeta a) := by
  classical
  let S : Set ℕ := {n | l ∣ n}
  let f := fun n : ℕ => (n : ℝ) ^ (-a)
  let e : ℕ ≃ S :=
    { toFun := fun n => ⟨l * n,dvd_mul_right l n⟩
      invFun := fun m => m.val / l
      left_inv := fun n => Nat.mul_div_cancel_left n hl
      right_inv := fun m => Subtype.ext (Nat.mul_div_cancel' m.property) }
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith only [ha])
  have he : (∑' n, S.indicator f n) = (l : ℝ) ^ (-a) * diagonalZeta a := by
    rw [← tsum_subtype, ← e.tsum_eq]
    change (∑' n : ℕ, ((l * n : ℕ) : ℝ) ^ (-a)) = _
    simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg l) (Nat.cast_nonneg _),
      tsum_mul_left,diagonalZeta]
  rw [← he]
  have hi : (fun n : ℕ => if l ∣ n then (n : ℝ) ^ (-a) else 0) = S.indicator f := by
    funext n
    simp [S,Set.indicator_apply,f]
  rw [hi]
  exact (hs.indicator S).hasSum

private theorem multiple_pair_mass {σ : ℝ} (hσ : 1 / 2 < σ) (y : ℝ) {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) :
    HasSum (fun m : ℕ => (if d ∣ m then mellinRealCoeff σ y d else 0) *
      (if e ∣ m then mellinRealCoeff σ y e else 0) * (m : ℝ) ^ (-(2 * σ)))
      (poleZeta σ * (poleCoeff σ y d * poleCoeff σ y e * (Nat.gcd d e : ℝ) ^ (2 * σ))) := by
  have ha : 1 < 2 * σ := by linarith only [hσ]
  have hg : 0 < (Nat.gcd d e : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hd)
  have hl : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hm : (Nat.lcm d e : ℝ) = (d : ℝ) * e / (Nat.gcd d e : ℝ) := by
    rw [eq_div_iff hg.ne',mul_comm]
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hpow : (Nat.lcm d e : ℝ) ^ (-(2 * σ)) =
      (d : ℝ) ^ (-(2 * σ)) * (e : ℝ) ^ (-(2 * σ)) * (Nat.gcd d e : ℝ) ^ (2 * σ) := by
    rw [hm,Real.div_rpow (by positivity) hg.le,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Real.rpow_neg hg.le,div_inv_eq_mul]
  have hz : poleZeta σ = diagonalZeta (2 * σ) := by
    rw [poleZeta, ← diagonalZeta_eq_riemannZeta ha,Complex.ofReal_re]
  have h := (multiples_mass ha hl).mul_left (mellinRealCoeff σ y d * mellinRealCoeff σ y e)
  rw [hpow] at h
  convert h using 1 <;> try rfl
  · funext m
    by_cases h₁ : d ∣ m <;> by_cases h₂ : e ∣ m <;> simp [Nat.lcm_dvd_iff,h₁,h₂]
  · unfold poleCoeff
    rw [hz]
    ring

theorem productSquare_hasSum {σ : ℝ} (hσ : 1 / 2 < σ) (y : ℝ) (N : ℕ) :
    HasSum (productSquare σ y N) (firstPoleFactor σ y N) := by
  let S := Finset.Icc 1 N
  let f (d e m : ℕ) := (if d ∣ m then mellinRealCoeff σ y d else 0) *
    (if e ∣ m then mellinRealCoeff σ y e else 0) * (m : ℝ) ^ (-(2 * σ))
  let g (d e : ℕ) := poleZeta σ *
    (poleCoeff σ y d * poleCoeff σ y e * (Nat.gcd d e : ℝ) ^ (2 * σ))
  have h (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) : HasSum (f d e) (g d e) :=
    multiple_pair_mass hσ y (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
  have hsum : HasSum (fun m => ∑ d ∈ S, ∑ e ∈ S, f d e m) (∑ d ∈ S, ∑ e ∈ S, g d e) :=
    hasSum_sum (fun d hd => hasSum_sum (h d hd))
  convert hsum using 1
  · funext m
    unfold productSquare productDivisorCoeff
    rw [sq,Finset.sum_mul,Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rfl
  · unfold firstPoleFactor gcdForm
    simp_rw [Finset.mul_sum]
    rfl

def centeredProductCoeff (σ y : ℝ) (N n : ℕ) : ℂ :=
  if n = 1 then 0 else
    ((productDivisorCoeff σ y N n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)

theorem centeredProductCoeff_hasSum {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ => ‖centeredProductCoeff σ y N n‖ ^ 2) (firstPoleFactor σ y N - 1) := by
  have hc : productDivisorCoeff σ y N 1 = 1 := by
    simp [productDivisorCoeff, Nat.dvd_one, mellinRealCoeff,hN,(weight_re_pos_of_pos hσ hy).ne']
  have h : HasSum (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) 1 := by
    exact hasSum_ite_eq (1 : ℕ) (1 : ℝ)
  convert (productSquare_hasSum hσ y N).sub h using 1 <;> try rfl
  funext n
  by_cases hn : n = 1
  · subst n
    simp [centeredProductCoeff,productSquare,hc]
  · simp only [centeredProductCoeff,if_neg hn, sub_zero,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_pow,productSquare]
    rw [show -(2 * σ) = -σ * 2 by ring,
      Real.rpow_mul (Nat.cast_nonneg _) (-σ),Real.rpow_two]

def productHead (σ y : ℝ) (N X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, centeredProductCoeff σ y N n *
    exp (I * t * (-Real.log n))

theorem productHead_bound {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N X : ℕ} (hN : 1 ≤ N) (hX : 0 < X) {T : ℝ} (ht : 0 < T) :
    (∫ t in T / 2..T, ‖productHead σ y N X t‖ ^ 2) ≤
      (12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)) * (T / 2 + X) *
        (firstPoleFactor σ y N - 1) := by
  have h := dirichlet_polynomial_second_moment_window_le X (centeredProductCoeff σ y N)
    (show T / 2 ≤ T by linarith) hX
  rw [show T - T / 2 = T / 2 by ring] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := centeredProductCoeff_hasSum hσ hy hN
  exact (hc.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hc.tsum_eq

def movingHead (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  productHead (movingSigma T k) (movingScale T k) (movingLength T k) ⌊T⌋₊ t

theorem moving_head_bound {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      (∫ t in T / 2..T, ‖movingHead T k t‖ ^ 2) ≤ C * T * Real.exp (-2 * (k : ℝ)) := by
  let D := 12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨3 * D * (4 * Real.exp 2 + 4),by positivity,?_⟩
  filter_upwards [movingLength_bounds hB, moving_firstPole_bound hB, eventually_gt_atTop (1 : ℝ)]
    with T hlen hp ht
  intro k hk hb
  obtain ⟨hy,hN,_,_⟩ := hlen k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hy0 : 0 < movingScale T k := by linarith only [hy]
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have h := productHead_bound hσ hy0 hN (Nat.floor_pos.mpr ht.le) ht0
  have hF := sub_nonneg.mpr (firstPoleFactor_lower hσ hy0 hN)
  have hle : T / 2 + (⌊T⌋₊ : ℝ) ≤ 3 * (T / 2) := by linarith only [Nat.floor_le ht0.le]
  have hmain := hp k hk hb
  unfold movingFirstPole at hmain
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hD.le) hF).trans
  linarith only [mul_le_mul_of_nonneg_left hmain hD.le]

end RiemannResearch.Analysis.ConreyBaluyot
