/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedColumn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr

/-!
# Simultaneous height and prime scales in the tilted ensemble

Section 4 of THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md.
The estimate is uniform in all real deletion heights and all real
cutoffs at least X^4. No simplicity or correlation assumption is used.
-/
noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate

/-- Absorb the entire polylogarithm in the spare quarter power of T+3. -/
private theorem quarter_power (n : ℕ) {A ε : ℝ} (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T →
      A * (Real.log (T+3))^n * (X:ℝ)^3 < ε*T := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ)
    (by norm_num : (0:ℝ) < 1/4)).bound (show 0 < ε/(3*A) by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (9:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B)] with X hx hb
  intro T ht
  have hx' : 9 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxt : (X:ℝ) ≤ T := by
    refine le_trans ?_ ht
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : 1 ≤ (X:ℝ)) (by decide : (1:ℕ) ≤ 4)
  have ht' : 0 < T := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ T+3 by linarith)
  have hq : (X:ℝ)^3 ≤ (T+3)^(3/4:ℝ) := by
    calc
      (X:ℝ)^3 = ((X:ℝ)^4)^(3/4:ℝ) := by
        rw [← Real.rpow_natCast_mul (show 0 ≤ (X:ℝ) by positivity) 4 (3/4:ℝ),
          show (↑(4:ℕ):ℝ) * (3/4) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hl : (Real.log (T+3))^n ≤ ε/(3*A) * (T+3)^(1/4:ℝ) := by
    have hm := hB (T+3) (le_trans (show B ≤ (X:ℝ) from hb) (by linarith))
    simp only [Real.rpow_natCast] at hm
    simpa only [Real.norm_of_nonneg (pow_nonneg hlog n),
      Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ T+3 by positivity) (1/4:ℝ))] using hm
  calc
    _ ≤ A * (ε/(3*A) * (T+3)^(1/4:ℝ)) * (T+3)^(3/4:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl ha.le) hq (by positivity) (by positivity)
    _ = ε/3 * (T+3) := by
      rw [mul_assoc A, mul_assoc (ε/(3*A)), ← Real.rpow_add (show 0 < T+3 by positivity),
        show (1:ℝ)/4+3/4 = 1 by norm_num, Real.rpow_one]
      field_simp <;> ring
    _ < ε*T := by nlinarith [mul_pos he (show 0 < 2*T-3 by linarith)]

/-- Uniform column decay, with arbitrary fixed polynomial log weight. -/
theorem columnBudget_small {C A ε : ℝ} (hc : 0 < C) (ha : 0 < A)
    (j : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T →
      A * (Real.log (T+3))^j * columnBudget C (3*X) T (Real.log X) < ε := by
  let K := 2*Real.pi*(2*C+1)
  have hk : 0 < K := by unfold K; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (9:ℕ), hl.eventually (eventually_ge_atTop 1),
    quarter_power (j+2) (show 0 < A*K*36 by positivity) he] with X hx hL hq
  intro T ht
  change 1 ≤ Real.log X at hL
  have hx' : 9 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxt : (X:ℝ) ≤ T := by
    refine le_trans ?_ ht
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : 1 ≤ (X:ℝ)) (by decide : (1:ℕ) ≤ 4)
  have ht' : 9 ≤ T := hx'.trans hxt
  have hp : 0 < T := by linarith
  have hL' := zero_lt_one.trans_le hL
  let t := Real.log (T+3)
  have htlog : 1 ≤ t := hL.trans (Real.log_le_log (by positivity) (by linarith))
  have htpos := zero_lt_one.trans_le htlog
  have hsum : (3*(X:ℝ))^3 + (3*(X:ℝ))^2*t^2 ≤ 36*t^2*(X:ℝ)^3 := by
    have hx23 : (X:ℝ)^2 ≤ (X:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    have ht2 : 1 ≤ t^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ (X:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hx23 (sq_nonneg t)]
  have hb := budget_polynomial hc (show 1 ≤ 3*(X:ℝ) by linarith) ht' hL'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*t^j by positivity)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ (mul_pos hp hL')]
  calc
    _ ≤ A*t^j * (K * (36*t^2*(X:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hk.le) (by positivity)
    _ = A*K*36 * t^(j+2) * (X:ℝ)^3 := by rw [pow_add]; ring
    _ < ε*T := hq T ht
    _ ≤ ε*(T * Real.log X) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le hL) he.le

/-- Simultaneous weighted mark recovery in the quantifier order of §4. -/
theorem simultaneous_signal_RH (rh : RiemannHypothesis) (D : Finset ℕ)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T → ∀ y : ℝ,
      (1+Real.log T)^k * |signal D X T y - rate D X| < ε := by
  obtain ⟨C,hc,h⟩ := signal_budget_RH rh
  let A : ℝ := 2^k * ((D.card:ℝ)+1) * 2^(D.card-1)
  have ha : 0 < A := by unfold A; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (9:ℕ), eventually_ge_atTop (D.sup id),
    hl.eventually (eventually_ge_atTop 1),
    columnBudget_small hc (show (0:ℝ) < 1 by norm_num) 0 (show (0:ℝ) < 1 by norm_num),
    columnBudget_small hc ha (k+D.card) he] with X hx hd hL hb hq
  intro T ht y
  change 1 ≤ Real.log X at hL
  have hx' : 9 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxt : (X:ℝ) ≤ T := by
    refine le_trans ?_ ht
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : 1 ≤ (X:ℝ)) (by decide : (1:ℕ) ≤ 4)
  have ht' : 9 ≤ T := hx'.trans hxt
  have hp : 0 < T := by linarith
  have hL' := zero_lt_one.trans_le hL
  have hd' : ∀ d ∈ D, d-1 ≤ X := by
    intro d hm
    have hdx : d ≤ X := (Finset.le_sup (f := id) hm).trans hd
    omega
  let t := Real.log (T+3)
  have hlx : Real.log X ≤ t := Real.log_le_log (by positivity) (by linarith)
  have hlt : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have htlog : 1 ≤ t := hL.trans hlx
  have htpos := zero_lt_one.trans_le htlog
  have h2 : 1 + Real.log T ≤ 2*t := by
    have hm : Real.log T ≤ t := Real.log_le_log hp (by linarith)
    linarith
  let δ := columnBudget C (3*X) T (Real.log X)
  have hd0 : 0 ≤ δ := by
    have hp' : 0 ≤ Real.log (T+3) := htpos.le
    unfold δ columnBudget
    positivity
  have hd1 : δ < 1 := by simpa only [pow_zero, one_mul] using hb T ht
  have hd2 : 1 + δ ≤ 2 := by linarith
  have hmark := h D X T y (by omega) ht' hd'
  calc
    _ ≤ (1+Real.log T)^k * ((Real.log X)^D.card *
        ((D.card:ℝ)*δ*(1+δ)^(D.card-1))) :=
      mul_le_mul_of_nonneg_left hmark (by positivity)
    _ ≤ (2*t)^k * (t^D.card * (((D.card:ℝ)+1)*δ*2^(D.card-1))) := by
      have hcard : (D.card:ℝ) ≤ (D.card:ℝ)+1 := by linarith
      gcongr
    _ = A * t^(k+D.card) * δ := by unfold A; rw [pow_add, mul_pow]; ring
    _ < ε := hq T ht

/-- Preserve the factor log X in the denominator. This gives an absolute
error below half a pair, uniformly on the original fourth-power scale. -/
theorem one_pair_signal_RH (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T → ∀ z : ℝ,
      |signal twin X T z - rate twin X| < (Real.log X)^2 / (2 * X) := by
  obtain ⟨C,hc,h⟩ := signal_budget_RH rh
  let A := 2*Real.pi*(2*C+1)
  have ha : 0 < A := by unfold A; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (9:ℕ),hl.eventually (eventually_gt_atTop (288*A)),
    quarter_power 2 (A := 1) (ε := 1) zero_lt_one zero_lt_one,
    columnBudget_small hc zero_lt_one 0 zero_lt_one] with X hx hL hq hb
  intro T ht z
  change 288*A < Real.log X at hL
  have hx' : 9 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxp : 0 < (X:ℝ) := by linarith
  have hlog : 0 < Real.log X := by linarith
  have hxt : (X:ℝ) ≤ T := by
    refine le_trans ?_ ht
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : 1 ≤ (X:ℝ)) (by decide : (1:ℕ) ≤ 4)
  have htp : 0 < T := hxp.trans_le hxt
  let δ := columnBudget C (3*X) T (Real.log X)
  have hd0 : 0 ≤ δ := by
    have hlt : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
    unfold δ columnBudget
    positivity
  have hd1 : δ < 1 := by simpa only [pow_zero,one_mul] using hb T ht
  have hq' := hq T ht
  rw [one_mul, one_mul] at hq'
  have hd : (X:ℝ) * δ < 1/8 := by
    have hu := budget_polynomial hc (show 1 ≤ 3*(X:ℝ) by linarith)
      (show 9 ≤ T by linarith) hlog
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hxp.le) ?_
    rw [← mul_div_assoc, div_lt_iff₀ (mul_pos htp hlog)]
    change (X:ℝ) * (A * ((3*(X:ℝ))^3 + (3*(X:ℝ))^2 * (Real.log (T+3))^2)) <
      1/8 * (T * Real.log X)
    linarith only [mul_le_mul_of_nonneg_left ht ha.le,
      mul_lt_mul_of_pos_left hq' ha, mul_lt_mul_of_pos_left hL htp]
  have hu := h twin X T z (by omega) (by linarith) (by
    intro d hh
    simp [twin] at hh
    omega)
  have hc2 : twin.card = 2 := by simp [twin]
  simp only [hc2, Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one] at hu
  refine lt_of_le_of_lt hu ?_
  rw [show (Real.log X)^2 / (2*X) = (Real.log X)^2 * (1 / ((X:ℝ)*2)) by ring]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  change 2 * δ * (1+δ) < 1 / ((X:ℝ) * 2)
  rw [lt_div_iff₀ (by positivity)]
  have hle := mul_le_mul_of_nonneg_left (show 1+δ ≤ 2 by linarith) (mul_nonneg hxp.le hd0)
  linarith only [hle,hd]

/-- The ordered fixed-block bounds have strictly increasing integer thresholds
(PO-01, paper-258). This lemma makes no assertion about an arithmetic rate. -/
theorem diagonal_thresholds (G C : ℕ → ℝ)
    (hG : Filter.Tendsto G Filter.atTop Filter.atTop) :
    ∃ H : ℕ → ℕ, StrictMono H ∧
      ∀ m t : ℕ, H m ≤ t → ((m : ℝ) + 1) * (C m)^2 ≤ G t := by
  classical
  have hb (m : ℕ) : ∃ L : ℕ, ∀ t ≥ L, ((m : ℝ) + 1) * (C m)^2 ≤ G t :=
    Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 hG) _)
  choose L hL using hb
  let H : ℕ → ℕ := Nat.rec (L 0) (fun m prev => max (L (m+1)) (prev+1))
  have hm : StrictMono H := by
    apply strictMono_nat_of_lt_succ
    intro m
    change H m < max (L (m+1)) (H m + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have ht : ∀ m t : ℕ, H m ≤ t → ((m : ℝ)+1)*(C m)^2 ≤ G t := by
    intro m t hmt
    have hLH : L m ≤ H m := by
      cases m with
      | zero => exact le_rfl
      | succ n => exact le_max_left _ _
    exact hL m t (le_trans hLH hmt)
  exact ⟨H, hm, ht⟩

/--
info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.diagonal_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_thresholds

end RiemannResearch.Analysis.TiltedPrimeOrdinate
