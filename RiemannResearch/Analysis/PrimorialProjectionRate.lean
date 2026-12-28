/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The uniform shift-two residual approximation

Source: user-provided statement “The shift-two residual and its sign”, and the
finite decomposition in PrimorialProjection.lean. The constants below precede
the choice of the modulus. The sinc-squared statement retains the one-row
estimate in the question. For the smooth band that input is a theorem.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction Asymptotics
namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer TwinPrimorialResidual TwinCRT RiemannResearch.NumberTheory.GRHProgressions

private theorem quarter {X q : ℕ} [NeZero q] (hX : 6 ≤ X) (hq : q ^ 4 ≤ X) :
    2*q ≤ X ∧ (q:ℝ)^2 ≤ Real.sqrt X ∧ (q:ℝ) ≤ Real.sqrt X := by
  have h1 : 1 ≤ q := NeZero.pos q
  have h2 : q^2 ≤ X := (pow_le_pow_right₀ h1 (by decide : 2 ≤ (4:ℕ))).trans hq
  have h4 : (q:ℝ)^2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul]
    exact_mod_cast hq)
  refine ⟨?_, h4, Real.le_sqrt_of_sq_le (by exact_mod_cast h2)⟩
  by_cases h : 2 ≤ q
  · exact (Nat.mul_le_mul_right q h).trans (by simpa [pow_two] using h2)
  · omega

private theorem period_le (q : ℕ) [NeZero q] : period q ≤ (q:ℝ) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [period, div_le_iff₀ hq]
  calc
    _ ≤ ∑ a : ZMod q, profile q a * (q:ℝ) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (profile_bounds q (a+2)).2
        (profile_bounds q a).1
    _ = _ := by rw [← sum_mul, profile_mass]

/-- The largest permitted modulus still gives a vanishing error. -/
theorem uniform_decay (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ^ 4 ≤ X →
      (q:ℝ) * envelope k X < ε := by
  have ht := (tendsto_order.1 (envelope_zero (2*k))).2 (ε^2) (by positivity)
  filter_upwards [eventually_ge_atTop (6:ℕ),ht] with X hX hx
  intro q inst hq
  have h2 := (quarter hX hq).2.1
  have aux : ((q:ℝ) * envelope k X)^2 ≤ envelope (2*k) X := by
    calc
      _ = (q:ℝ)^2 * (Real.log X)^(2*k) / X := by
        have hn : (X:ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
        rw [mul_pow, envelope, div_pow, mul_pow, Real.sq_sqrt (by positivity),
          show 2*k = k*2 by omega, pow_mul]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (by rw [show 2*k = k*2 by omega, pow_mul]; positivity)) (by positivity)
  nlinarith only [aux.trans_lt hx, hε]

private theorem mean_budget {X q k : ℕ} [NeZero q] {C : ℝ} (hc : 0 < C)
    (hk : 2 ≤ k) (hX : 6 ≤ X) (hl : 1 ≤ Real.log X) (hq : q ^ 4 ≤ X) :
    0 ≤ progressionBudget C X q ∧
    meanError X q (progressionBudget C X q) ≤
        (72*C+8) * ((q:ℝ)*envelope k X) := by
  have hx : (6:ℝ) ≤ X := by exact_mod_cast hX
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hqx : (q:ℝ) ≤ X := by exact_mod_cast (show q ≤ X by have := (quarter hX hq).1; omega)
  have ht : 1 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hxp : (0:ℝ) < X := by linarith
  have hqp : (0:ℝ) < q := by linarith
  have hbig : (3:ℝ)*X ≤ 6*(q:ℝ)*X := by gcongr; linarith
  have hj : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hlt := Real.log_le_log (by positivity) hbig
  have hu : Real.log (6*(q:ℝ)*X) ≤ 3 * Real.log X := by
    have hi : 6*(q:ℝ)*X ≤ (X:ℝ)^3 := by rw [pow_succ, sq]; gcongr
    have hi' := Real.log_le_log (by positivity) hi
    rw [Real.log_pow] at hi'
    norm_num at hi'
    exact hi'
  have hl2 : Real.log (6*(q:ℝ)*X)^2 ≤ 9 * Real.log X ^ k := by
    calc
      _ ≤ (3 * Real.log X)^2 := pow_le_pow_left₀ (hj.trans hlt) hu _
      _ = 9 * Real.log X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk) (by norm_num)
  have hlk : Real.log X ≤ Real.log X ^ k := by
    simpa using (pow_le_pow_right₀ hl (show 1 ≤ k by omega))
  have hr : Real.log X ^ k ≤ Real.sqrt X * Real.log X ^ k :=
    le_mul_of_one_le_left (by linarith) ht
  have hs : (q:ℝ) ≤ Real.sqrt X * Real.log X ^ k :=
    (quarter hX hq).2.2.trans (le_mul_of_one_le_right (by positivity) (hl.trans hlk))
  have hm : progressionBudget C X q + (q:ℝ) ≤
      (36*C+4) * (Real.sqrt X * Real.log X ^ k) := by
    unfold progressionBudget
    linarith only [mul_le_mul_of_nonneg_left hl2
      (show 0 ≤ 4*C*Real.sqrt X by positivity), hs, hlt, hu, hlk, hr]
  refine ⟨by unfold progressionBudget; positivity, ?_⟩
  unfold meanError envelope
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*(q:ℝ) by positivity)) (show 0 ≤ (X:ℝ) by positivity)).trans
      (le_of_eq (by ring))

/-- Separate row errors allow the two observations to have different approximations.
Only their values on the common block enter the projection. -/
def ShiftRows (k : ℕ) (b c : ℕ → ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop,
    Close X (complement (b X)) left (A * envelope k X) ∧
    Close X (complement (c X)) right (A * envelope k X)

/-- Quantitative big-O with both the constant and the cutoff uniform in q. -/
def UniformResidual (k : ℕ) (b c : ℕ → ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ^ 4 ≤ X →
    |residual X q (b X) (c X) - (W X - period q)| ≤
      K * ((q:ℝ) * envelope k X)

/-- Projection estimate on all moduli up to the fourth root. The progression
bounds, smallness and proper-power error are discharged here. -/
theorem uniform_residual_of_GRH (grh : Goldbach.GRH) {k : ℕ} (hk : 2 ≤ k)
    {b c : ℕ → ℕ → ℝ} (rows : ShiftRows k b c) : UniformResidual k b c := by
  obtain ⟨A,hA,hrows⟩ := rows
  obtain ⟨C,hC,hap⟩ := both_AP_of_GRH grh
  obtain ⟨D,hD,hleak⟩ := leakage_bound
  have hpos : 0 < A + (72*C+8) := by positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨12*A + 5*(72*C+8) + 1 + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (6:ℕ), ht.eventually (eventually_ge_atTop (1:ℝ)),
    uniform_decay k (show 0 < 1/(A+(72*C+8)) by positivity), hrows] with X hX hl hs hr
  intro q inst hq
  change 1 ≤ Real.log X at hl
  have hx : 0 < X := by omega
  have hlk : Real.log X ≤ Real.log X ^ k := by
    simpa using (pow_le_pow_right₀ hl (show 1 ≤ k by omega))
  have he : 0 ≤ envelope k X := by
    have : 0 ≤ Real.log X := by linarith
    unfold envelope
    positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hen := le_mul_of_one_le_left he hq1
  have ha := mul_le_mul_of_nonneg_left hen hA
  obtain ⟨hG,hmean⟩ := mean_budget hC hk hX hl hq
  have hsmall : A * envelope k X + meanError X q (progressionBudget C X q) ≤ 1 := by
    have ht' := (lt_div_iff₀ hpos).mp (hs q hq)
    linarith only [ht', hmean, ha]
  obtain ⟨hqX,_,hqs⟩ := quarter hX hq
  have hqx : q ≤ X := by omega
  obtain ⟨h₀,h₂⟩ := hap X q (by omega)
  have hleft : Close X (P X q left) (model₀ q) (meanError X q (progressionBudget C X q)) := by
    intro n hn
    simpa only [add_zero, model₀] using of_AP X q hG hqX h₀ n hn
  have hres := estimate X q hx (mul_nonneg hA he)
    (show 0 ≤ meanError X q (progressionBudget C X q) by unfold meanError; positivity)
    hsmall hr.1 hr.2 hleft (show Close X (P X q right) (model₂ q) _ from of_AP X q hG hqX h₂)
    (fun n => (profile_bounds q n).1) (fun n => (profile_bounds q ((n : ZMod q)+2)).1)
    (by simpa only [add_zero, model₀] using profile_block X q 0 hqx)
    (profile_block X q 2 hqx) (period_error X q hx)
  have hp : (q:ℝ) * period q / X ≤ (q:ℝ) * envelope k X := by
    rw [envelope, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (((period_le q).trans hqs).trans
      (le_mul_of_one_le_right (by positivity) (hl.trans hlk))) (by positivity)
  obtain ⟨hln,hlb⟩ := hleak X (by omega)
  have hd : |leakage X / X| ≤ D * ((q:ℝ)*envelope k X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hen hD.le)
    rw [abs_of_nonneg (div_nonneg hln (by positivity)), envelope, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hlb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlk (Real.sqrt_nonneg _)) hD.le)) (by positivity)
  refine hres.trans ?_
  linarith only [ha,hmean,hp,hd]

/-- Turn the common row estimate on (X,2X+2] into the two shifted rows. -/
theorem shiftRows_of_rowError {b : ℕ → ℕ → ℝ} {k : ℕ}
    (h : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, RowError X (b X) (A * envelope k X)) :
    ShiftRows k b (fun X n => b X (n+2)) := by
  obtain ⟨A,hA,hb⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [hb] with X hX
  have hc (i : ℕ) (hi : X < i) (hj : i ≤ 2 * X + 2) :
      |1 - b X i - Λ i| ≤ A * envelope k X := by
    rw [show 1 - b X i - Λ i = -(b X i - (1 - Λ i)) by ring, abs_neg]
    exact hX i hi hj
  constructor
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact hc n hl (by omega)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact hc (n+2) (by omega) (by omega)

/-- Original FMZ sinc-squared row, under the stated uniform FMZ assumption. -/
theorem sinc_uniform_of_GRH (grh : Goldbach.GRH)
    (fmz : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, RowError X (sincRow X) (A * envelope 3 X)) :
    UniformResidual 3 sincRow (fun X n => sincRow X (n+2)) :=
  uniform_residual_of_GRH grh (by decide) (shiftRows_of_rowError fmz)

/-- The smooth band needs only Dirichlet GRH and saves one logarithm. -/
theorem band_uniform_of_GRH (grh : Goldbach.GRH) :
    UniformResidual 2 band (fun X n => band X (n+2)) := by
  refine uniform_residual_of_GRH grh (by decide) (shiftRows_of_rowError ?_)
  obtain ⟨A,hA,hb⟩ := band_error
  refine ⟨A,hA,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),ht.eventually (eventually_ge_atTop (1:ℝ))]
    with X hX hl
  change 1 ≤ Real.log X at hl
  have hs : 1 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le
    (by norm_num; exact_mod_cast (show 1 ≤ X by omega))
  have he : 1 ≤ Real.sqrt X * Real.log X ^ 2 := one_le_mul_of_one_le_of_one_le hs
    (one_le_pow₀ hl)
  intro n hn hu
  refine (hb X hX n hn hu).trans ?_
  rw [envelope, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hA he) (by positivity)

/-- Use the Euler factors of the actual wheel, including the factor at two. -/
theorem UniformResidual.wheel_rate {k : ℕ} {b c : ℕ → ℕ → ℝ}
    (h : UniformResidual k b c) (s : ℕ → Finset OddPrime)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (s X) ^ 4 ≤ X) :
    (fun X => residual X (wheel (s X)) (b X) (c X) -
      (W X - 2 * ∏ p ∈ s X, oddFactor p)) =O[atTop]
      (fun X => (wheel (s X) : ℝ) * (Real.log X)^k / Real.sqrt X) := by
  obtain ⟨K,hK,hb⟩ := h
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hb,hq,eventually_gt_atTop (0:ℕ)] with X hx hqX hp
  have heq : (wheel (s X) : ℝ) * (Real.log X)^k / Real.sqrt X =
      (wheel (s X) : ℝ) * envelope k X := by
    rw [mul_div_assoc, envelope]
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_right_comm (Real.sqrt X), Real.mul_self_sqrt (by positivity), mul_comm]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,heq,← wheel_period]
  exact (hx _ hqX).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)

/-- All finite odd prime sets tending to the full set are allowed. -/
theorem UniformResidual.limit {k : ℕ} {b c : ℕ → ℕ → ℝ}
    (h : UniformResidual k b c) {s : ℕ → Finset OddPrime}
    (hs : Tendsto s atTop atTop) (hq : ∀ᶠ X : ℕ in atTop, wheel (s X) ^ 4 ≤ X) :
    Tendsto (fun X => residual X (wheel (s X)) (b X) (c X) + S - W X)
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := h
  have hp : Tendsto (fun X => period (wheel (s X))) atTop (𝓝 S) := wheel_limit.comp hs
  have h₁ : Tendsto (fun X => residual X (wheel (s X)) (b X) (c X) -
      (W X - period (wheel (s X)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < K+1 := by positivity
    filter_upwards [hb, hq, uniform_decay k (show 0 < ε/(K+1) by positivity),
      eventually_ge_atTop (1:ℕ)] with X hX hqX ht hX1
    rw [Real.dist_eq, sub_zero]
    have hv := hX _ hqX
    have hm := (lt_div_iff₀ hpos).mp (ht _ hqX)
    have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX1)
    have he : 0 ≤ (wheel (s X) : ℝ) * envelope k X := by unfold envelope; positivity
    linarith only [hv,hm,he]
  have hc : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
  have hh := h₁.add (hc.sub hp)
  rw [sub_self, add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun X => by dsimp; ring)

/-- The actual primorial cutoff. The factor at two is already in 'wheel'. -/
def primesThrough (y : ℕ) : Finset OddPrime :=
  (range (y + 1)).subtype (fun p => p.Prime ∧ 2 < p)

theorem primesThrough_tendsto : Tendsto primesThrough atTop atTop := by
  apply tendsto_atTop.2
  intro s
  obtain ⟨m, hm⟩ := (s.image (fun p : OddPrime => p.val)).exists_nat_subset_range
  filter_upwards [eventually_ge_atTop m] with y hy
  intro p hp
  have hv : p.val < m := mem_range.mp (hm (mem_image_of_mem _ hp))
  exact mem_subtype.mpr (mem_range.mpr (show p.val < y + 1 by omega))

private theorem W_nonneg (X : ℕ) : 0 ≤ W X := by
  unfold W LogarithmicPrimePairs.primeOnlyBlock
  refine div_nonneg (sum_nonneg fun n _ => ?_) (by positivity)
  split
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

/-- The lower limit in epsilon form and the strict fixed-margin equivalence.
This does not assert a strictly positive margin. -/
theorem UniformResidual.sign {k : ℕ} {b c : ℕ → ℕ → ℝ}
    (h : UniformResidual k b c) {y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (primesThrough (y X)) ^ 4 ≤ X) :
    let R := fun X => residual X (wheel (primesThrough (y X))) (b X) (c X)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, -S - ε ≤ R X) ∧
      (OftenAbove R (-S) ↔ OftenAbove W 0) := by
  intro R
  have ht : Tendsto (fun X => R X + S - W X) atTop (𝓝 0) :=
    h.limit (primesThrough_tendsto.comp hy) hq
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X in atTop, |R X + S - W X| ≤ ε := by
    filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with X hX
    simpa only [Real.dist_eq, sub_zero] using hX.le
  refine ⟨?_, TwinPrimorialResidual.strict_iff W R S (fun ε hε => eventually_atTop.mp (he ε hε))⟩
  intro ε hε
  filter_upwards [he ε hε] with X hX
  linarith only [(abs_le.mp hX).1, W_nonneg X]

/-- The original shift-two approximation at the moving primorial. The only
analytic inputs are Dirichlet GRH and the stated pointwise FMZ estimate.
The lower floor and strict-margin equivalence are conclusions. -/
theorem fmz_primorial_of_GRH (grh : Goldbach.GRH)
    (fmz : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, RowError X (sincRow X) (A * envelope 3 X))
    {y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (primesThrough (y X)) ^ 4 ≤ X) :
    let q := fun X => wheel (primesThrough (y X))
    let R := fun X => residual X (q X) (sincRow X) (fun n => sincRow X (n+2))
    ((fun X => R X - (W X - 2 * ∏ p ∈ primesThrough (y X), oddFactor p)) =O[atTop]
      (fun X => (q X : ℝ) * Real.log X ^ 3 / Real.sqrt X)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, -S - ε ≤ R X) ∧
      (OftenAbove R (-S) ↔ OftenAbove W 0) := by
  have h := sinc_uniform_of_GRH grh fmz
  exact ⟨h.wheel_rate (fun X => primesThrough (y X)) hq, h.sign hy hq⟩

#print axioms fmz_primorial_of_GRH
#print axioms uniform_residual_of_GRH
#print axioms sinc_uniform_of_GRH
#print axioms band_uniform_of_GRH
#print axioms UniformResidual.wheel_rate
#print axioms UniformResidual.sign

end RiemannResearch.Analysis.PrimorialProjection
