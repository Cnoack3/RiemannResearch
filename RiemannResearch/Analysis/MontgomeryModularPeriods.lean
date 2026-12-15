import RiemannResearch.Analysis.MontgomeryModularAverage
import RiemannResearch.Analysis.MontgomeryModularComparison
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryModularMoments
import RiemannResearch.Analysis.MontgomerySampledModularTrace
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Prescribed modular periods down to linear growth

Source: user-provided moment argument extending the cubic period in
`MontgomeryModularAverage`. The positive-gap convention is that of GLSS,
arXiv:2503.15449, Section 4. The readout estimates here are unconditional.
The integrated comparison for the actual ordinates remains open.

The scale is fixed before taking height to infinity. In particular, choosing
an order separately at each scale needs no uniform dependence of the height
threshold on the order. The diagonal is selected from readout errors alone.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap

def powerPeriod (ε : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ) ^ (1+ε)⌉₊

theorem le_powerPeriod {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 ≤ ε) :
    n ≤ powerPeriod ε n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ = (n:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (n:ℝ) ^ (1+ε) := Real.rpow_le_rpow_of_exponent_le hn' (le_add_of_nonneg_right he)
    _ ≤ _ := Nat.le_ceil _

/-- Before integration the one-sided error is bounded by
C n^(1−εk). The displayed form separates out the critical factor n⁻².
The constant and height threshold work for all scales and all larger periods. -/
theorem rotatedMean_power_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n →
      ∀ ε : ℝ, 0 ≤ ε → ∀ m : ℕ, powerPeriod ε n ≤ m →
      ∀ q : ℝ, 0 < q → q ≤ n → rotatedMean T q (periodAngle m) ≤
        contrastMean T q + C / (n:ℝ) ^ (ε * (k : ℝ) - 3) / (n:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := rotatedMean_period_bound k hk
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hr
  intro n hn ε he m hm q hq hu
  have hn0 : (0:ℝ) < n := by positivity
  have hm0 := hn.trans_le ((le_powerPeriod hn he).trans hm)
  have hm' : (n:ℝ) ^ (1+ε) ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hz : 0 < (n:ℝ) ^ (ε * (k : ℝ) - 3) := Real.rpow_pos_of_pos hn0 _
  have hd : (n:ℝ) ^ (ε * (k : ℝ) - 3) * ((n:ℝ)^2 * (n:ℝ)^(k+1)) ≤ (m:ℝ)^k := by
    calc
      _ = (n:ℝ) ^ ((1+ε) * (k : ℝ)) := by
        rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hn0]
        push_cast
        ring_nf
      _ = ((n:ℝ) ^ (1+ε)) ^ k := Real.rpow_mul_natCast hn0.le _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn0 _).le hm' k
  refine (hr n m hn hm0 q hq hu).trans (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq ?_
  field_simp

/-- The error allowance η/n² integrates to η/n. The requirement εk > 3
is sufficient at any fixed order p = k+1. -/
theorem rotatedMean_power_small {k : ℕ} (hk : 2 ≤ k) {ε η : ℝ}
    (he : 0 < ε) (hp : 3 < ε * (k : ℝ)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, powerPeriod ε n ≤ m →
      ∀ q : ℝ, 0 < q → q ≤ n → rotatedMean T q (periodAngle m) ≤
        contrastMean T q + η / (n:ℝ)^2 := by
  obtain ⟨C,_,h⟩ := rotatedMean_power_bound k hk
  have hz : Tendsto (fun n : ℕ => C / (n:ℝ) ^ (ε * (k : ℝ) - 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ),hz.eventually_le_const hη] with n hn hsmall
  filter_upwards [h] with T hr
  intro m hm q hq hu
  exact (hr n hn ε he.le m hm q hq hu).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hsmall (sq_nonneg _)))

/-- An arbitrary schedule above a fixed superlinear power also works.
No monotonicity in the period of the statistic itself is used. -/
theorem PositiveGapPCC.prescribed_power (h : PositiveGapPCC) {ε : ℝ} (he : 0 < ε)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, powerPeriod ε n ≤ m n) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, periodIntegral T (m n) n ≤ 1 / (n:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (3/ε))
  have hk₂ : 2 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hp : 3 < ε * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
  apply h.prescribed_of_error (m := m)
  filter_upwards [hm,rotatedMean_power_small hk₂ he hp (by norm_num : (0:ℝ) < 1/2)]
    with n hn hs
  filter_upwards [hs] with T hr
  intro q hq hu
  simpa only [div_right_comm (1:ℝ) 2 ((n:ℝ)^2)] using hr (m n) hn q hq hu

theorem positiveGapPCC_iff_powerPeriod {ε : ℝ} (he : 0 < ε) :
    PositiveGapPCC ↔ PeriodUpperAlong (powerPeriod ε) := by
  constructor
  · intro h
    exact (h.prescribed_power he (m := powerPeriod ε)
      (Eventually.of_forall fun _ => le_rfl)).frequently
  · intro h
    apply AveragedPeriodUpper.pcc
    apply h.averaged
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact le_powerPeriod hn he.le

theorem modularResidual_iff_powerPeriod {ε : ℝ} (he : 0 < ε) :
    ModularResidual ↔ PeriodUpperAlong (powerPeriod ε) :=
  modularResidual_iff_pcc.trans (positiveGapPCC_iff_powerPeriod he)

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_powerPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_powerPeriod

/-- Choose a stage tending to infinity even when no rates are available.
Testing the whole future of each stage makes the selector nondecreasing. -/
private theorem slow_diagonal (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, P (f n) n := by
  classical
  let s (n : ℕ) := (Finset.range (n+1)).filter (fun k => ∀ r ≥ n, P k r)
  let f (n : ℕ) := if hs : (s n).Nonempty then (s n).max' hs else 0
  have hm (k : ℕ) : ∀ᶠ n in atTop, k ∈ s n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h k)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k] with n hn hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),fun r hr => hN r (hn.trans hr)⟩
  have hle {n k : ℕ} (hn : k ∈ s n) : k ≤ f n := by
    have hs : (s n).Nonempty := ⟨k,hn⟩
    simp only [f, dif_pos hs]
    exact Finset.le_max' _ _ hn
  refine ⟨f,?_,tendsto_atTop.2 ?_,?_⟩
  · intro n r hnr
    by_cases hs : (s n).Nonempty
    · apply hle
      have hm' : f n ∈ s n := by
        simp only [f,dif_pos hs]
        exact Finset.max'_mem _ _
      obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hm'
      exact Finset.mem_filter.mpr ⟨Finset.range_mono (Nat.add_le_add_right hnr 1) hb,
        fun j hj => hp j (hnr.trans hj)⟩
    · simp [f,hs]
  · intro k
    filter_upwards [hm k] with n hn
    exact hle hn
  · filter_upwards [hm 0] with n hn
    have hs : (s n).Nonempty := ⟨0,hn⟩
    simp only [f, dif_pos hs]
    exact (Finset.mem_filter.mp (Finset.max'_mem (s n) hs)).2 n le_rfl

/-- There is a decreasing-to-zero exponent correction, selected without
PCC, for which the readout error is o(n⁻²) uniformly on (0,n]. The extra
condition on the power ensures that even before rounding, m/n tends to infinity. -/
theorem exists_diagonal_readout :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ) ^ e n) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, powerPeriod (e n) n ≤ m →
        ∀ q : ℝ, 0 < q → q ≤ n → rotatedMean T q (periodAngle m) ≤
          contrastMean T q + e n / (n:ℝ)^2 := by
  let δ (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  let P (j n : ℕ) : Prop := (j:ℝ) ≤ (n:ℝ) ^ δ j ∧
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, powerPeriod (δ j) n ≤ m →
      ∀ q : ℝ, 0 < q → q ≤ n → rotatedMean T q (periodAngle m) ≤
        contrastMean T q + δ j / (n:ℝ)^2
  have hp (j : ℕ) : ∀ᶠ n in atTop, P j n := by
    have hk : 3 < δ j * ((4*j+4 : ℕ) : ℝ) := by
      unfold δ
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ δ j) atTop atTop :=
      (tendsto_rpow_atTop (hδ j)).comp tendsto_natCast_atTop_atTop
    exact (ht.eventually_ge_atTop j).and
      (rotatedMean_power_small (k := 4*j+4) (by omega) (hδ j) hk (hδ j))
  obtain ⟨f,hf,hfTop,h⟩ := slow_diagonal P hp
  refine ⟨fun n => δ (f n),fun n => hδ _,?_,?_,?_,?_⟩
  · intro i j hij
    unfold δ
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr (hf hij)) le_rfl)
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hfTop
  · have hf' : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hfTop
    apply tendsto_atTop.2
    intro a
    filter_upwards [hf'.eventually_ge_atTop a,h] with n ha hn
    exact ha.trans hn.1
  · filter_upwards [h] with n hn
    exact hn.2

/-- A single schedule m(n) = ⌈n^(1+e(n))⌉, e(n) ↓ 0, suffices. In fact
every eventually larger schedule works for the same e. This is an existence
theorem with no prescribed rate for e. The signed comparison remains open. -/
theorem exists_diagonal_period :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (powerPeriod (e n) n : ℝ) / n) atTop atTop ∧
      (PositiveGapPCC ↔ PeriodUpperAlong (fun n => powerPeriod (e n) n)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, powerPeriod (e n) n ≤ m n) →
        (ModularResidual ↔ PeriodUpperAlong m) := by
  obtain ⟨e,he,ha,hz,ht,h⟩ := exists_diagonal_readout
  have hiff (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, powerPeriod (e n) n ≤ m n) :
      PositiveGapPCC ↔ PeriodUpperAlong m := by
    constructor
    · intro hp
      unfold PeriodUpperAlong
      apply Eventually.frequently
      apply hp.prescribed_of_error (m := m)
      filter_upwards [h,hm,hz.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
        with n hn hu hs
      filter_upwards [hn] with T hr
      intro q hq hqn
      refine (hr (m n) hu q hq hqn).trans (add_le_add le_rfl ?_)
      rw [div_right_comm (1:ℝ) ((n:ℝ)^2) 2]
      exact div_le_div_of_nonneg_right hs (sq_nonneg _)
    · intro hp
      apply AveragedPeriodUpper.pcc
      apply hp.averaged
      filter_upwards [eventually_gt_atTop (0:ℕ),hm] with n hn hu
      exact (le_powerPeriod hn (he n).le).trans hu
  refine ⟨e,he,ha,hz,?_,hiff (fun n => powerPeriod (e n) n)
    (Eventually.of_forall fun _ => le_rfl),fun m hm => modularResidual_iff_pcc.trans (hiff m hm)⟩
  apply tendsto_atTop.2
  intro a
  filter_upwards [ht.eventually_ge_atTop a,eventually_gt_atTop (0:ℕ)] with n hu hn
  have hn0 : (0:ℝ) < n := by positivity
  refine hu.trans ((le_div_iff₀ hn0).mpr ?_)
  have hw : (n:ℝ) ^ (1 + e n) ≤ (powerPeriod (e n) n : ℝ) := Nat.le_ceil _
  rw [Real.rpow_add hn0, Real.rpow_one, mul_comm] at hw
  exact hw

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.exists_diagonal_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_diagonal_period

/-!
### A linear prescribed period via the signed cosine term

Adapt the variable tangent in the strict-sign argument of
`MODULAR_RESIDUAL_20261215.md` to the unweighted test. The tangent parameter
depends on the width. The readout still uses the original, unaltered character.
The uniform third moment makes a sufficiently large constant times the scale
enough. The actual arithmetic comparison is open.
-/

open MeasureTheory Set Zeta23 ActualZeroOrdinate MontgomeryPrimeTrace

/-- Keep the gain from the cosine by splitting off a fraction a of the sine.
Only the negative direction needs a cubic remainder. -/
theorem rotatedReadout_tangent {t a y b : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hu : a ≤ 1) (hb : 0 ≤ b) (hy : -y ≤ b) :
    rotatedReadout t y ≤ (1-a)*y + a^2/(2*t) + t^2*b^3 := by
  have hcircle : a*Real.sin (t*y) + Real.cos (t*y) - 1 ≤ a^2/2 := by
    linarith only [Real.sin_sq_add_cos_sq (t*y), sq_nonneg (Real.sin (t*y) - a),
      sq_nonneg (Real.cos (t*y) - 1)]
  have hs : Real.sin (t*y) ≤ t*y + (t*b)^3 := by
    rcases le_total 0 y with h|h
    · exact (Real.sin_le (mul_nonneg ht.le h)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hn : 0 ≤ -(t*y) := by rw [← mul_neg]; exact mul_nonneg ht.le (neg_nonneg.mpr h)
      have hl : -(t*y) ≤ t*b := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hy ht.le
      have hh := Real.sin_ge_sub_cube hn
      rw [Real.sin_neg] at hh
      linarith only [hh,pow_le_pow_left₀ hn hl 3,pow_nonneg hn 3]
  have he : a^2/(2*t)*t = a^2/2 := by field_simp
  unfold rotatedReadout
  apply (div_le_iff₀ ht).mpr
  rw [add_mul,add_mul,he]
  linarith only [hcircle,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu),
    mul_nonneg ha (pow_nonneg (mul_nonneg ht.le hb) 3)]

/-- The coefficient of the cubic error is uniform in the width and tangent. -/
theorem rotatedMean_tangent :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q t a : ℝ,
      0 < q → 0 < t → 0 ≤ a → a ≤ 1 →
      rotatedMean T q t ≤ (1-a)*contrastMean T q + a^2/t + t^2*(C*(1+q)^3) := by
  obtain ⟨A,hA,h⟩ := clippedOccurrenceCount_linear 3 (by decide)
  refine ⟨A*2^3,by positivity,?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [h, eventually_gt_atTop (1:ℝ),
    hc.eventually_le_const (by norm_num : (1:ℝ)<2)] with T hh ht hn
  intro q t a hq hp ha hu
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  let b := fun i : Copies T => (clippedOccurrenceCount T (2*q) i : ℝ)
  have hs : (∑ i : Copies T, rotatedReadout t (countContrast T q i)) ≤
      ∑ i : Copies T, ((1-a)*countContrast T q i + a^2/(2*t) + t^2 * b i^3) := by
    apply Finset.sum_le_sum
    intro i _
    refine rotatedReadout_tangent hp ha hu (Nat.cast_nonneg _) ?_
    change -(2 + 4 * (clippedOccurrenceCount T q i : ℝ) - b i) ≤ b i
    linarith only [Nat.cast_nonneg (α := ℝ) (clippedOccurrenceCount T q i)]
  unfold rotatedMean contrastMean
  apply (div_le_div_of_nonneg_right hs hd.le).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    card_copies,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,add_div,add_div,
    mul_comm _ (a^2/(2*t)),mul_div_assoc,mul_div_assoc (a^2/(2*t)),mul_div_assoc (t^2)]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ a^2/(2*t))).trans_eq (by ring)
  · refine mul_le_mul_of_nonneg_left ((hh (2*q) (by positivity)).trans ?_) (sq_nonneg _)
    rw [mul_assoc A, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hA

/-- Once t(1+q) is small enough the quadratic gain absorbs the full cubic
remainder and a positive overshoot of t/64 in the linear mean. -/
theorem rotatedMean_linear_margin :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ q t : ℝ, 0 < q → 0 < t →
      t*(1+q)*D ≤ 1 → contrastMean T q ≤ contrastTarget q + t/64 →
      rotatedMean T q t ≤ contrastTarget q - t/64 := by
  obtain ⟨C,hC,h⟩ := rotatedMean_tangent
  refine ⟨64*(C+1),by linarith,?_⟩
  filter_upwards [h] with T hh
  intro q t hq ht hsmall hmean
  let x := 1+q
  have hx : 1 ≤ x := le_add_of_nonneg_right hq.le
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  change t*x*(64*(C+1)) ≤ 1 at hsmall
  have hc : t*x*C ≤ 1/64 := by linarith only [hsmall,mul_pos ht hx0]
  have ha : t*x/8 ≤ 1 := by
    linarith only [hsmall,mul_nonneg (mul_pos ht hx0).le hC]
  have ht' := hh q t (t*x/8) hq ht (by positivity) ha
  have he : (t*x/8)^2/t = t*x^2/64 := by field_simp <;> ring
  rw [he] at ht'
  obtain ⟨h₁,h₂⟩ := contrastTarget_lower hq.le
  have hb : x/2 ≤ contrastTarget q := by unfold x; linarith only [h₁,h₂,hq]
  have hsq : t ≤ t*x^2 := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ x^2 from one_le_pow₀ hx) ht.le
  change rotatedMean T q t ≤ (1-t*x/8)*contrastMean T q + t*x^2/64 + t^2*(C*x^3) at ht'
  linarith only [ht',hsq,mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ t*x^2),
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t*x),
    mul_pos (sq_pos_of_pos ht) hx0]

/-- The threshold A is obtained from the unconditional third moment.
Under PCC the positive excess actually vanishes for each fixed admissible
pair (n,m) once the height is large enough for that pair. -/
theorem linear_period_zero :
    ∃ A : ℕ, 0 < A ∧ (PositiveGapPCC → ∀ n m : ℕ, 0 < n → A*n ≤ m →
      ∀ᶠ T : ℝ in atTop, periodIntegral T m n = 0) := by
  obtain ⟨D,hD,hmarg⟩ := rotatedMean_linear_margin
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨A,hA⟩ := exists_nat_gt (4*Real.pi*D)
  have ha : 0 < A := by exact_mod_cast (show (0:ℝ) < A from lt_trans (by positivity) hA)
  refine ⟨A,ha,?_⟩
  intro h n m hn hm
  have hm0 := (Nat.mul_pos ha hn).trans_le hm
  have hp := periodAngle_pos hm0
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hsmall : periodAngle m * (1+(n:ℝ)) * D ≤ 1 := by
    rw [periodAngle, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have ham : (A:ℝ)*n ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [ham,mul_le_mul_of_nonneg_right hA.le hn0.le,
      mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ Real.pi*D)]
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have he : 0 < periodAngle m / 512 := by positivity
  filter_upwards [hmarg,h.uniform_through_zero (show 0 < 2*(n:ℝ) by positivity) he,
    eventually_gt_atTop (1:ℝ),hc.eventually_le_const (lt_add_of_pos_right 1 he)]
    with T hs hu ht hnu
  unfold periodIntegral
  rw [intervalIntegral.integral_of_le hn0.le]
  suffices hzero : (∫ q in Ioc (0:ℝ) (n:ℝ), periodExcess T m q) =
      ∫ _q in Ioc (0:ℝ) (n:ℝ), (0:ℝ) by simpa using hzero
  apply setIntegral_congr_fun measurableSet_Ioc
  intro q hq
  have hq0 : 0 < q := hq.1
  have hqn : q ≤ (n:ℝ) := hq.2
  have hb : periodAngle m * (1+q) * D ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hqn) hp.le) hD0.le).trans hsmall
  have hmean : contrastMean T q ≤ contrastTarget q + periodAngle m/64 := by
    rw [contrastMean_identity ht hq0]
    unfold contrastTarget
    linarith only [hp,hnu,(abs_le.mp (hu q hq0 (by linarith))).2,
      (abs_le.mp (hu (2*q) (by positivity) (by linarith))).1]
  exact max_eq_right (sub_nonpos.mpr
    ((hs q _ hq0 hp hb hmean).trans (sub_le_self _ (by positivity))))

/-- All schedules eventually above the same linear threshold are valid.
In particular, one may take m(n) = A*n. No bound on the required multiplier
in purely numerical terms is supplied. -/
theorem exists_linear_period :
    ∃ A : ℕ, 0 < A ∧ ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, A*n ≤ m n) →
      (PositiveGapPCC ↔ PeriodUpperAlong m) := by
  obtain ⟨A,hA,hz⟩ := linear_period_zero
  refine ⟨A,hA,?_⟩
  intro m hm
  constructor
  · intro hp
    unfold PeriodUpperAlong
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0:ℕ),hm] with n hn hu
    filter_upwards [hz hp n (m n) hn hu] with T ht
    rw [ht]
    positivity
  · intro h
    apply AveragedPeriodUpper.pcc
    apply h.averaged
    filter_upwards [hm] with n hn
    exact (show n ≤ A*n by simpa using Nat.mul_le_mul_right n (show 1 ≤ A from hA)).trans hn

theorem modularResidual_iff_linearPeriod :
    ∀ᶠ A : ℕ in atTop, ModularResidual ↔ PeriodUpperAlong (fun n => A*n) := by
  obtain ⟨A,_,h⟩ := exists_linear_period
  filter_upwards [eventually_ge_atTop A] with B hB
  exact modularResidual_iff_pcc.trans
    (h (fun n => B*n) (Eventually.of_forall fun n => Nat.mul_le_mul_right n hB))

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_linearPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_linearPeriod

/-- No numerical knowledge of the multiplier is needed when m(n)/n diverges. -/
theorem positiveGapPCC_iff_of_period_ratio (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop atTop) :
    PositiveGapPCC ↔ PeriodUpperAlong m := by
  obtain ⟨A,_,h⟩ := exists_linear_period
  apply h
  filter_upwards [hm.eventually_ge_atTop A,eventually_gt_atTop (0:ℕ)] with n hu hn
  have ha : (A:ℝ) * (n:ℝ) ≤ (m n : ℝ) :=
    (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hu
  exact_mod_cast ha

/-- An explicit near-linear schedule. The same criterion applies with
any eventually diverging positive multiplier in place of the logarithm. -/
theorem modularResidual_iff_logPeriod :
    ModularResidual ↔ PeriodUpperAlong (fun n => n * ⌈Real.log ((n:ℝ)+1)⌉₊) := by
  apply modularResidual_iff_pcc.trans
  apply positiveGapPCC_iff_of_period_ratio
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hl : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  apply tendsto_atTop.2
  intro r
  filter_upwards [hl.eventually_ge_atTop r,eventually_gt_atTop (0:ℕ)] with n hr hn
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  rw [Nat.cast_mul, mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (hr.trans (Nat.le_ceil _)) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_logPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_logPeriod

end RiemannResearch.Analysis.MontgomeryPositiveGap
