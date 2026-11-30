import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A metric discrepancy transfer for the actual zero ordinates

The analytic input is an integrable majorant for the maximum, over all heights
in a dyadic block and all half-open arcs, whose squared integral is
O(2^k (k+1)^3). Cauchy condensation, Markov's inequality and the first
Borel--Cantelli lemma give an almost-everywhere bound uniform in both the
height and arc. Restricting volume to a compact interval of scales gives the
Lebesgue-measure application.

The majorant estimate is an external input. The conclusion is almost
everywhere in the scale and does not give a bound at a named prime resonance.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators ENNReal

namespace RiemannResearch.Analysis.MetricOrdinateDiscrepancy

/-- Unnormalized discrepancy for the half-open arc of origin u and length y. -/
def arcError (α T u y : ℝ) : ℝ :=
  ActualZeroOrdinate.realSum T (fun ρ => if Int.fract (α * ρ.im - u) < y then 1 else 0)
    - (Ncount 0 T : ℝ) * y

private def tailWeight (p : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) * ((Nat.log 2 k : ℝ) + 1) ^ p)

/-- Binary condensation sums the critical reciprocal-logarithmic tail. -/
private theorem summable_tailWeight {p : ℝ} (hp : 1 < p) : Summable (tailWeight p) := by
  have hpos : ∀ k, 0 ≤ tailWeight p k := fun k => by unfold tailWeight; positivity
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → tailWeight p n ≤ tailWeight p m := by
    intro m n hm hmn
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlog : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hmn
    unfold tailWeight
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul hmn' (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      (by positivity) (by positivity)
  apply (summable_condensed_iff_of_nonneg hpos hmono).mp
  have hc (k : ℕ) : (2 : ℝ) ^ k * tailWeight p (2 ^ k) = 1 / ((k : ℝ) + 1) ^ p := by
    simp only [tailWeight, Nat.log_pow (by decide : 1 < 2), Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  simp_rw [hc]
  have habs (k : ℕ) : |(k : ℝ) + 1| = (k : ℝ) + 1 := abs_of_nonneg (by positivity)
  simpa only [habs] using
    (Real.summable_one_div_nat_add_rpow 1 p).2 hp

/-- Squared raw-count budget for block k. The last factor is a binary logarithm
of the block index (a double logarithm in height). -/
def squaredBudget (p : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 4 * ((Nat.log 2 (k + 1) : ℝ) + 1) ^ p

/-- Maximal-square to almost-sure transfer for any positive deterministic
budget V. Binary condensation incurs one power of the block index and a
summable logarithmic overhead. The scale space can have any dimension. -/
theorem ae_dyadic_maximal_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (V : ℕ → ℝ) (hV : ∀ k, 0 < V k) (F : ℕ → X → ℝ)
    (hi : ∀ k, Integrable (fun x => (F k x)^2) μ)
    (hm : ∀ k, (∫ x, (F k x)^2 ∂μ) ≤ C * V k) :
    ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop,
      (F k x)^2 ≤ V k * ((k : ℝ) + 1) * ((Nat.log 2 (k+1) : ℝ) + 1)^p := by
  let level := fun k : ℕ => V k * ((k : ℝ) + 1) * ((Nat.log 2 (k+1) : ℝ) + 1)^p
  let bad := fun k : ℕ => {α : X | level k ≤ (F k α)^2}
  have hmBad (k : ℕ) : μ (bad k) ≤ ENNReal.ofReal (C * tailWeight p (k+1)) := by
    have hB : 0 < level k := by
      have := hV k
      dsimp [level]
      positivity
    have hh := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun α => sq_nonneg (F k α))
      (hi k) (level k)
    have hreal : μ.real (bad k) ≤ C * tailWeight p (k+1) := by
      have hh' : μ.real (bad k) ≤ (∫ α, (F k α)^2 ∂μ) / level k :=
        (le_div_iff₀ hB).2 (by simpa [bad, mul_comm] using hh)
      calc
        μ.real (bad k) ≤ (∫ α, (F k α)^2 ∂μ) / level k := hh'
        _ ≤ (C * V k) / level k :=
          div_le_div_of_nonneg_right (hm k) hB.le
        _ = C * tailWeight p (k+1) := by
          unfold level tailWeight
          push_cast
          field_simp [(hV k).ne']
          <;> ring
    rw [← ofReal_measureReal (measure_ne_top μ (bad k))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum : Summable (fun k : ℕ => C * tailWeight p (k+1)) :=
    ((summable_nat_add_iff 1).2 (summable_tailWeight hp)).mul_left C
  have hev := ae_eventually_notMem (μ := μ) (s := bad)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmBad))
  filter_upwards [hev] with α hα
  filter_upwards [hα] with k hk
  exact le_of_lt (lt_of_not_ge hk)

/-- A maximal squared mean of order 2^k(k+1)^3 yields a simultaneous bound
for all actual sharp interval counts throughout all sufficiently large blocks. -/
theorem ae_dyadic_actual_arc_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (F : ℕ → ℝ → ℝ)
    (hi : ∀ k, Integrable (fun α => (F k α)^2) μ)
    (hm : ∀ k, (∫ α, (F k α)^2 ∂μ) ≤ C * ((2 : ℝ)^k * ((k : ℝ) + 1)^3))
    (hdom : ∀ k α T u y, (2 : ℝ)^k ≤ T → T ≤ (2 : ℝ)^(k+1) → y ∈ Icc 0 1 →
      |arcError α T u y| ≤ F k α) :
    ∀ᵐ α ∂μ, ∀ᶠ k : ℕ in atTop, ∀ T u y, (2 : ℝ)^k ≤ T →
      T ≤ (2 : ℝ)^(k+1) → y ∈ Icc 0 1 → |arcError α T u y| ≤ Real.sqrt (squaredBudget p k) := by
  let V := fun k : ℕ => (2 : ℝ)^k * ((k : ℝ) + 1)^3
  have he := ae_dyadic_maximal_square μ hp hC V (fun k => by dsimp [V]; positivity) F hi hm
  filter_upwards [he] with α hα
  filter_upwards [hα] with k hk
  intro T u y hlo hhi hy
  have hsq : (F k α)^2 ≤ squaredBudget p k := by
    unfold squaredBudget
    dsimp [V] at hk
    convert hk using 1 <;> ring
  have hpos : 0 ≤ squaredBudget p k := by unfold squaredBudget; positivity
  have hF : F k α ≤ Real.sqrt (squaredBudget p k) := by
    nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg (squaredBudget p k)]
  exact (hdom k α T u y hlo hhi hy).trans hF

/-- Maximal-moment hypothesis for the actual sharp errors. On a bounded
interval of scales this is the analytic input supplied by the maximal
Fourier estimate and microscopic clustering argument. -/
def HasDyadicMaximalMoment (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ F : ℕ → ℝ → ℝ,
    (∀ k, Integrable (fun α => (F k α)^2) μ) ∧
    (∀ k, (∫ α, (F k α)^2 ∂μ) ≤ C * ((2 : ℝ)^k * ((k : ℝ) + 1)^3)) ∧
    (∀ k α T u y, (2 : ℝ)^k ≤ T → T ≤ (2 : ℝ)^(k+1) → y ∈ Icc 0 1 →
      |arcError α T u y| ≤ F k α)

private theorem eventually_budget_le_linear {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Real.sqrt (squaredBudget 2 k) ≤ ε * (2 : ℝ)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 6 (show 1 < (2 : ℝ) by norm_num)
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < ε^2 / 64 by positivity))
  filter_upwards [hsmall, eventually_ge_atTop 1] with k hk hk1
  have hpow : (k : ℝ)^6 < ε^2 / 64 * (2 : ℝ)^k := (div_lt_iff₀ (by positivity)).mp hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hl : (Nat.log 2 (k+1) : ℝ) ≤ k := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.log_lt_self 2 (Nat.succ_ne_zero k))
  have hB : squaredBudget 2 k ≤ (ε * (2 : ℝ)^k)^2 := calc
    squaredBudget 2 k ≤ (2 : ℝ)^k * (2*(k:ℝ))^4 * (2*(k:ℝ))^2 := by
      unfold squaredBudget
      rw [Real.rpow_two]
      gcongr <;> linarith
    _ = (2 : ℝ)^k * (64 * (k : ℝ)^6) := by ring
    _ ≤ (2 : ℝ)^k * (ε^2 * (2 : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (ε * (2 : ℝ)^k)^2 := by ring
  exact (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))

/-- On almost every scale the signed raw count is o(T), uniformly over
all half-open arcs and all large real heights. This is the zero-bias
(gα=0) form of the Ford--Zaharescu interval prediction at nonresonant scales. -/
theorem ae_uniform_sharp_arc_error_sublinear (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hM : HasDyadicMaximalMoment μ) :
    ∀ᵐ α ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u y, y ∈ Icc 0 1 →
      |arcError α T u y| ≤ ε * T := by
  obtain ⟨C, hC, F, hi, hm, hdom⟩ := hM
  filter_upwards [ae_dyadic_actual_arc_bound μ (p := 2) (by norm_num) hC F hi hm hdom]
    with α hα
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hα.and (eventually_budget_le_linear hε))
  filter_upwards [eventually_ge_atTop ((2 : ℝ)^K), eventually_ge_atTop (1 : ℝ)] with T hTK hT1
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hT1 (show 1 < (2 : ℝ) by norm_num)
  have hk : K ≤ k := by
    by_contra! hlt
    have hp : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^K := pow_right_mono₀ (by norm_num) hlt
    linarith
  intro u y hy
  exact ((hK k hk).1 T u y hlo hhi.le hy).trans
    ((hK k hk).2.trans (mul_le_mul_of_nonneg_left hlo hε.le))

/-- Probability normalization at the actual counting function. The square-root
numerator is the same raw bound; an unconditional zero-count lower bound
supplies the T log T denominator at every sufficiently large height. -/
theorem ae_normalized_arc_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hM : HasDyadicMaximalMoment μ) {p : ℝ} (hp : 1 < p) :
    ∀ᵐ α ∂μ, ∀ᶠ k : ℕ in atTop, ∀ T u y, (2 : ℝ)^k ≤ T →
      T ≤ (2 : ℝ)^(k+1) → y ∈ Icc 0 1 →
      |arcError α T u y| / (Ncount 0 T : ℝ) ≤
        Real.sqrt (squaredBudget p k) / ((1 / (4 * Real.pi)) * T * Real.log T) := by
  obtain ⟨C, hC, F, hi, hm, hdom⟩ := hM
  have hc : 1/(4*Real.pi) < 1/(2*Real.pi) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [Real.pi_pos]
  obtain ⟨A, hA⟩ := eventually_atTop.mp (ActualZeroOrdinate.eventually_count_ge_log_of_lt hc)
  have hpows := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℝ) by norm_num)
  filter_upwards [ae_dyadic_actual_arc_bound μ hp hC F hi hm hdom] with α hα
  filter_upwards [hα, hpows.eventually (eventually_ge_atTop A),
    hpows.eventually (eventually_gt_atTop (1 : ℝ))] with k hk hkA hk1
  intro T u y hlo hhi hy
  have hT : 1 < T := hk1.trans_le hlo
  have hn := hA T (hkA.trans hlo)
  have hpos : 0 < (1 / (4 * Real.pi)) * T * Real.log T :=
    mul_pos (mul_pos (by positivity) (by linarith)) (Real.log_pos hT)
  exact (div_le_div_of_nonneg_right (hk T u y hlo hhi hy) (hpos.trans_le hn).le).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos hn)
end RiemannResearch.Analysis.MetricOrdinateDiscrepancy
