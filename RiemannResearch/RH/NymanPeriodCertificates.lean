import RiemannResearch.RH.NymanRationalPeriod
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.LegalTailMeanCapacityMellin
import RiemannResearch.RH.WeilExplicitFormula.MV.Spacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact rational period certificates and zero exclusion

Integer reciprocal generators are constant on each physical reciprocal cell.
Summing the cell integrals gives a finite weighted least-squares problem.
A period-six identity gives the optimal coefficient on its last generator.
A period-thirty certificate gives a strict full-norm improvement using three
generators. Each completed stage capacity equals one under RH.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.ContinuousNyman
open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- Integral of the squared error on the first reciprocal period. -/
def periodLoss {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) : ℝ :=
  ∫ u in Ioc (1 : ℝ) (1 + Q), reciprocalTrialLoss S a c u / u ^ 2

theorem periodLoss_nonneg {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) :
    0 ≤ periodLoss S a c Q :=
  integral_nonneg fun u => div_nonneg (sq_nonneg _) (sq_nonneg u)

/-- The value of a real reciprocal trial on the cell with left endpoint n. -/
def reciprocalCellValue (S : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ S, c d * ((n : ℝ) / d - (n / d : ℕ))

private theorem floor_on_cell {n d : ℕ} (hd : 0 < d) {u : ℝ}
    (hl : (n : ℝ) ≤ u) (hu : u < n + 1) :
    ⌊(1 / (d : ℝ)) * u⌋ = ((n / d : ℕ) : ℤ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlow : (n / d : ℕ) * d ≤ n := Nat.div_mul_le_self n d
  have hhigh : n + 1 ≤ ((n / d : ℕ) + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  apply Int.floor_eq_iff.mpr
  push_cast
  rw [one_div, inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hd').mpr ((by exact_mod_cast hlow : (n / d : ℕ) * (d : ℝ) ≤ n).trans hl),
    (div_lt_iff₀ hd').mpr (hu.trans_le (by exact_mod_cast hhigh))⟩

theorem reciprocalTrialLoss_eq_cell {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d)
    (c : ℕ → ℝ) {n : ℕ} {u : ℝ} (hl : (n : ℝ) ≤ u) (hu : u < n + 1) :
    reciprocalTrialLoss S (fun d => 1 / (d : ℝ)) (fun d => (c d : ℂ)) u =
      (1 - reciprocalCellValue S c n) ^ 2 := by
  have hf : ⌊u⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro hl hu)
  have sum_eq : (∑ d ∈ S, (c d : ℂ) * (((1 / (d : ℝ)) * ⌊u⌋ -
      ⌊(1 / (d : ℝ)) * u⌋ : ℝ) : ℂ)) = (reciprocalCellValue S c n : ℂ) := by
    unfold reciprocalCellValue
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    rw [hf, floor_on_cell (hS d hd) hl hu]
    simp only [Int.cast_natCast]
    ring
  unfold reciprocalTrialLoss
  rw [sum_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem reciprocal_cell_integral {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d)
    (c : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let f := fun u : ℝ => reciprocalTrialLoss S (fun d => 1 / (d : ℝ))
      (fun d => (c d : ℂ)) u / u ^ 2
    IntervalIntegrable f volume n ((n : ℝ) + 1) ∧
      (∫ u in (n : ℝ)..(n : ℝ) + 1, f u) =
        (1 - reciprocalCellValue S c n) ^ 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  dsimp only
  let v := (1 - reciprocalCellValue S c n) ^ 2
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) ≤ n + 1 := by linarith
  have he : (fun u : ℝ => reciprocalTrialLoss S (fun d => 1 / (d : ℝ))
      (fun d => (c d : ℂ)) u / u ^ 2) =ᵐ[volume.restrict (Ioc (n : ℝ) (n + 1))]
      (fun u => v * (1 / u ^ 2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (n : ℝ)) (b := n + 1)),
      Measure.ae_ne (volume.restrict (Ioc (n : ℝ) (n + 1))) ((n : ℝ) + 1)] with u hu hne
    rw [reciprocalTrialLoss_eq_cell hS c hu.1.le (lt_of_le_of_ne hu.2 hne)]
    dsimp [v]
    ring
  have hc : ContinuousOn (fun u : ℝ => v * (1 / u ^ 2)) (uIcc (n : ℝ) (n + 1)) := by
    apply continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) ?_)
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact pow_ne_zero _ (hp.trans_le hu.1).ne'
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hc.intervalIntegrable (μ := volume))).congr he.symm
  · rw [intervalIntegral.integral_of_le hab, integral_congr_ae he, integral_const_mul]
    have hi := Zeta23.MV.Adm.integral_inv_sq_Icc (a := (n : ℝ)) (b := n + 1) (c := 0)
      hab (Or.inl hp)
    rw [integral_Icc_eq_integral_Ioc] at hi
    simp only [sub_zero] at hi
    simp only [one_div, hi, v]

/-- No period hypothesis is needed for the finite head sum. A common
denominator additionally gives the full residual bound from NymanRationalPeriod. -/
theorem periodLoss_eq_cells {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d) (c : ℕ → ℝ) (Q : ℕ) :
    periodLoss S (fun d => 1 / (d : ℝ)) (fun d => (c d : ℂ)) Q =
      ∑ j ∈ Finset.range Q, (1 - reciprocalCellValue S c (j + 1)) ^ 2 *
        (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  let f := fun u : ℝ => reciprocalTrialLoss S (fun d => 1 / (d : ℝ))
    (fun d => (c d : ℂ)) u / u ^ 2
  have all (q : ℕ) : IntervalIntegrable f volume 1 (1 + (q : ℝ)) ∧
      (∫ u in 1..1 + (q : ℝ), f u) = ∑ j ∈ Finset.range q,
        (1 - reciprocalCellValue S c (j + 1)) ^ 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hn := reciprocal_cell_integral hS c (q + 1) (Nat.succ_pos q)
      change IntervalIntegrable f volume _ _ ∧ (∫ u in _.._, f u) = _ at hn
      push_cast at hn ⊢
      rw [show 1 + ((q : ℝ) + 1) = ((q : ℝ) + 1) + 1 by ring]
      rw [add_comm 1 (q : ℝ)] at ih
      refine ⟨ih.1.trans hn.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hn.1, ih.2, hn.2,
        Finset.sum_range_succ]
      ring
  rw [periodLoss, ← intervalIntegral.integral_of_le (show (1 : ℝ) ≤ 1 + Q from le_add_of_nonneg_right (Nat.cast_nonneg Q))]
  exact (all Q).2

/-- Optimize the coefficient of the sixth-denominator generator while the
half and third generators have coefficient one. -/
theorem period_six_completed_square (w : ℝ) :
    periodLoss ({2,3,6} : Finset ℕ) (fun d => 1 / (d : ℝ))
      (fun d => ((if d = 6 then w else 1 : ℝ) : ℂ)) 6 =
    1103 / 22365 + (71 / 720) * (w - 51 / 71) ^ 2 := by
  rw [periodLoss_eq_cells (S := {2, 3, 6}) (c := fun d => if d = 6 then w else 1)
    (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega)]
  norm_num [Finset.sum_range_succ, reciprocalCellValue, Finset.sum_insert, Finset.sum_singleton] <;> ring

theorem period_six_unit :
    periodLoss ({2,3,6} : Finset ℕ) (fun d => 1 / (d : ℝ)) (fun _ => (1 : ℂ)) 6 = 2 / 35 := by
  simpa using (period_six_completed_square 1).trans (by norm_num : _ = (2 / 35 : ℝ))

theorem period_six_optimal :
    periodLoss ({2,3,6} : Finset ℕ) (fun d => 1 / (d : ℝ))
      (fun d => ((if d = 6 then 51 / 71 else 1 : ℝ) : ℂ)) 6 = 1103 / 22365 := by
  simpa using period_six_completed_square (51 / 71)

/-- The reciprocal head is also an unconditional lower certificate for the
full Hilbert error, for every cutoff Q. -/
theorem periodLoss_le_full_error {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (c : ι → ℂ) (Q : ℕ) :
    periodLoss S a c Q ≤ ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2 := by
  obtain ⟨he, hi⟩ := reciprocalTrial_full_integral S a c
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change periodLoss S a c Q ≤ ∫ t in Ioc (0 : ℝ) 1,
    ‖1 - ∑ i ∈ S, c i * generatorFunction (a i) t‖ ^ 2
  rw [he]
  exact setIntegral_mono_set hi (ae_of_all _ fun u => div_nonneg (sq_nonneg _) (sq_nonneg u))
    (ae_of_all _ fun _ hu => hu.1.le)

/-- Two complete periods of the original trial already impose this loss. -/
theorem six_trial_twelve_cells :
    periodLoss ({2, 3, 6} : Finset ℕ) (fun d => 1 / (d : ℝ)) (fun _ => (1 : ℂ)) 12 =
      356 / 5005 := by
  change periodLoss _ _ (fun _ => ((1 : ℝ) : ℂ)) _ = _
  rw [periodLoss_eq_cells (S := {2, 3, 6}) (c := fun _ => (1 : ℝ))
    (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega)]
  norm_num [Finset.sum_range_succ, reciprocalCellValue, Finset.sum_insert, Finset.sum_singleton]

set_option maxHeartbeats 1200000 in
-- Normalize all thirty weighted rational terms.
/-- Exact measured period for the fifth-denominator replacement. -/
theorem period_thirty_trial :
    periodLoss ({2, 3, 5} : Finset ℕ) (fun d => 1 / (d : ℝ))
      (fun d => ((if d = 5 then 5/6 else 1 : ℝ) : ℂ)) 30 = 2639942281 / 74511637200 := by
  rw [periodLoss_eq_cells (S := {2, 3, 5}) (c := fun d => if d = 5 then 5/6 else 1)
    (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega)]
  norm_num [Finset.sum_range_succ, reciprocalCellValue, Finset.sum_insert, Finset.sum_singleton]

/-- Full squared Hilbert error of a trial with reciprocal integer parameters. -/
def reciprocalTrialError (S : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  ‖unitVector - ∑ d ∈ S, c d • generator (1 / (d : ℝ))‖ ^ 2

/-- A finite head of the old trial and one full period of the new trial
give a certified gain on the entire Hilbert interval. -/
theorem full_error_gain_of_period_bounds (S U : Finset ℕ) (c f : ℕ → ℂ)
    (Q R : ℕ) (u l gain : ℝ) (hQ : 3 ≤ Q)
    (hp : ∀ d ∈ S, ∃ z : ℤ, (1 / (d : ℝ)) * (Q : ℝ) = z)
    (hu : periodLoss S (fun d => 1 / (d : ℝ)) c Q = u)
    (hl : periodLoss U (fun d => 1 / (d : ℝ)) f R = l)
    (hg : 2 * u + gain ≤ l) :
    reciprocalTrialError S c + gain ≤ reciprocalTrialError U f := by
  let a := fun d : ℕ => 1 / (d : ℝ)
  have hupper := (finiteTrialResidual_norm_sq_eq_integral S c a).le.trans
    (rationalTrial_one_period_upper_two S a c Q hQ hp)
  change reciprocalTrialError S c ≤ 2 * periodLoss S a c Q at hupper
  have hupper' : reciprocalTrialError S c ≤ 2 * u :=
    hupper.trans (congrArg (fun v : ℝ => 2 * v) hu).le
  have hlower : l ≤ reciprocalTrialError U f :=
    hl.symm.le.trans (periodLoss_le_full_error U a f R)
  exact (add_le_add hupper' (le_refl gain)).trans (hg.trans hlower)

private theorem period_thirty_common :
    ∀ d ∈ ({2, 3, 5} : Finset ℕ), ∃ z : ℤ, (1 / (d : ℝ)) * (30 : ℕ) = z := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨15, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨6, by norm_num⟩

/-- A three-generator replacement strictly improves the full squared error.
The lower certificate for the old trial uses twelve cells and the upper
certificate for the new one uses thirty. -/
theorem period_thirty_full_gain :
    reciprocalTrialError {2, 3, 5} (fun d => ((if d = 5 then 5 / 6 else 1 : ℝ) : ℂ)) +
      10022039 / 37255818600 ≤ reciprocalTrialError {2, 3, 6} (fun _ => 1) :=
  full_error_gain_of_period_bounds {2, 3, 5} {2, 3, 6}
    (fun d => ((if d = 5 then 5 / 6 else 1 : ℝ) : ℂ)) (fun _ => 1)
    30 12 (2639942281 / 74511637200) (356 / 5005) (10022039 / 37255818600)
    (by decide) period_thirty_common period_thirty_trial six_trial_twelve_cells (by norm_num)

/-- Each hypothetical right zero enforces this floor on every rational period trial. -/
theorem zero_floor_le_period {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    {Q : ℕ} (hQ : 3 ≤ Q) (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    (2 * s.re - 1) / ‖s‖ ^ 2 ≤ 2 * periodLoss S a c Q := by
  have hsup : (⨆ K, normalizedLegalTailMeanCapacity K) ≤ 1 - (2 * s.re - 1) / ‖s‖ ^ 2 :=
    ciSup_le fun K => legalTailMeanCapacity_zero_gap K s hs hs1 hz
  have h := capacity_deficit_le_one_period_two S a c Q hQ ha hp
  change 1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ 2 * periodLoss S a c Q at h
  linarith

/-- The minimum Mellin obstruction in a rectangle is attained at its leftmost
real part and maximum absolute ordinate. -/
theorem nonzero_on_rectangle_of_period {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    {Q : ℕ} (hQ : 3 ≤ Q) (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) {b H : ℝ} (hb : 1 / 2 < b)
    (hbudget : 2 * periodLoss S a c Q * (b ^ 2 + H ^ 2) < 2 * b - 1)
    {s : ℂ} (hleft : b ≤ s.re) (hright : s.re < 1) (hheight : |s.im| ≤ H) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hs : 1 / 2 < s.re := hb.trans_le hleft
  have hs1 : s ≠ 1 := fun h => by simpa [h] using hright
  have hrpos : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ ^ 2 := pow_pos (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hrpos)) _
  have hf := (div_le_iff₀ hn).mp (zero_floor_le_period S a c hQ ha hp hs hs1 hz)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hf
  have him : s.im ^ 2 ≤ H ^ 2 := by
    nlinarith only [sq_abs s.im, mul_self_le_mul_self (abs_nonneg s.im) hheight]
  have hb0 : 0 < b := by linarith
  have hden : 0 < b ^ 2 + H ^ 2 := by positivity
  have hsn : 0 ≤ s.re - b := sub_nonneg.mpr hleft
  have hp1 : 0 ≤ s.re * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ b * (1 - s.re) := mul_nonneg hb0.le (by linarith)
  have major : (2 * b - 1) * (s.re ^ 2 + s.im ^ 2) ≤ (2 * s.re - 1) * (b ^ 2 + H ^ 2) := by
    nlinarith only [mul_nonneg hsn (add_nonneg (add_nonneg hp1 hp2)
      (show 0 ≤ 2 * H ^ 2 by positivity)), mul_nonneg (show 0 ≤ 2 * b - 1 by linarith)
      (sub_nonneg.mpr him)]
  have hnorm : 0 < s.re ^ 2 + s.im ^ 2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hf hden.le, major,
    mul_lt_mul_of_pos_right hbudget hnorm]

/-- A strict improvement over a completed stage is incompatible with RH. -/
theorem not_rh_of_strict_completed_budget {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q K : ℕ)
    (h : 2 * periodLoss S a c Q < 1 - normalizedLegalTailMeanCapacity K) :
    ¬ RiemannHypothesis := by
  intro hr
  rw [(normalizedLegalTailMeanCapacity_eq_one_iff_RH K).mpr hr] at h
  linarith [periodLoss_nonneg S a c Q]

/-- A strict completed-stage budget yields a later gain along a divisible stage. -/
theorem exists_multiple_gain_of_period_budget {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) {Q : ℕ} (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (K : ℕ) (h : 2 * periodLoss S a c Q < 1 - normalizedLegalTailMeanCapacity K) :
    ∃ L : ℕ, K + 1 ∣ L + 1 ∧ normalizedLegalTailMeanCapacity K < normalizedLegalTailMeanCapacity L := by
  have hd := capacity_deficit_le_one_period_two S a c Q hQ ha hp
  change 1 - (⨆ j, normalizedLegalTailMeanCapacity j) ≤ 2 * periodLoss S a c Q at hd
  have hl : normalizedLegalTailMeanCapacity K < ⨆ j, normalizedLegalTailMeanCapacity j := by
    linarith only [hd, h]
  obtain ⟨n, hs, hn⟩ := ((normalizedLegalTailMeanCapacity_factorial_tendsto.eventually_const_lt hl).and
    (eventually_ge_atTop (K + 1))).exists
  refine ⟨n.factorial - 1,?_, hs⟩
  rw [Nat.sub_add_cancel (Nat.factorial_pos n)]
  exact Nat.dvd_factorial (Nat.succ_pos _) hn

/-- Arbitrarily small first-period losses suffice; dictionaries, coefficients
and common denominators may all vary. -/
theorem rh_of_arbitrarily_small_periods {ι : ℕ → Type*} (S : (n : ℕ) → Finset (ι n))
    (a : (n : ℕ) → ι n → ℝ) (c : (n : ℕ) → ι n → ℂ) (Q : ℕ → ℕ)
    (hQ : ∀ n, 3 ≤ Q n) (ha : ∀ n i, i ∈ S n → a n i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ n i, i ∈ S n → ∃ z : ℤ, a n i * Q n = z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n, periodLoss (S n) (a n) (c n) (Q n) < ε) :
    RiemannHypothesis := by
  apply normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH.mp
  have upper : (⨆ K, normalizedLegalTailMeanCapacity K) ≤ 1 :=
    ciSup_le fun K => (RiemannResearch.RH.Pareto.PrimePowerSchur.legalTailMeanCapacity_normalized_bounds K).2
  apply le_antisymm upper
  by_contra! low
  obtain ⟨n, hn⟩ := h ((1 - (⨆ K, normalizedLegalTailMeanCapacity K)) / 2) (by linarith)
  have hd := capacity_deficit_le_one_period_two (S n) (a n) (c n) (Q n) (hQ n) (ha n) (hp n)
  change 1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ 2 * periodLoss (S n) (a n) (c n) (Q n) at hd
  linarith

#print axioms period_six_completed_square
#print axioms nonzero_on_rectangle_of_period
end RiemannResearch.RH.Burnol.ContinuousNyman
