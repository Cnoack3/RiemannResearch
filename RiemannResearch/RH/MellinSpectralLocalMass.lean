import RiemannResearch.RH.MellinFrequencyWindowEscape
import RiemannResearch.RH.MellinFrequencyLogUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Local trace obstruction for the actual arithmetic projection family and
selection of small local mode masses from sublinear prefix traces. Source: Hough, Krishnapur, Peres and Virag, https://arxiv.org/abs/math/0503110, for the probabilistic interpretation. -/
noncomputable section

namespace RiemannResearch.RH.Pareto.MellinSpectralMass

open Filter MeasureTheory
open scoped BigOperators Topology
open RiemannResearch.RH.Pareto.MellinFrequency

/-- A fixed positive fraction of the unscaled arithmetic projection traces
cannot be dominated by a finite trace on a positive-measure window. -/
theorem no_finite_local_trace_majorant {I : Set ℝ} (hI : frequencyMeasure I ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, c * (∫ t in I, (kernel n t t).re ∂frequencyMeasure) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.1 (unscaled_window_trace_atTop hI) ((C + 1) / c)).exists
  have hb := (div_le_iff₀ hc).1 hn
  have hu := hC n
  linarith only [hb, hu, mul_comm c (∫ t in I, (kernel n t t).re ∂frequencyMeasure)]

/-- A positive lower bound on the nonzero odds gives a positive floor on
the corresponding correlation eigenvalues. -/
theorem odds_floor {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    a / (1 + a) ≤ x / (1 + x) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + x)).2
  nlinarith only [hax]

/-- A nonnegative sequence with vanishing Cesàro average has a small term
beyond every prescribed index. -/
theorem small_mode_after (mass : ℕ → ℝ) (hpos : ∀ j, 0 ≤ mass j)
    (havg : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, mass j) / (n : ℝ))
      atTop (𝓝 0)) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, M ≤ j ∧ mass j ≤ ε := by
  by_contra! hall
  have hlower : ∀ k : ℕ, (k : ℝ) * ε ≤ ∑ j ∈ Finset.range (M + k), mass j := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, Nat.add_zero] using
        (Finset.sum_nonneg (fun j (_ : j ∈ Finset.range M) => hpos j))
    | succ k ih =>
      rw [show M + (k + 1) = (M + k) + 1 by omega, Finset.sum_range_succ]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_one_mul] using
        add_le_add ih (hall (M + k) (by omega)).le
  have hev := (tendsto_order.1 havg).2 (ε / 2) (by linarith)
  obtain ⟨n, hn, ha⟩ := ((eventually_ge_atTop (2 * M + 1)).and hev).exists
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := hlower (n - M)
  rw [show M + (n - M) = n by omega] at hb
  have hu := (div_lt_iff₀ hnpos).1 ha
  have hnle : (n : ℝ) ≤ 2 * ((n - M : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - M) by omega)
  nlinarith only [hb, hu, mul_le_mul_of_nonneg_right hnle hε.le]

def localMellinModeMass (I : Set ℝ) (j : ℕ) : ℝ :=
  ∫ t in I, ‖modeFeature j t‖ ^ 2 ∂frequencyMeasure

theorem localMellinModeMass_small_after (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, M ≤ j ∧ localMellinModeMass I j ≤ ε := by
  have hp (j : ℕ) : 0 ≤ localMellinModeMass I j := integral_nonneg (fun _ => sq_nonneg _)
  have hi (j : ℕ) : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).1 (modeFeature_memLp j)
  have hs (n : ℕ) : (∑ j ∈ Finset.range n, localMellinModeMass I j) =
      ∫ t in I, (kernel n t t).re ∂frequencyMeasure := by
    induction n with
    | zero => simp [diagonal_eq_sum_norm_sq]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp_rw [diagonal_succ_add_mode]
      exact (integral_add (diagonal_integrable n).integrableOn (hi n).integrableOn).symm
  have hu (n : ℕ) : (∑ j ∈ Finset.range n, localMellinModeMass I j) ≤
      frequencyMeasure.real I * (4 * Real.log ((n : ℝ) + 1) + 256) := by
    rw [hs n]
    calc
      _ ≤ ∫ _ in I, 4 * Real.log ((n : ℝ) + 1) + 256 ∂frequencyMeasure :=
        integral_mono (diagonal_integrable n).integrableOn (integrable_const _)
          (legal_diagonal_log_upper_four n)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hn
  have hconst : Tendsto (fun n : ℕ => (256 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => frequencyMeasure.real I *
      (4 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) + 256 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using ((hlog.const_mul 4).add hconst).const_mul
      (frequencyMeasure.real I)
  refine small_mode_after (localMellinModeMass I) hp ?_ M hε
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg (fun j _ => hp j))
    (Nat.cast_nonneg n)) (fun n => ?_) hupper
  calc
    _ ≤ (frequencyMeasure.real I * (4 * Real.log ((n : ℝ) + 1) + 256)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (hu n) (Nat.cast_nonneg n)
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

/-- The actual Mellin modes have a separated selection with the prescribed
local masses. Taking the least eligible next mode fixes a deterministic choice. -/
theorem exists_separated_local_modes (I : ℕ → Set ℝ)
    (hI : ∀ k, IsFiniteMeasure (frequencyMeasure.restrict (I k)))
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ ∀ k, j k + 2 ≤ j (k + 1) ∧
      localMellinModeMass (I k) (j (k + 1)) ≤ ε k := by
  classical
  have step (k m : ℕ) :
      ∃ i : ℕ, m + 2 ≤ i ∧ localMellinModeMass (I k) i ≤ ε k := by
    letI := hI k
    exact localMellinModeMass_small_after (I k) (m + 2) (hε k)
  let j : ℕ → ℕ := Nat.rec 0 (fun k m => Nat.find (step k m))
  exact ⟨j, rfl, fun k => Nat.find_spec (step k (j k))⟩

end RiemannResearch.RH.Pareto.MellinSpectralMass
