import RiemannResearch.RH.MellinHarmonicOccupations

/-!
# Prefix-preserving harmonic occupations

Source: user-provided Pareto/native-reward/Airy discussion, 9 December 2026.
Each stage keeps its entire working prefix at occupation one and keeps every
later mode at its harmonic occupation. The global occupation sum remains
infinite, the local mass is finite, and the original Parseval energy is
recovered as the preserved prefix grows. Infinite DPP existence is a separate
probability-theoretic construction.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PositiveOccupations

open CoefficientStabilization MellinFrequency MellinSpectralMass
open RiemannResearch.Analysis

def prefixHarmonicOccupation (N j : ℕ) : ℝ :=
  if j < N then 1 else harmonicOccupation j

theorem prefixHarmonicOccupation_head (N j : ℕ) (hj : j < N) :
    prefixHarmonicOccupation N j = 1 := by simp [prefixHarmonicOccupation, hj]

theorem prefixHarmonicOccupation_tail (N j : ℕ) (hj : N ≤ j) :
    prefixHarmonicOccupation N j = harmonicOccupation j := by
  simp [prefixHarmonicOccupation, Nat.not_lt.mpr hj]

theorem prefixHarmonicOccupation_pos (N j : ℕ) : 0 < prefixHarmonicOccupation N j := by
  by_cases hj : j < N
  · simp [prefixHarmonicOccupation, hj]
  · simpa [prefixHarmonicOccupation, hj] using harmonicOccupation_pos j

theorem prefixHarmonicOccupation_le_one (N j : ℕ) : prefixHarmonicOccupation N j ≤ 1 := by
  by_cases hj : j < N
  · simp [prefixHarmonicOccupation, hj]
  · simpa [prefixHarmonicOccupation, hj] using harmonicOccupation_le_one j

theorem harmonicOccupation_le_prefix (N j : ℕ) :
    harmonicOccupation j ≤ prefixHarmonicOccupation N j := by
  by_cases hj : j < N
  · simpa [prefixHarmonicOccupation, hj] using harmonicOccupation_le_one j
  · simp [prefixHarmonicOccupation, hj]

theorem prefixHarmonicOccupation_not_summable (N : ℕ) :
    ¬ Summable (prefixHarmonicOccupation N) := by
  intro hs
  exact harmonicOccupation_not_summable (Summable.of_nonneg_of_le
    (fun j => (harmonicOccupation_pos j).le) (harmonicOccupation_le_prefix N) hs)

theorem prefixHarmonic_local_mass_summable (N : ℕ) (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    Summable (fun j => prefixHarmonicOccupation N j * localMellinModeMass I j) := by
  apply (summable_nat_add_iff N).mp
  have he : (fun j => prefixHarmonicOccupation N (j + N) * localMellinModeMass I (j + N)) =
      (fun j => harmonicOccupation (j + N) * localMellinModeMass I (j + N)) := by
    funext j
    rw [prefixHarmonicOccupation_tail N (j + N) (by omega)]
  rw [he]
  exact (summable_nat_add_iff N).mpr (harmonic_local_mass_summable I)

def prefixHarmonicLocalMass (N : ℕ) (I : Set ℝ) : ℝ :=
  ∑' j, prefixHarmonicOccupation N j * localMellinModeMass I j

theorem prefixHarmonicLocalMass_eq (N : ℕ) (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    prefixHarmonicLocalMass N I = prefixSum (localMellinModeMass I) N +
      ∑' j, harmonicOccupation (j + N) * localMellinModeMass I (j + N) := by
  have he := (prefixHarmonic_local_mass_summable N I).sum_add_tsum_nat_add N
  have hh : (∑ j ∈ Finset.range N,
      prefixHarmonicOccupation N j * localMellinModeMass I j) =
      prefixSum (localMellinModeMass I) N := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [prefixHarmonicOccupation_head N j (Finset.mem_range.mp hj), one_mul]
  have ht : (∑' j, prefixHarmonicOccupation N (j + N) * localMellinModeMass I (j + N)) =
      ∑' j, harmonicOccupation (j + N) * localMellinModeMass I (j + N) := by
    apply tsum_congr
    intro j
    rw [prefixHarmonicOccupation_tail N (j + N) (by omega)]
  rw [hh, ht] at he
  exact he.symm

theorem prefixHarmonicLocalMass_le (N : ℕ) (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    prefixHarmonicLocalMass N I ≤
      (4 * Real.log ((N : ℝ) + 1) + 4 * Real.log 2 + 516) * frequencyMeasure.real I := by
  have htail : (∑' j, harmonicOccupation (j + N) * localMellinModeMass I (j + N)) ≤
      harmonicLocalMass I := by
    have he := (harmonic_local_mass_summable I).sum_add_tsum_nat_add N
    have hh : 0 ≤ ∑ j ∈ Finset.range N, harmonicOccupation j * localMellinModeMass I j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (harmonicOccupation_pos j).le
        (localMellinModeMass_nonneg I j))
    change (∑ j ∈ Finset.range N, harmonicOccupation j * localMellinModeMass I j) +
      (∑' j, harmonicOccupation (j + N) * localMellinModeMass I (j + N)) =
        harmonicLocalMass I at he
    linarith
  rw [prefixHarmonicLocalMass_eq]
  calc
    _ ≤ ((4 * frequencyMeasure.real I) * Real.log ((N : ℝ) + 1) +
        256 * frequencyMeasure.real I) +
          (4 * Real.log 2 + 260) * frequencyMeasure.real I :=
      add_le_add (local_mode_prefix_log_bound I N) (htail.trans (harmonicLocalMass_le I))
    _ = _ := by ring

theorem prefixHarmonicLocalMass_tendsto_zero (N : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (I n)))
    (hbound : Tendsto (fun n =>
      (4 * Real.log ((N n : ℝ) + 1) + 4 * Real.log 2 + 516) * frequencyMeasure.real (I n))
        atTop (𝓝 0)) :
    Tendsto (fun n => prefixHarmonicLocalMass (N n) (I n)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => tsum_nonneg (fun j => mul_nonneg (prefixHarmonicOccupation_pos (N n) j).le
      (localMellinModeMass_nonneg (I n) j)))
    (fun n => ?_) hbound
  let _ := hfinite n
  exact prefixHarmonicLocalMass_le (N n) (I n)

theorem prefixHarmonicEnergy_tendsto :
    Tendsto (fun N => constantEnergy (prefixHarmonicOccupation N))
      atTop (𝓝 (1 - limitEnergy)) :=
  constantEnergy_tendsto_of_prefix prefixHarmonicOccupation
    (fun N j => (prefixHarmonicOccupation_pos N j).le)
    prefixHarmonicOccupation_le_one prefixHarmonicOccupation_head

theorem riemannHypothesis_of_prefixHarmonic_energy
    (h : Tendsto (fun N => constantEnergy (prefixHarmonicOccupation N)) atTop (𝓝 1)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_mode_parseval
  rw [modeAlpha_sq_tsum]
  exact tendsto_nhds_unique prefixHarmonicEnergy_tendsto h

end RiemannResearch.RH.Pareto.PositiveOccupations
