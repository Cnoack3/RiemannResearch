import RiemannResearch.Analysis.HarmonicPrefixBound
import RiemannResearch.RH.ParetoHarmonicLawTruncations

/-!
# A cutoff rate for the harmonic Mellin operator

For a logarithmic upper bound on nonnegative prefix masses, the observed
mass of the first N modes can be deducted from the tail budget. The same
estimate controls the true trace-norm error on every finite-measure window.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.HarmonicTail
open RiemannResearch.Analysis

/-- The unused part of the cumulative logarithmic envelope at one cutoff. -/
def bound (a : ℕ → ℝ) (L C : ℝ) (n : ℕ) : ℝ :=
  (C+L*Real.log ((n:ℝ)+2)+L-prefixSum a n)/((n:ℝ)+1)

private theorem bound_nonneg (a : ℕ → ℝ) {L C : ℝ} (hL : 0 ≤ L)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n:ℝ)+1)+C) (n : ℕ) :
    0 ≤ bound a L C n := by
  have hi := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : 0 < (n:ℝ)+1) (by linarith : (n:ℝ)+1 ≤ n+2)) hL
  exact div_nonneg (by linarith [h n]) (by positivity)

private theorem step (a : ℕ → ℝ) {L C : ℝ} (hL : 0 ≤ L)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n:ℝ)+1)+C) (n : ℕ) :
    a n/((n:ℝ)+1)+bound a L C (n+1) ≤ bound a L C n := by
  let x := (n:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 0 < x+1 := by linarith
  have hx2 : 0 < x+2 := by linarith
  have hlog : Real.log (x+2)-Real.log (x+1) ≤ 1/(x+1) := by
    rw [← Real.log_div hx2.ne' hx1.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx2 hx1)).trans_eq
    field_simp
    <;> ring
  have hS : prefixSum a (n+1) ≤ L*Real.log (x+1)+C := by
    simpa only [x,Nat.cast_add,Nat.cast_one] using h (n+1)
  have hinc : x*(Real.log (x+2)-Real.log (x+1)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hlog hx.le).trans
    rw [mul_one_div,div_le_one hx1]
    linarith
  have hprod := mul_le_mul_of_nonneg_left hinc hL
  rw [prefixSum_succ] at hS
  unfold bound
  push_cast
  rw [show (n:ℝ)+2 = x+1 by dsimp [x]; ring]
  change a n/x+(C+L*Real.log (x+2)+L-prefixSum a (n+1))/(x+1) ≤
    (C+L*Real.log (x+1)+L-prefixSum a n)/x
  rw [prefixSum_succ]
  field_simp [hx.ne',hx1.ne']
  nlinarith only [hS,hprod]

theorem finite_tail (a : ℕ → ℝ) {L C : ℝ} (hL : 0 ≤ L)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n:ℝ)+1)+C) (N M : ℕ) :
    (∑ j ∈ Finset.range M, a (j+N)/(((j+N:ℕ):ℝ)+1)) + bound a L C (M+N) ≤ bound a L C N := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.succ_add]
    have hstep := step a hL h (m+N)
    linarith only [ih,hstep]

/-- The full nonnegative harmonic tail retains a subtraction for the actual
observed prefix mass. At N=0 the statement gives the global logarithmic bound. -/
theorem tsum_tail (a : ℕ → ℝ) {L C : ℝ} (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n:ℝ)+1)+C) (N : ℕ) :
    (∑' j, a (j+N)/(((j+N:ℕ):ℝ)+1)) ≤ bound a L C N := by
  have hp (M : ℕ) : ∑ j ∈ Finset.range M, a (j+N)/(((j+N:ℕ):ℝ)+1) ≤ bound a L C N := by
    linarith only [finite_tail a hL h N M,bound_nonneg a hL h (M+N)]
  have hsum := summable_of_sum_range_le (fun j => div_nonneg (ha (j+N)) (by positivity))
    (c := bound a L C N) hp
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hp)

end RiemannResearch.Analysis.HarmonicTail

namespace RiemannResearch.RH.Pareto.OccupationLaw
open RiemannResearch.Analysis MellinFrequency MellinSpectralMass MellinOccupations PositiveOccupations

/-- The omitted spatial mass, including the observed-prefix improvement. -/
theorem harmonic_local_tail_rate (B : Set ℝ) [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    (∑' j, harmonicOccupation (j+N)*localMellinModeMass B (j+N)) ≤
      ((4*Real.log ((N:ℝ)+2)+260)*frequencyMeasure.real B-prefixSum (localMellinModeMass B) N)/((N:ℝ)+1) := by
  have h := HarmonicTail.tsum_tail (localMellinModeMass B)
    (localMellinModeMass_nonneg B) (by positivity : 0 ≤ 4*frequencyMeasure.real B)
    (local_mode_prefix_log_bound B) N
  have he : (∑' j, harmonicOccupation (j+N)*localMellinModeMass B (j+N)) =
      ∑' j, localMellinModeMass B (j+N)/(((j+N:ℕ):ℝ)+1) := by
    apply tsum_congr
    intro j
    simp [harmonicOccupation,div_eq_mul_inv,mul_comm]
  rw [he]
  exact h.trans_eq (by unfold HarmonicTail.bound; ring)

/-- A certified numerical bound for the trace norm of the actual discarded harmonic compression. -/
theorem harmonic_window_traceNorm_rate (B : Set ℝ) [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    HilbertNuclear.traceNorm (harmonicCompression B - head harmonicOccupation B N) ≤
      ENNReal.ofReal (((4*Real.log ((N:ℝ)+2)+260)*frequencyMeasure.real B-prefixSum (localMellinModeMass B) N)/((N:ℝ)+1)) := by
  rw [harmonic_window_tail]
  exact ENNReal.ofReal_le_ofReal (harmonic_local_tail_rate B N)

end RiemannResearch.RH.Pareto.OccupationLaw
