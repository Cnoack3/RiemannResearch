import RiemannResearch.Analysis.UnitProbeSineModes
import RiemannResearch.Analysis.UnitProbeFiniteRank
import RiemannResearch.Analysis.UnitProbeFredholmEnergy
import RiemannResearch.Analysis.UnitProbeTraceJensen
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.UnitProbeWeightedFredholm
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.SineBandDiagonalization
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Evaluation of the sine target of the unit Mellin energy

Only the ordinary point process witness is required for the expectation.
The spectral data are constructed from the symmetric Fourier band.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm

theorem modes_exist (s : Finset Center) : Nonempty (SineModes s) := by
  obtain ⟨v, hc, hu, hk, he⟩ := SineSampling.diagonalize (symbol s) (symbol_int s)
  exact ⟨⟨v, hc, hu, hk, he⟩⟩

def sineModes (s : Finset Center) := Classical.choice (modes_exist s)

def sineBand (sine : SineProcessExists) (s : Finset Center) : BandData sine s :=
  (sineModes s).toBandData sine

def sinePower (s : Finset Center) := powerTrace s (sineModes s).density

theorem weighted_product (sine : SineProcessExists) (s : Finset Center) :
    HasProd (fun i => 1 - (sineModes s).eigen i) (sineTest sine s) :=
  (sineModes s).spectral_product sine

theorem sinePower_bounds (s : Finset Center) {k : ℕ} (hk : 0 < k) :
    0 ≤ sinePower s k ∧ sinePower s k ≤ moment s k := by
  let D := (sineModes s).toMinorData
  exact ⟨tsum_nonneg (fun i => pow_nonneg (integral_nonneg
    (fun x => mul_nonneg (symbol_nonneg s x) (D.nonneg i x))) k),
    (compression_power_trace (symbol_int s) (symbol_nonneg s)
      (fun x => (symbol_le s x).trans (cap_lt_one s).le)
      D.int D.nonneg D.normalized D.resolution hk).2⟩

theorem sinePower_two (s : Finset Center) : sinePower s 2 = sineTraceTwo s :=
  (sineModes s).kernel_trace

theorem determinant_log (sine : SineProcessExists) (s : Finset Center) :
    Summable (logTerm (sinePower s)) ∧
      sineTest sine s = Real.exp (-(∑' n, logTerm (sinePower s) n)) :=
  ⟨(sineBand sine s).trace_summable, (sineBand sine s).fredholm⟩

theorem determinant_interval (sine : SineProcessExists) (s : Finset Center) (N : ℕ) :
    Real.exp (-logPartial (sinePower s) N - logError s N) ≤ sineTest sine s ∧
    sineTest sine s ≤ Real.exp (-logPartial (sinePower s) N) :=
  (sineBand sine s).certified_test N

theorem determinant_singleton (sine : SineProcessExists) (q : Center) (N : ℕ) :
    (∑' n, logTerm (sinePower {q}) n) - logPartial (sinePower {q}) N ≤
    moment {q} 1 * (1 - Real.exp (-1 / Real.pi)) ^ N / ((N : ℝ)+1) *
      Real.exp (1 / Real.pi) :=
  BandData.single_center (sineBand sine {q}) N

theorem target_bounds (sine : SineProcessExists) (s : Finset Center) :
    Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ≤
      sineTest sine s - baseline s ^ 2 ∧
    sineTest sine s - baseline s ^ 2 ≤
      Real.exp (-moment s 1 - sineTraceTwo s / 2) - Real.exp (-(s.card : ℝ)) := by
  refine ⟨(sineBand sine s).energy_enclosure.1, ?_⟩
  have he : baseline s ^ 2 = Real.exp (-(s.card : ℝ)) := by
    rw [baseline, sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine sub_le_sub ?_ (le_refl _)
  let B := sineBand sine s
  have ht := B.trace_summable.sum_le_tsum {0,1} (fun n _ => (B.terms n).1)
  rw [B.fredholm, Real.exp_le_exp]
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at ht
  simp only [logTerm, Nat.cast_one, Nat.cast_zero, zero_add, div_one,
    show 1+1 = (2:ℕ) by rfl, show (1:ℝ)+1 = 2 by norm_num, B.second, B.trace_one] at ht
  unfold logTerm
  linarith

theorem target_positive (sine : SineProcessExists) {s : Finset Center} (hs : s.Nonempty) :
    0 < sineTest sine s - baseline s ^ 2 :=
  (sineBand sine s).positive_target hs

end RiemannResearch.Analysis.UnitProbe

end

/-!
# The arithmetic convergence question with a deterministic integral target

Existence of the sine process is needed to compare the targets.
Convergence for the zeta ordinates is still a separate assertion.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm
open VoidAverage

/-- This target is defined without any choice of process. -/
def fredholmEnergy (s : Finset Center) :=
  (∑' k, fredholmTerm s k) - Real.exp (-(s.card : ℝ))

theorem energy_target (sine : SineProcessExists) (s : Finset Center) :
    sineTest sine s - baseline s ^ 2 = fredholmEnergy s := by
  rw [fredholmEnergy, (weighted_fredholm sine s).tsum_eq, baseline, sq, ← Real.exp_add]
  congr 2
  ring

theorem fredholmEnergy_positive (sine : SineProcessExists) {s : Finset Center}
    (hs : s.Nonempty) : 0 < fredholmEnergy s := by
  rw [← energy_target sine]
  exact target_positive sine hs

theorem energyLimit_iff_fredholm (sine : SineProcessExists) :
    EnergyLimit sine ↔ ∀ s, Tendsto (mellinEnergy s) atTop (𝓝 (fredholmEnergy s)) := by
  unfold EnergyLimit
  simp_rw [energy_target sine]

theorem unit_iff_fredholm_energy (rh : RiemannHypothesis) (sine : SineProcessExists) :
    UnitLimit (ordinarySine sine) ↔
      ∀ s, Tendsto (mellinEnergy s) atTop (𝓝 (fredholmEnergy s)) :=
  (unit_iff_mellin_energy rh sine).trans (energyLimit_iff_fredholm sine)

theorem unit_excludes_vanishing (rh : RiemannHypothesis) (sine : SineProcessExists)
    (hu : UnitLimit (ordinarySine sine)) {s : Finset Center} (hs : s.Nonempty) :
    ¬ Tendsto (mellinEnergy s) atTop (𝓝 0) :=
  (sineBand sine s).energy_cannot_vanish hs ((unit_iff_mellin_energy rh sine).mp hu)

end RiemannResearch.Analysis.UnitProbe

end

/-!
# Signed error of the sine Fredholm partial sums

Use the product recursion for finite spectra and then pass to limits.
N is the first omitted order, including the case N = 0.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm
open VoidAverage

private theorem minor_insert (u : ℕ → ℝ) {F : Finset ℕ} {j : ℕ}
    (hj : j ∉ F) (k : ℕ) :
    signedMinor u (insert j F) (k+1) =
      signedMinor u F (k+1) - u j * signedMinor u F k := by
  simp only [signedMinor, exteriorMass_insert u hj k, pow_succ]
  ring

private theorem finite_signed (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (F : Finset ℕ) (N : ℕ) :
    0 ≤ (-1 : ℝ)^N * ((∏ i ∈ F, (1 - u i)) -
      ∑ k ∈ Finset.range N, signedMinor u F k) := by
  induction F using Finset.induction_on generalizing N with
  | empty =>
    cases N with
    | zero => simp
    | succ n =>
      have he (k : ℕ) : (∅ : Finset ℕ).powersetCard (k+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [Finset.sum_range_succ']
      simp [signedMinor, exteriorMass, he, Finset.powersetCard_zero]
  | @insert j F hj ih =>
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul]
      exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hu i).2
    | succ n =>
      have he : (∑ k ∈ Finset.range (n+1), signedMinor u (insert j F) k) =
          (∑ k ∈ Finset.range (n+1), signedMinor u F k) -
            u j * ∑ k ∈ Finset.range n, signedMinor u F k := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (signedMinor u F)]
        simp_rw [minor_insert u hj, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show signedMinor u (insert j F) 0 = signedMinor u F 0 by
          simp [signedMinor, exteriorMass, Finset.powersetCard_zero]]
        ring
      rw [he, Finset.prod_insert hj]
      have h := add_nonneg (ih (n+1)) (mul_nonneg (hu j).1 (ih n))
      rw [pow_succ] at h ⊢
      refine h.trans_eq ?_
      ring

theorem remainder_nonneg (sine : SineProcessExists) (s : Finset Center) (N : ℕ) :
    0 ≤ (-1 : ℝ)^N * (sineTest sine s - fredholmPartial s N) := by
  let D := sineModes s
  have hu (i : ℕ) : 0 ≤ D.eigen i ∧ D.eigen i ≤ 1 :=
    ⟨((D.toBandData sine).eigen_bounds i).1, ((D.toBandData sine).eigen_bounds i).2.le⟩
  have hp : Tendsto (fun F : Finset ℕ => ∏ i ∈ F, (1 - D.eigen i)) atTop
      (𝓝 (sineTest sine s)) := D.spectral_product sine
  have hs : Tendsto (fun F => ∑ k ∈ Finset.range N, signedMinor D.eigen F k)
      atTop (𝓝 (fredholmPartial s N)) :=
    tendsto_finsetSum _ (fun k _ => D.minor_limit k)
  exact ge_of_tendsto ((hp.sub hs).const_mul ((-1 : ℝ)^N))
    (Eventually.of_forall fun F => finite_signed D.eigen hu F N)

theorem signed_remainder (sine : SineProcessExists) (s : Finset Center) (N : ℕ) :
    0 ≤ (-1 : ℝ)^N * (sineTest sine s - fredholmPartial s N) ∧
    (-1 : ℝ)^N * (sineTest sine s - fredholmPartial s N) ≤
      (s.card : ℝ)^N / N.factorial := by
  refine ⟨remainder_nonneg sine s N, ?_⟩
  have h := remainder_nonneg sine s (N+1)
  rw [fredholmPartial, Finset.sum_range_succ, pow_succ] at h
  have hb : (-1 : ℝ)^N * fredholmTerm s N ≤ (s.card : ℝ)^N / N.factorial := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, norm_mul]
    simpa using factorial_bound s N
  unfold fredholmPartial
  linarith

theorem signed_singleton (sine : SineProcessExists) (q : Center) (N : ℕ) :
    0 ≤ (-1 : ℝ)^N * (sineTest sine {q} - fredholmPartial {q} N) ∧
    (-1 : ℝ)^N * (sineTest sine {q} - fredholmPartial {q} N) ≤ 1 / (N.factorial : ℝ) := by
  simpa using signed_remainder sine {q} N

end RiemannResearch.Analysis.UnitProbe

end
