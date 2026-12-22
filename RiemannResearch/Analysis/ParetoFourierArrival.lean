/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoSummableNoise
import RiemannResearch.Analysis.ParetoFourierTwins
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.ParetoRHPrimeGap
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.NumberTheory.PrimeGapProviders
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Pareto arrival energy and inverse Fourier coefficients

The waveform of arrival ratios contains the exact prime-pair waveform
plus a remainder with a finite total squared norm over all positive
integer frequencies. All inverse coefficients retain their starting sites.
-/

noncomputable section
open Finset Filter MeasureTheory AddCircle
open scoped Topology

namespace RiemannResearch.Analysis.ParetoFourierTwins
open PrimeWordSampling FMZBands
open ParetoTwin (arrival squareTerm offTwin offTwin_nonneg summable_offTwin)
local notation "ν" => (@AddCircle.haarAddCircle 1 inferInstance)

def amp (n : ℕ) : ℝ :=
  if 7 ≤ n ∧ n % 2 = 1 then (arrival n : ℝ) / n else 0

def residueAmp (n : ℕ) : ℝ :=
  if n.Prime ∧ (n + 2).Prime then 0 else amp n

theorem amp_twin {n : ℕ} (hn : 7 ≤ n) (hp : n.Prime) (hq : (n + 2).Prime) :
    amp n = 1 := by
  have ho := ParetoRHPrimeGap.odd_prime (by omega) hp
  have hpos : 0 < n := by omega
  rw [amp, if_pos ⟨hn,ho⟩, (ParetoTwin.arrival_eq_iff hn ho).mpr ⟨hp,hq⟩, div_self (by positivity)]

theorem inverse_arrival_iff {I : Finset ℕ} {n : ℕ} (hi : n ∈ I) (hn : 7 ≤ n) :
    fourierCoeff (wave I amp) (n:ℤ) = 1 ↔ n.Prime ∧ (n + 2).Prime := by
  rw [wave_coeff _ _ hi, Complex.ofReal_eq_one]
  constructor
  · intro h
    unfold amp at h
    split at h
    next he =>
      have hpos : 0 < n := by omega
      rw [div_eq_iff (by positivity : (n:ℝ) ≠ 0), one_mul] at h
      exact (ParetoTwin.arrival_eq_iff hn he.2).mp (by exact_mod_cast h)
    next => norm_num at h
  · exact fun h => amp_twin hn h.1 h.2

theorem residue_square (n : ℕ) : residueAmp n ^ 2 = offTwin n := by
  unfold residueAmp offTwin squareTerm amp
  split_ifs <;> norm_num

theorem amplitude_split {n : ℕ} (hn : 7 ≤ n) :
    amp n = primeBit n * primeBit (n + 2) + residueAmp n := by
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · rw [amp_twin hn hp hq]
      simp [residueAmp,primeBit,hp,hq]
    · simp [residueAmp,primeBit,hq]
  · simp [residueAmp,primeBit,hp]

theorem wave_error {I : Finset ℕ} {N R : ℕ} (h : Valid I N R (fun _ => 1))
    (hI : ∀ n ∈ I, 7 ≤ n) (a : ℕ → ℝ) :
    wave I amp - signal I N R a (fun _ => 1) = wave I residueAmp := by
  rw [signal_eq h]
  funext t
  rw [Pi.sub_apply, wave, wave, wave, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [amplitude_split (hI n hn), one_mul, Complex.ofReal_add, add_mul, add_sub_cancel_left]

theorem inverse_error {I : Finset ℕ} {N R n : ℕ} (h : Valid I N R (fun _ => 1))
    (hI : ∀ m ∈ I, 7 ≤ m) (a : ℕ → ℝ) (hn : n ∈ I) :
    fourierCoeff (wave I amp - signal I N R a (fun _ => 1)) (n:ℤ) =
      if n.Prime ∧ (n + 2).Prime then 0 else (amp n : ℂ) := by
  rw [wave_error h hI, wave_coeff _ _ hn, residueAmp]
  split <;> simp

theorem exact_error {I : Finset ℕ} {N R : ℕ} (h : Valid I N R (fun _ => 1))
    (hI : ∀ n ∈ I, 7 ≤ n) (a : ℕ → ℝ) :
    (∫ t, ‖wave I amp t - signal I N R a (fun _ => 1) t‖ ^ 2 ∂ν) =
      ∑ n ∈ I, offTwin n := by
  change (∫ t, ‖(wave I amp - signal I N R a (fun _ => 1)) t‖ ^ 2 ∂ν) = _
  rw [wave_error h hI a, FMZBands.parseval]
  simp only [residue_square]

theorem energy_identity {I : Finset ℕ} {N R : ℕ} (h : Valid I N R (fun _ => 1))
    (hI : ∀ n ∈ I, 7 ≤ n) (a : ℕ → ℝ) :
    rowEnergy I amp =
      (∫ t, ‖signal I N R a (fun _ => 1) t‖ ^ 2 ∂ν) + ∑ n ∈ I, offTwin n := by
  rw [rowEnergy,FMZBands.parseval,signal_parseval h,mass,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · rw [amp_twin (hI n hn) hp hq]
      simp [primeBit,offTwin,hp,hq]
    · rw [← residue_square]
      simp [primeBit,residueAmp,hq]
  · rw [← residue_square]
    simp [primeBit,residueAmp,hp]

theorem power_split {I : Finset ℕ} {N R : ℕ} (h : Valid I N R (fun _ => 1))
    (hI : ∀ n ∈ I, 7 ≤ n) (a : ℕ → ℝ) :
    let u := lower N R a (fun _ => 1)
    let v := upper N R a (fun _ => 1)
    power I u v halfTurn - power I u v 0 =
      4 * (rowEnergy I amp - ∑ n ∈ I, offTwin n) := by
  dsimp only
  rw [half_turn_exact h, energy_identity h hI a, add_sub_cancel_right, signal_parseval h]
  simp

/-- One error bound works for every finite set in a tail, every admissible
screen and every coefficient vector. -/
theorem uniform_tail {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ I : Finset ℕ, (∀ n ∈ I, M < n) →
      ∀ (N R : ℕ) (a : ℕ → ℝ), Valid I N R (fun _ => 1) →
        (∫ t, ‖wave I amp t - signal I N R a (fun _ => 1) t‖ ^ 2 ∂ν) < ε := by
  have hs := summable_offTwin.hasSum
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    (hs.eventually (lt_mem_nhds (sub_lt_self _ he)))
  refine ⟨max 6 (s.sup id),?_⟩
  intro I hI N R a h
  have h₀ (n : ℕ) (hn : n ∈ I) : 7 ≤ n := by
    have := hI n hn
    omega
  rw [exact_error h h₀ a]
  have hd : Disjoint s I := disjoint_left.mpr fun n hn hm => by
    have h₁ : n ≤ s.sup id := le_sup (f := id) hn
    have h₂ := hI n hm
    omega
  have hu := summable_offTwin.sum_le_tsum (s ∪ I) (fun n _ => offTwin_nonneg n)
  rw [sum_union hd] at hu
  have hlow : (∑' n, offTwin n) - ε < ∑ n ∈ s, offTwin n := hs s le_rfl
  linarith

theorem infinite_iff_fourier :
    (∀ M : ℕ, ∃ i ≥ M, RiemannResearch.NumberTheory.PrimeGapProviders.gap i = 2) ↔
      ¬ Summable (fun n => amp n ^ 2) := by
  rw [← ParetoRHPrimeGap.cofinal_gap_iff, ParetoTwin.equation_three_iff]
  constructor
  · intro h hs
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    obtain ⟨n,hn,hp,hq⟩ := h (max 7 M)
    have ht : amp n ^ 2 < 1 := hM n (by omega)
    rw [amp_twin (by omega) hp hq,one_pow] at ht
    exact lt_irrefl _ ht
  · intro h
    by_contra hf
    obtain ⟨M,hm⟩ := not_forall.mp hf
    apply h
    rw [← summable_nat_add_iff (M+1)]
    have hs := (summable_nat_add_iff (M+1)).mpr summable_offTwin
    refine hs.congr fun n => ?_
    rw [← residue_square, residueAmp, if_neg]
    intro hp
    exact hm ⟨n+(M+1),by omega,hp⟩

theorem infinite_iff_unbounded :
    (∀ M : ℕ, ∃ i ≥ M, RiemannResearch.NumberTheory.PrimeGapProviders.gap i = 2) ↔
      ∀ B : ℝ, ∃ N : ℕ, B < rowEnergy (range N) amp := by
  rw [infinite_iff_fourier]
  constructor
  · intro h B
    by_contra! hb
    apply h
    apply summable_of_sum_le (c := B) (fun _ => sq_nonneg _)
    intro s
    have hs : s ⊆ range (s.sup id + 1) := fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    simpa only [rowEnergy, FMZBands.parseval] using hb (s.sup id + 1)
  · intro h hs
    obtain ⟨N,hN⟩ := h (∑' n, amp n ^ 2)
    rw [rowEnergy, FMZBands.parseval] at hN
    exact hN.not_ge (hs.sum_le_tsum (range N) fun _ _ => sq_nonneg _)

open RiemannResearch.NumberTheory.PrimeGapProviders
open ParetoRHPrimeGap
open Zeta23

theorem dyadic_gap_energy {X R : ℕ} (hx : 2 ≤ X) (hr : R ≤ X) (a : ℕ → ℝ) :
    (∫ t, ‖signal (Ioc X (2*X)) (2*X+2) R a (fun _ => 1) t‖ ^ 2 ∂ν) =
      ((gapIndices X).card : ℝ) := by
  rw [dyadic_inverse_energy (by omega) hr]
  change ((starts X).card : ℝ) = _
  rw [← gap_bijection hx, card_image_of_injective _ prime_strictMono.injective]

theorem dyadic_arrival {X : ℕ} (hx : 6 ≤ X) :
    rowEnergy (Ioc X (2*X)) amp = ParetoTwin.energy X := by
  rw [rowEnergy,FMZBands.parseval,ParetoTwin.energy,ParetoTwin.block,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have h7 : 7 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  by_cases ho : n % 2 = 1 <;> simp [amp,h7,ho]

/-- The two Fourier energies give the actual number of gap-two starts,
uniformly over all screen coefficients and all deleted heights. -/
theorem fourier_gap_RH (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, (X:ℝ)^4 ≤ T → ∀ (z : ℝ) (R : ℕ), R ≤ X →
      ∀ a : ℕ → ℝ,
      let m := (X:ℝ) * TiltedPrimeOrdinate.signal TiltedPrimeOrdinate.twin X T z / (Real.log X)^2
      ⌊m + 1/2⌋₊ = (gapIndices X).card ∧
      (∫ t, ‖signal (Ioc X (2*X)) (2*X+2) R a (fun _ => 1) t‖ ^ 2 ∂ν) =
        (⌊m + 1/2⌋₊ : ℝ) ∧
      ⌊rowEnergy (Ioc X (2*X)) amp⌋₊ = ⌊m + 1/2⌋₊ := by
  filter_upwards [count_from_ordinates_RH rh, eventually_ge_atTop 6] with X h hx
  intro T ht z R hr a
  dsimp only
  obtain ⟨h₁,h₂⟩ := h T ht z
  rw [dyadic_arrival hx, dyadic_gap_energy (by omega) hr a]
  exact ⟨h₁,congrArg (fun k : ℕ => (k:ℝ)) h₁.symm,h₂.symm⟩

end RiemannResearch.Analysis.ParetoFourierTwins
