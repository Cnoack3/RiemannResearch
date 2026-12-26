import Lean.Util.CollectAxioms
import RiemannResearch.RH.ParetoSineDistinct
import RiemannResearch.RH.ParetoMultiPalm
import RiemannResearch.RH.ParetoUnitBandKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Exact local Mellin readout

Source: the local inversion in GramFredholmWindow.md, 26 December 2026.
The unit band calculation follows ParetoSineDistinct. The coefficient
vector may be signed or complex. No asymptotic conditioning assumption
or prime-pair estimate is needed.
-/

namespace RiemannResearch.RH.Pareto.ResidueMellin.LocalGram
noncomputable section
open RiemannResearch.RH.Pareto.SpectralObstruction

variable {ι : Type*}

def freq (y : ℝ) (n : ι → ℕ) (i : ι) : ℝ :=
  y * Real.log ((n i : ℝ) / y)

theorem freq_injective {y : ℝ} {n : ι → ℕ}
    (hy : 0 < y) (hn : ∀ i, 0 < n i) (hi : Function.Injective n) :
    Function.Injective (freq y n) := by
  intro i j hij
  have hp (k : ι) : 0 < (n k : ℝ) / y :=
    div_pos (Nat.cast_pos.mpr (hn k)) hy
  have h : (n i : ℝ) / y = (n j : ℝ) / y :=
    Real.log_injOn_pos (hp i) (hp j) (mul_left_cancel₀ hy.ne' hij)
  have h' : (n i : ℝ) / y * y = (n j : ℝ) / y * y := congrArg (fun u : ℝ => u * y) h
  simp only [div_mul_cancel₀ _ hy.ne'] at h'
  exact hi (Nat.cast_injective h')

def phase (x t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x * t)

theorem band_pair (x y : ℝ) :
    (∫ t in -(1 : ℝ) / 2..1 / 2, starRingEnd ℂ (phase x t) * phase y t) =
      sineEntry x y := by
  have he (t : ℝ) : starRingEnd ℂ (phase x t) * phase y t =
      Complex.exp ((-2 * (Real.pi * (x-y) : ℝ) * Complex.I) * t) := by
    rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [he]
  simpa [unitBandKernel, sineEntry, neg_div] using unitBandKernel_eq 0 (x-y)

variable [Fintype ι]

def signal (z : ι → ℝ) (a : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i, a i * phase (z i) t

def probe (z : ι → ℝ) (U : ℝ → ℂ) (i : ι) : ℂ :=
  ∫ t in -(1 : ℝ) / 2..1 / 2, starRingEnd ℂ (phase (z i) t) * U t

theorem probe_signal (z : ι → ℝ) (a : ι → ℂ) :
    probe z (signal z a) = (sample sineEntry z z).mulVec a := by
  funext i
  have hf (t : ℝ) : starRingEnd ℂ (phase (z i) t) * signal z a t =
      ∑ j, a j * (starRingEnd ℂ (phase (z i) t) * phase (z j) t) := by
    rw [signal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  unfold probe
  simp_rw [hf]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, band_pair]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro j _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

variable [DecidableEq ι]

def decode (z : ι → ℝ) (U : ℝ → ℂ) : ι → ℂ :=
  ((sample sineEntry z z)⁻¹).mulVec (probe z U)

theorem decode_signal {z : ι → ℝ} (hz : Function.Injective z) (a : ι → ℂ) :
    decode z (signal z a) = a := by
  have h := isUnit_iff_ne_zero.mpr (sine_sample_det_ne_zero hz)
  rw [decode, probe_signal, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

def readout (y : ℝ) (n : ι → ℕ) (a : ι → ℂ) : ι → ℂ :=
  decode (freq y n) (signal (freq y n) a)

theorem recover (y : ℝ) (n : ι → ℕ) (a : ι → ℂ)
    (hy : 0 < y) (hn : ∀ i, 0 < n i) (hi : Function.Injective n) :
    readout y n a = a :=
  decode_signal (freq_injective hy hn hi) a

end
end RiemannResearch.RH.Pareto.ResidueMellin.LocalGram

run_cmd do
  for decl in [``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.freq_injective,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.band_pair,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.probe_signal,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.decode_signal,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.recover] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
