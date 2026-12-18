import RiemannResearch.RH.ParetoMultiPalm
import RiemannResearch.RH.ParetoLCMModeTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Finite-mode deletion via polarization

Source: RUNNING_LCM_PALM_LIMIT.md, variational argument on two exponentials.
For higher multiplicity the scalar hypothesis below concerns four combined
evaluations, not just individual diagonal entries.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open SparseComposite QFullDivisorProjection MeasureTheory Set

def bandMode (k : ℕ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) *
    ∫ t in Icc (-(1 : ℝ) / 2) (1 / 2), (centeredShiftedLegendre k t : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * x * t * Complex.I)

def modeKernel (m : ℕ) (x y : ℝ) : ℂ :=
  sineEntry x y - ∑ k ∈ Finset.range m, bandMode k x * starRingEnd ℂ (bandMode k y)

def probeEnergy (K : ℝ → ℝ → ℂ) (x y : ℝ) (u : ℂ) : ℂ :=
  K x x + u * K x y + starRingEnd ℂ u * (K y x + u * K y y)

theorem probeEnergy_legal (N : ℕ) (c x y : ℝ) (u : ℂ) :
    probeEnergy (centeredLegal N c) x y u =
      (↑(‖(complexLegalClassSpace N).starProjection
        (centeredVector N c x + u • centeredVector N c y)‖ ^ 2) : ℂ) := by
  have he (v : ClassFiber N) :
      (↑(‖v‖^2) : ℂ) = ⟪v, v⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rfl
  rw [he]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, probeEnergy, centeredLegal]
  <;> ring

def recoverEntry (a b c d : ℂ) : ℂ :=
  ((a - b) - Complex.I * (c - d)) / 4

theorem recoverEntry_eq (K : ℝ → ℝ → ℂ) (x y : ℝ) :
    recoverEntry (probeEnergy K x y 1) (probeEnergy K x y (-1))
      (probeEnergy K x y Complex.I) (probeEnergy K x y (-Complex.I)) = K x y := by
  simp only [probeEnergy, recoverEntry, map_one, map_neg, Complex.conj_I]
  linear_combination (-(K x y) / 2 + K y x / 2) * Complex.I_sq

def ModeProbeLimit (c : ℝ) (m : ℕ) : Prop :=
  ∀ x y : ℝ, ∀ u ∈ ({1,-1,Complex.I,-Complex.I} : Set ℂ),
    Tendsto (fun j => probeEnergy (centeredLegal (compositeIndex j) c) x y u)
      atTop (𝓝 (probeEnergy (modeKernel m) x y u))

theorem lcm_mode_full {c : ℝ} {m : ℕ} (h : ModeProbeLimit c m) (x y : ℝ) :
    Tendsto (fun j => centeredLegal (compositeIndex j) c x y)
      atTop (𝓝 (modeKernel m x y)) := by
  have ha := (h x y 1 (by simp)).sub (h x y (-1) (by simp))
  have hb := (h x y Complex.I (by simp)).sub (h x y (-Complex.I) (by simp))
  have hc := (ha.sub (hb.const_mul Complex.I)).div_const 4
  have he (K : ℝ → ℝ → ℂ) := recoverEntry_eq K x y
  unfold recoverEntry at he
  simpa only [he] using hc

theorem lcm_mode_det {c : ℝ} {m : ℕ} (h : ModeProbeLimit c m)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    Tendsto (fun j => (sample (centeredLegal (compositeIndex j) c) w w).det)
      atTop (𝓝 (sample (modeKernel m) w w).det) :=
  sample_det_limit (lcm_mode_full h) w w

end RiemannResearch.RH.Pareto.ResidueMellin
