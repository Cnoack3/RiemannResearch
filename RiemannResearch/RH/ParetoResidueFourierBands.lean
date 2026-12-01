import RiemannResearch.Analysis.UnitBandProjection
import RiemannResearch.RH.ParetoResidueMovingSineLimit
import Mathlib.Tactic.Ring

/-! # The two auxiliary Mellin limits as Fourier projections

Under negative-exponential synthesis the fixed-center limit uses frequencies
in [0,1]. The square-period moving-center limit uses [1,2]. -/

noncomputable section
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.UnitBand SpectralObstruction

theorem fixedCenter_kernel_eq_unitBand (x y : ℝ) :
    logPhaseKernel (2*Real.pi*(x-y)) = kernel (1/2) (x-y) := by
  rw [kernel_eq_phase_sinc, logPhaseKernel, show 2*Real.pi*(x-y)/2 = Real.pi*(x-y) by ring]
  congr 2
  push_cast
  ring

theorem movingCenter_kernel_eq_unitBand (x y : ℝ) :
    squarePeriodSineKernel x y = kernel (3/2) (x-y) := by
  rw [squarePeriodSineKernel_eq, kernel_eq_phase_sinc]
  congr 2
  push_cast
  ring

end RiemannResearch.RH.Pareto.ResidueMellin
