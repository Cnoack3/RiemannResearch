import RiemannResearch.Analysis.ConreyBaluyotMeanSquareCutoff
import RiemannResearch.Analysis.ZetaDyadicPolynomialMean
import RiemannResearch.Analysis.ZetaEulerTailPlancherel

/-! # The shortened endpoint grid with the plain zeta input discharged
The unconditional Mellin–Plancherel estimate for the sawtooth remainder
and the translated Dirichlet polynomial mean give the required uniform
plain mean square. The mollified excess on the shorter grid remains the
arithmetic input to the endpoint density theorem. -/

noncomputable section
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

theorem plainDyadicZetaMeanSquare_proved : PlainDyadicZetaMeanSquare := by
  obtain ⟨C,hC,htail⟩ := exists_zetaEuler_tail_dyadic_L2
  exact plainZeta_dyadic_mean_of_eulerTail hC htail

theorem gridTransitionMoment_iff_shortLambertCutoff {θ ε A : ℝ}
    (hθ : 0≤θ) (hθ' : θ≤1) (hA : 0≤A) :
    GridTransitionMoment θ ε A ↔
      GridMomentAtCutoff θ ε A (fun S σ => plainMeanLambertCap θ σ S) :=
  gridTransitionMoment_iff_plainMeanLambertCutoff hθ hθ' hA plainDyadicZetaMeanSquare_proved

theorem uniformSelbergDensity_eightSevenths_of_shortLambertGrid {ε A : ℝ}
    (hε : 0≤ε) (hA : 0≤A)
    (hm : GridMomentAtCutoff (4/7) ε A (fun S σ => plainMeanLambertCap (4/7) σ S)) :
    UniformSelbergDensity (8/7) :=
  uniformSelbergDensity_eightSevenths_of_plainMeanLambertCutoff hε hA plainDyadicZetaMeanSquare_proved hm

#print axioms plainDyadicZetaMeanSquare_proved
#print axioms gridTransitionMoment_iff_shortLambertCutoff
#print axioms uniformSelbergDensity_eightSevenths_of_shortLambertGrid
end RiemannResearch.Analysis.ConreyBaluyot
