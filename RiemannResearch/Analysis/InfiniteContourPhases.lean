import RiemannResearch.Analysis.SignedPhaseCollisions
import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.TwinDivisorContourJumps
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Infinite signed contour phases at a single site

Source: user's request on orthogonality, regularity and infinite heights.
Take the contour exhaustion to infinity under the signed Fourier integral.
The density has both signs. A near collision of one pair of phases in (J)
can coexist with a vanishing full integral, even at a prime start.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Finset
open scoped Topology
namespace RiemannResearch.Analysis.InfiniteContourPhases
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open SignedJumpRigidity ParetoCharacterTrace TwinDivisorProgressions
open TentSpectralPairing (wave wave_norm)
open TwinPowerTransfer
open TwinDelta (delta down down_sum down_eq bit packet_down)
open CalibratedTwins (Twins count count_iff)

variable {q : ℕ} [NeZero q]

/-- Take the signed limit first, retaining the modulus at the companion. -/
def argument (q n : ℕ) := (n : ℝ) * (siteTarget q (n+2) - siteTarget 1 n)

def limitPhase (q n : ℕ) (ξ : ℝ) := wave ξ (argument q n - 2)

def signal (q n : ℕ) (ξ : ℝ) := limitPhase q n ξ * (density ξ : ℂ)

def finiteSignal (g : GRH) (χ : Char q) (n j : ℕ) (ξ : ℝ) :=
  phase g χ n j ξ * (density ξ : ℂ)

theorem signed_limit (g : GRH) (χ : Char q) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (signed g χ n) atTop (𝓝 (argument q n)) :=
  ((siteReading_limit g χ (by omega : 3 ≤ n+2)).sub
    (siteReading_limit g (1 : Char 1) hn)).const_mul _

theorem phase_limit (g : GRH) (χ : Char q) {n : ℕ} (hn : 3 ≤ n) (ξ : ℝ) :
    Tendsto (fun j => phase g χ n j ξ) atTop (𝓝 (limitPhase q n ξ)) := by
  have hc : Continuous (fun t => wave ξ (t-2)) := by unfold wave; fun_prop
  simp only [phase_eq,limitPhase]
  exact (hc.tendsto _).comp (signed_limit g χ hn)

theorem norm_signal (q n : ℕ) (ξ : ℝ) : ‖signal q n ξ‖ = ‖(density ξ : ℂ)‖ := by
  rw [signal,limitPhase,norm_mul,wave_norm,one_mul]

/-- Strong convergence through the sign-changing Fourier density. -/
theorem signal_L1 (g : GRH) (χ : Char q) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun j => ∫ ξ : ℝ, ‖finiteSignal g χ n j ξ - signal q n ξ‖)
      atTop (𝓝 0) := by
  have hi : Integrable (signal q n) := (inversion (argument q n)).1
  have hj (j : ℕ) : Integrable (finiteSignal g χ n j) := by
    have e : finiteSignal g χ n j = fun ξ => wave ξ (signed g χ n j - 2) * (density ξ : ℂ) := by
      funext ξ
      rw [finiteSignal,phase_eq]
    rw [e]
    exact (inversion (signed g χ n j)).1
  suffices Tendsto (fun j => ∫ ξ : ℝ, ‖finiteSignal g χ n j ξ - signal q n ξ‖)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun ξ => 2 * ‖signal q n ξ‖)
    (Eventually.of_forall fun j => ((hj j).sub hi).norm.aestronglyMeasurable)
    ?_ (hi.norm.const_mul 2) ?_
  · refine Eventually.of_forall fun j => Eventually.of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    rw [finiteSignal,phase_eq,norm_mul,wave_norm,one_mul,norm_signal,two_mul]
  · refine Eventually.of_forall fun ξ => ?_
    have ht := (((phase_limit g χ hn ξ).mul_const (density ξ : ℂ)).sub_const
      (signal q n ξ)).norm
    rw [show limitPhase q n ξ * (density ξ : ℂ) = signal q n ξ from rfl,sub_self,norm_zero] at ht
    exact ht

/-- The entire infinite contour phase, integrated against the signed
density, is a real integer and recovers each downward step. -/
theorem integral_down (g : GRH) (χ : Char q) {n : ℕ} (hn : 32 ≤ n) (hq : q < n + 2) :
    (∫ ξ : ℝ, signal q n ξ) = (down n : ℂ) := by
  have hp : Continuous plateau := by unfold plateau; fun_prop
  have ht := (hp.tendsto _).comp (signed_limit g χ (by omega : 3 ≤ n))
  have hh : ∀ᶠ j : ℕ in atTop, plateau (signed g χ n j) = (down n : ℝ) := by
    filter_upwards [actual_window g χ hn hq] with j hj
    rw [down_eq (by omega),bit]
    by_cases h : n.Prime ∧ (n+2).Prime
    · obtain ⟨hl,hu⟩ := hj.1 h
      have ha : |signed g χ n j - 2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [if_pos h,Nat.cast_one,plateau,min_eq_left (le_max_of_le_right (by linarith))]
    · have ha : 1 ≤ |signed g χ n j - 2| := by
        rcases hj.2 h with h|h
        · linarith [neg_le_abs (signed g χ n j - 2)]
        · linarith [le_abs_self (signed g χ n j - 2)]
      rw [if_neg h,Nat.cast_zero,plateau,max_eq_left (by linarith),min_eq_right zero_le_one]
  have he : plateau (argument q n) = (down n : ℝ) :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hh.mono fun _ h => h.symm))
  change (∫ ξ : ℝ, wave ξ (argument q n - 2) * (density ξ : ℂ)) = _
  rw [(inversion _).2,he]
  norm_cast

theorem block_integral (g : GRH) (χ : Char q) {X : ℕ} (hx : 32 ≤ X) (hq : q ≤ X + 2) :
    (∫ ξ : ℝ, ∑ n ∈ block X, signal q n ξ) = (delta X : ℂ) := by
  have hi (n : ℕ) (_ : n ∈ block X) : Integrable (signal q n) := (inversion (argument q n)).1
  rw [integral_finsetSum _ hi,← down_sum (by omega : 3 ≤ X), Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  have := (mem_Ioc.mp hn).1
  exact integral_down g χ (by omega) (by omega)

/-- Definition using just the contour phases. The limiting value is
unique by the actual GRH contour theorem. -/
def fromContours (g : GRH) (χ : Char q) (n : ℕ) (ξ : ℝ) :=
  (limUnder atTop fun j : ℕ => phase g χ n j ξ) * (density ξ : ℂ)

theorem fromContours_eq (g : GRH) (χ : Char q) {n : ℕ} (hn : 3 ≤ n) :
    fromContours g χ n = signal q n := by
  funext ξ
  rw [fromContours,(phase_limit g χ hn ξ).limUnder_eq,signal]

theorem contour_inversion (g : GRH) (χ : Char q) {n : ℕ}
    (hn : 32 ≤ n) (hq : q < n + 2) :
    (∫ ξ : ℝ, fromContours g χ n ξ) = (down n : ℂ) := by
  rw [fromContours_eq g χ (by omega : 3 ≤ n),integral_down g χ hn hq]

theorem contour_count (g : GRH) (χ : Char q) {X : ℕ}
    (hx : 32 ≤ X) (hq : q ≤ X + 2) :
    (∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ) = (delta X : ℂ) := by
  rw [← block_integral g χ hx hq]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => sum_congr rfl fun n hn => ?_
  have := (mem_Ioc.mp hn).1
  rw [fromContours_eq g χ (by omega : 3 ≤ n)]

/-- Individual high phase alignments can be arbitrarily good while
the complete signed contour integral vanishes at the same prime. -/
theorem align_with_zero_integral (g : GRH) (χ : Char q)
    (B : ℕ) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p > B, p.Prime ∧ (∫ ξ : ℝ, fromContours g χ p ξ) = 0 ∧
      ∃ ρ σ : ℂ, IsNontrivialZero ρ ∧ IsNontrivialZero σ ∧ 0 < ρ.im ∧
        A < ρ.im ∧ ρ.im < σ.im ∧
        1 - ε < Real.cos (ρ.im * Real.log p - σ.im * Real.log (p+2 : ℕ)) := by
  obtain ⟨p,hp,hpr,_,_,hd,hw⟩ := SignedPhaseCollisions.isolated_align (B+q+32) A he
  refine ⟨p,by omega,hpr,?_,hw⟩
  rw [contour_inversion g χ (by omega : 32 ≤ p) (by omega),hd,Nat.cast_zero]

/-- The same site is read by the finite tridiagonal of actual zeta
ordinates, and by the infinite signed Dirichlet contour phases. -/
theorem from_ordinates (rh : RiemannHypothesis) (g : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ X + 2 → ∀ χ : Char q,
      ∀ n ∈ block X, (∫ ξ : ℝ, fromContours g χ n ξ) = 1 ↔
        OrdinateJacobi.gap (OrdinateJacobi.zeros X) X n (n+2) := by
  filter_upwards [packet_down rh,eventually_ge_atTop (32:ℕ)] with X hx hX
  intro q inst hq χ n hn
  have h := (mem_Ioc.mp hn).1
  rw [contour_inversion g χ (by omega : 32 ≤ n) (by omega),← hx n hn]
  norm_cast

theorem infinite_height_iff (g : GRH) (χ : Char q) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, 0 < (∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ).re := by
  rw [← count_iff block_covers]
  have h : ∀ᶠ X : ℕ in atTop, 0 < count (block X) ↔
      0 < (∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ).re := by
    filter_upwards [eventually_ge_atTop (32:ℕ),eventually_ge_atTop q] with X hx hq
    rw [contour_count g χ hx (by omega)]
    simp [delta]
  exact ⟨fun hf => (hf.and_eventually h).mono fun _ hh => hh.2.mp hh.1,
    fun hf => (hf.and_eventually h).mono fun _ hh => hh.2.mpr hh.1⟩

run_cmd do
  for decl in [``signed_limit,
      ``phase_limit,
      ``norm_signal,
      ``signal_L1,
      ``integral_down,
      ``block_integral,
      ``fromContours_eq,
      ``contour_inversion,
      ``contour_count,
      ``align_with_zero_integral,
      ``from_ordinates, ``infinite_height_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.InfiniteContourPhases
end
