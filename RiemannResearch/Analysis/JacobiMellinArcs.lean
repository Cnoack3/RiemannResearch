import RiemannResearch.Analysis.JacobiSixthMode
import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Hardy-Littlewood arcs and Mellin tests of the actual Jacobi packet

Source: user's question on spectral sieves in Mellin tests. We apply
PrimeShift.cross_lag to stable decoded rows on the padded dyadic interval.
Complementary arcs recover the two-orientation sixth mode exactly.
A strict comparison of Mellin energies suffices for a masked copy gain.
The required cofinal inequality remains open.
-/
noncomputable section
open Finset MeasureTheory AddCircle Filter Zeta23
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi TwinDelta TwinPowerTransfer CalibratedTwins FMZBands
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)
local notation "𝕋₁" => AddCircle (1 : ℝ)

/-- Rational centers of height at most Q, with radii Q/(qX). -/
def majorSet (X Q : ℕ) : Set 𝕋₁ :=
  ⋃ q ∈ Icc 1 Q, ⋃ a ∈ (range q).filter (fun j => j.Coprime q),
    Metric.ball (((a : ℝ) / q : ℝ) : 𝕋₁) ((Q : ℝ) / (q * (X : ℝ)))

theorem major_measurable (X Q : ℕ) : MeasurableSet (majorSet X Q) := by
  unfold majorSet
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

def spanSites (X : ℕ) := Ioc X (2*X+2)

def crossWave (X : ℕ) (r w : ℕ → ℝ) (x : 𝕋₁) :=
  conj (FMZBands.wave (spanSites X) (fun n => w n * readBit r n) x) *
    FMZBands.wave (spanSites X) (readBit r) x

def realArc (X : ℕ) (r w : ℕ → ℝ) (S : Set 𝕋₁) :=
  ∫ x in S, fourier (-((2 : ℕ) : ℤ)) x • crossWave X r w x ∂μ

/-- The two real amplitude channels are combined after conjugating the wave. -/
def arc (X : ℕ) (r : ℕ → ℝ) (w : ℕ → ℂ) (S : Set 𝕋₁) :=
  realArc X r (fun n => (w n).re) S + Complex.I * realArc X r (fun n => (w n).im) S

variable {X : ℕ} {r : ℕ → ℝ} {S : Set 𝕋₁}

theorem realArc_split (hr : Recovered X r) (hS : MeasurableSet S) (w : ℕ → ℝ) :
    realArc X r w S + realArc X r w Sᶜ =
      ((∑ n ∈ block X, w n * (bit n : ℝ) : ℝ) : ℂ) := by
  have hc : Continuous (crossWave X r w) := by
    unfold crossWave FMZBands.wave
    fun_prop
  have hi : Integrable (crossWave X r w) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : (spanSites X).filter (fun n => n + 2 ∈ spanSites X) = block X := by
    ext n
    simp only [mem_filter,spanSites,block,mem_Ioc]
    omega
  unfold realArc
  rw [integral_add_compl hS (hi.fourier_smul (-((2 : ℕ) : ℤ)))]
  change fourierCoeff (fun x : 𝕋₁ => conj
    (FMZBands.wave (spanSites X) (fun n => w n * readBit r n) x) *
    FMZBands.wave (spanSites X) (readBit r) x) ((2 : ℕ) : ℤ) = _
  rw [PrimeShift.cross_lag (spanSites X) _ _ 2,hf]
  apply congrArg Complex.ofReal
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have h1 := hr.primes n hl (by omega)
  have h2 := hr.primes (n+2) (by omega) (by omega)
  by_cases a : n.Prime <;> by_cases b : (n+2).Prime <;> simp [readBit,bit,h1,h2,a,b]

theorem arc_split (hr : Recovered X r) (hS : MeasurableSet S) (w : ℕ → ℂ) :
    arc X r w S + arc X r w Sᶜ = ∑ n ∈ block X, w n * (bit n : ℂ) := by
  unfold arc
  rw [add_add_add_comm,← mul_add,realArc_split hr hS,realArc_split hr hS,
    Complex.ofReal_sum,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
  have he := Complex.re_add_im (w n)
  calc
    _ = ((w n).re + (w n).im * Complex.I) * (bit n : ℂ) := by ring
    _ = _ := by rw [he]

theorem arc_orientation (hx : 3 ≤ X) (hr : Recovered X r) (hS : MeasurableSet S)
    (b : ℕ → ℝ) (w : ℕ → ℂ) :
    weightedTone X r rootSix b w + weightedTone X r (1-rootSix) b w =
      2 * (arc X r w S + arc X r w Sᶜ) := by
  rw [orientation_sum hx hr,arc_split hr hS]

def mellinTest (X : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * t * Real.log ((n : ℝ) / X))

theorem one_pair_test (F : Type) [Field F] (hr : Recovered X r) (hS : MeasurableSet S) :
    -(arc X r (mellinTest X 0) S).re < (arc X r (mellinTest X 0) Sᶜ).re ↔
      copyGain F (supportBits X r) := by
  have h := congrArg Complex.re (arc_split hr hS (mellinTest X 0))
  have he : (arc X r (mellinTest X 0) S).re + (arc X r (mellinTest X 0) Sᶜ).re =
      (delta X : ℝ) := by
    simpa [mellinTest,delta_sum,Complex.re_sum] using h
  rw [gain_iff F hr,← Nat.cast_pos (α := ℝ),← he]
  constructor <;> intro hlt <;> linarith

def arcEnergy (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁) (T : ℝ) :=
  ∫ t in Set.Icc (-T) T, ‖arc X r (mellinTest X t) S‖^2

theorem empty_cancellation (hr : Recovered X r) (hS : MeasurableSet S) (hz : delta X = 0)
    (w : ℕ → ℂ) : arc X r w S = -arc X r w Sᶜ := by
  rw [delta_sum] at hz
  have hn (n : ℕ) (h : n ∈ block X) : bit n = 0 := by
    have hle : bit n ≤ ∑ p ∈ block X, bit p :=
      single_le_sum (f := bit) (fun _ _ => Nat.zero_le _) h
    omega
  rw [← add_eq_zero_iff_eq_neg]
  rw [arc_split hr hS]
  exact sum_eq_zero fun n h => by rw [hn n h,Nat.cast_zero,mul_zero]

theorem gain_of_energy (F : Type) [Field F] (hr : Recovered X r) (hS : MeasurableSet S)
    {T : ℝ} (h : arcEnergy X r Sᶜ T < arcEnergy X r S T) :
    copyGain F (supportBits X r) := by
  rw [gain_iff F hr]
  by_contra! hz
  have he : arcEnergy X r S T = arcEnergy X r Sᶜ T := by
    unfold arcEnergy
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change ‖arc X r (mellinTest X t) S‖^2 = ‖arc X r (mellinTest X t) Sᶜ‖^2
    rw [empty_cancellation hr hS (Nat.eq_zero_of_le_zero hz),norm_neg]
  exact (ne_of_lt h) he.symm

theorem actual_energy_test (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    (Q : ℕ → ℕ) (T : ℕ → ℝ)
    (h : ∃ᶠ X in atTop, arcEnergy X (read X (η X) (P X)) (majorSet X (Q X))ᶜ (T X) <
      arcEnergy X (read X (η X) (P X)) (majorSet X (Q X)) (T X)) : Twins := by
  rw [← actual_copy ℂ rh hp]
  apply ((h.and_eventually hp).and_eventually (uniform_ball rh)).mono
  rintro X ⟨⟨hX,he⟩,hu⟩
  exact gain_of_energy ℂ (hu _ he.1 _ he.2) (major_measurable _ _) hX

run_cmd do
  for decl in [``major_measurable,``arc_split,``arc_orientation,``one_pair_test,
      ``empty_cancellation,``gain_of_energy,``actual_energy_test] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
