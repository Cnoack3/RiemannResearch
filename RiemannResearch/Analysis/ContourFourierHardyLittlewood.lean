import RiemannResearch.Analysis.InfiniteContourPhases
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialProjectionRate
import RiemannResearch.Analysis.AllConductorPrimorial
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinDivisorLiminf
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Fourier recovery and the shift-two Hardy--Littlewood asymptotic

Source: user's Fourier transform and prime number theorem question.
The companion at m+2 uses the matching shifted interval, so no
endpoints are lost. Separate exact Fourier inversion from the
asymptotic assertion about the signed remainder.
-/
noncomputable section
open Filter Finset MeasureTheory ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.ContourFourier
open ZeroOrdinate TwinCRT TwinPowerTransfer PrimorialProjection
open TwinDivisorProgressions TwinDelta InfiniteContourPhases ParetoCharacterTrace
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open CalibratedTwins (count Twins count_iff)

/-- The expanded product of the first exponential sum and the conjugate
shifted exponential sum with the frequency-two correction. -/
def polynomial (X : ℕ) (f : ℕ → ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ n ∈ block X, ∑ m ∈ block X,
    ((f n * f (m+2) : ℝ) : ℂ) • fourier ((n:ℤ) - (m:ℤ))

def coefficient (X : ℕ) (f : ℕ → ℝ) :=
  probabilityIntegral (AddCircle.haarAddCircle (T := 1)) (polynomial X f)

theorem recovery (X : ℕ) (f : ℕ → ℝ) :
    coefficient X f = ((∑ n ∈ block X, f n * f (n+2) : ℝ) : ℂ) := by
  unfold coefficient polynomial
  simp only [map_sum,map_smul,haarIntegral_fourier,smul_eq_mul,Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_eq_single_of_mem n hn]
  · simp
  · intro m _ hmn
    rw [if_neg (by omega : (n:ℤ) - (m:ℤ) ≠ 0),mul_zero]

def indicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem indicator_count (X : ℕ) : coefficient X indicator = (delta X : ℂ) := by
  rw [recovery,delta_sum,Nat.cast_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime <;> by_cases h' : (n+2).Prime <;> simp [indicator,bit,h,h']

theorem mangoldt_count (X : ℕ) : coefficient X (fun n => Λ n) = (raw X : ℂ) :=
  recovery X _

variable {q : ℕ} [NeZero q]

theorem same_coefficient (g : GRH) (χ : Char q) {X : ℕ}
    (hx : 32 ≤ X) (hq : q ≤ X + 2) :
    coefficient X indicator = ∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ := by
  rw [indicator_count,contour_count g χ hx hq]

/-- The dyadic form uses the complete twin singular series, including two. -/
def HardyLittlewood : Prop := Tendsto pairDensity atTop (𝓝 S)

theorem fourier_iff :
    Tendsto (fun X : ℕ => (coefficient X (fun n => Λ n)).re / X)
      atTop (𝓝 S) ↔ HardyLittlewood := by
  simp only [mangoldt_count,Complex.ofReal_re]
  exact raw_count_iff S

theorem contour_iff (g : GRH) (χ : Char q) :
    Tendsto (fun X : ℕ => onePair X *
      (∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ).re)
      atTop (𝓝 S) ↔ HardyLittlewood := by
  have he : (fun X : ℕ => onePair X *
      (∫ ξ : ℝ, ∑ n ∈ block X, fromContours g χ n ξ).re) =ᶠ[atTop] pairDensity := by
    filter_upwards [eventually_ge_atTop (32:ℕ),eventually_ge_atTop q] with X hx hq
    rw [contour_count g χ hx (by omega)]
    simp [pairDensity,delta]
  exact tendsto_congr' he

def remainder (s : ℕ → Finset OddPrime) (X : ℕ) :=
  residual X (wheel (s X)) (guinandRow X) (fun n => guinandRow X (n+2))

/-- The progression prime number theorem leaves exactly the signed
complement of the primorial projection at this normalization. -/
theorem pnt_split (rh : RiemannHypothesis) (g : AllConductorPrimorial.allConductorGRH)
    {s : ℕ → Finset OddPrime} (hs : Tendsto s atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (s X) ^ 4 ≤ X) :
    Tendsto (fun X => remainder s X + S - pairDensity X) atTop (𝓝 0) := by
  have h := (band_uniform_of_GRH (AllConductorPrimorial.grh_iff.mp g)).limit hs hq
  have hh := h.add weights_vanish
  rw [add_zero] at hh
  refine hh.congr fun X => ?_
  rw [remainder,guinand_eq_band rh]
  change _ + (W X - pairDensity X) = _
  ring

theorem residual_iff (rh : RiemannHypothesis) (g : AllConductorPrimorial.allConductorGRH)
    {s : ℕ → Finset OddPrime} (hs : Tendsto s atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (s X) ^ 4 ≤ X) :
    Tendsto (remainder s) atTop (𝓝 0) ↔ HardyLittlewood := by
  have h := pnt_split rh g hs hq
  unfold HardyLittlewood
  constructor
  · intro ht
    have hm := (ht.add_const S).sub h
    rw [zero_add, sub_zero] at hm
    exact hm.congr fun X => by ring
  · intro ht
    have hm := (h.add ht).sub_const S
    rw [zero_add,sub_self] at hm
    exact hm.congr fun X => by ring

theorem twins_of_hardyLittlewood (h : HardyLittlewood) : Twins := by
  apply (count_iff block_covers).mp
  have h' : Tendsto pairDensity atTop (𝓝 S) := h
  refine (h'.eventually (lt_mem_nhds S_pos)).frequently.mono ?_
  intro X hx
  by_contra! he
  have hh : count (block X) = 0 := by omega
  change 0 < pairDensity X at hx
  simp [pairDensity,hh] at hx

run_cmd do
  for decl in [``recovery,
      ``indicator_count,
      ``mangoldt_count,
      ``same_coefficient,
      ``fourier_iff,
      ``contour_iff,
      ``pnt_split,
      ``residual_iff,
      ``twins_of_hardyLittlewood] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.ContourFourier
end
