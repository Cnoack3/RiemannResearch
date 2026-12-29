import RiemannResearch.Analysis.JacobiLagSeries
import RiemannResearch.Analysis.JacobiFourierModel
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.JacobiSixthMode
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Padded prime waves from a recovered packet

Source: JacobiFixedCapture.md, Sections on the integration domain and signed
model. The negative-frequency wave retains the original Mellin phase.
-/
noncomputable section
open Finset MeasureTheory AddCircle Filter Zeta23
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi
local notation "ν₁" => (@AddCircle.haarAddCircle 1 inferInstance)
local notation "𝕋₁" => AddCircle (1 : ℝ)

def primePlus (X : ℕ) (x : 𝕋₁) : ℂ :=
  ∑ n ∈ spanSites X with n.Prime, fourier (n : ℤ) x

def primeMinus (X : ℕ) (w : ℕ → ℂ) (x : 𝕋₁) : ℂ :=
  ∑ n ∈ spanSites X with n.Prime, w n * conj (fourier (n : ℤ) x)

theorem recovered_product {X : ℕ} {r : ℕ → ℝ} (hr : Recovered X r)
    (w : ℕ → ℂ) (x : 𝕋₁) :
    crossWave X r (fun n => (w n).re) x +
      Complex.I * crossWave X r (fun n => (w n).im) x =
      primeMinus X w x * primePlus X x := by
  have hp : FMZBands.wave (spanSites X) (readBit r) x = primePlus X x := by
    rw [FMZBands.wave, primePlus, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    by_cases h : n.Prime <;> simp [readBit,hr.primes n hl hu,h]
  unfold crossWave
  rw [hp, ← mul_assoc, ← add_mul]
  congr 1
  rw [FMZBands.wave, FMZBands.wave, map_sum, map_sum, mul_sum, ← sum_add_distrib,
    primeMinus, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  by_cases h : n.Prime
  · simp only [readBit, hr.primes n hl hu, if_pos h, mul_one, map_mul, Complex.conj_ofReal]
    rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
  · simp [readBit,hr.primes n hl hu,h]

def primeArc (X : ℕ) (w : ℕ → ℂ) (S : Set 𝕋₁) : ℂ :=
  ∫ x in S, fourier (-((2 : ℕ) : ℤ)) x * (primeMinus X w x * primePlus X x) ∂ν₁

theorem recovered_prime_arc {X : ℕ} {r : ℕ → ℝ} (hr : Recovered X r)
    (w : ℕ → ℂ) (S : Set 𝕋₁) : arc X r w S = primeArc X w S := by
  have hi (u : ℕ → ℝ) : IntegrableOn (fun x =>
      fourier (-((2 : ℕ) : ℤ)) x * crossWave X r u x) S ν₁ := by
    have hc : Continuous (crossWave X r u) := by
      unfold crossWave FMZBands.wave
      fun_prop
    exact ((hc.integrable_of_hasCompactSupport
      (μ := ν₁) (HasCompactSupport.of_compactSpace _)).fourier_smul
        (-((2 : ℕ) : ℤ))).integrableOn
  simp only [arc,realArc,smul_eq_mul,primeArc]
  rw [← integral_const_mul, ← integral_add (hi _) ((hi _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← recovered_product hr]
  ring

def normalizedPrime (X : ℕ) (t : ℝ) :=
  (massScale X : ℂ) * primeArc X (mellinTest X t) (majorSet X (quarterCut X))

theorem actual_normalizedPrime (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    ∀ᶠ X in atTop, ∀ t, normalizedMajor (fun n => read n (η n) (P n)) quarterCut X t =
      normalizedPrime X t := by
  filter_upwards [hp, uniform_ball rh] with X hx hu t
  rw [normalizedMajor, normalizedPrime, recovered_prime_arc (hu _ hx.1 _ hx.2)]

/-- After exact decoding, only the prime integral versus continuous model
estimate remains. It concerns a specified Fourier integral at each fixed t. -/
theorem actual_capture_of_prime_error (rh : RiemannHypothesis)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    (he : ∀ t, Tendsto (fun X => normalizedPrime X t - signedModel X t)
      atTop (𝓝 0)) :
    FixedCapture (fun n => read n (η n) (P n)) quarterCut (3 * Real.pi * lagSeries^2) := by
  apply capture_of_model_error lag_hasSum
  intro t
  refine (he t).congr' ?_
  filter_upwards [actual_normalizedPrime rh hp] with X hX
  rw [hX]

run_cmd do
  for decl in [``recovered_product, ``recovered_prime_arc, ``actual_normalizedPrime,
      ``actual_capture_of_prime_error] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
