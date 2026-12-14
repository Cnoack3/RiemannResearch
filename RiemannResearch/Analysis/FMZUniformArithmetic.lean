import RiemannResearch.Analysis.FMZEndpointQuotient
import RiemannResearch.Analysis.FMZRealUniformCriterion
/-!
# Arithmetic characterization of uniform critical Sobolev FMZ convergence

The bounded small-divisor mass criterion in Section 5 of the user-provided
FMZ endpoint note characterizes convergence for each fixed test. Uniform
convergence on the critical unit ball is equivalent to allowing every
positive exponent constant, with an exponent-dependent
prefactor. The quotient dimension is the rational rank of the direction.

The analytic signed-error criterion is supplied by FMZRealUniformCriterion;
the new arithmetic packing refinement is in FMZEndpointArithmetic.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZEndpointQuotient
open GeneralFrequencyFMZ FMZEndpointArithmetic

private theorem inverse_mass_nonneg {d : ℕ} (v : Lattice d → ℝ) (X : ℝ) :
    0 ≤ smallFrequencyInverseMass v X := by
  unfold smallFrequencyInverseMass nearZeroMass
  apply tsum_nonneg
  intro k
  split_ifs <;> positivity

theorem vanishing_inverseMass_iff_coordinates {d m q : ℕ} (hd : d = m+q)
    (f : Lattice d → ℝ) (w : Lattice m → ℝ)
    (e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d) (he : ∀ z, f (e z) = w z.1) :
    Tendsto (fun X : ℝ => X^2 * smallFrequencyInverseMass f X) atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * smallFrequencyInverseMass w X) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,h⟩ := compare_inverse_masses hd f w e he
  constructor
  · intro hf
    have hlim := hf.div_const A
    rw [zero_div] at hlim
    apply squeeze_zero (fun X => mul_nonneg (sq_nonneg X) (inverse_mass_nonneg w X)) _ hlim
    intro X
    apply (le_div_iff₀ hA).2
    have hh := mul_le_mul_of_nonneg_left (h X).1 (sq_nonneg X)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  · intro hw
    have hlim := hw.const_mul B
    rw [mul_zero] at hlim
    apply squeeze_zero (fun X => mul_nonneg (sq_nonneg X) (inverse_mass_nonneg f X)) _ hlim
    intro X
    have hh := mul_le_mul_of_nonneg_left (h X).2 (sq_nonneg X)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh




end RiemannResearch.Analysis.FMZEndpointQuotient

namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open FMZQuantitativeEndpoint FMZCriticalSobolev FMZEndpointArithmetic

/-- Uniform convergence on the entire critical Sobolev ball is equivalent
to an exponential floor in the critical radius power with every positive exponent. The positive
prefactor can depend on that exponent. -/
theorem uniform_critical_tests_iff_subcritical_floor {d : ℕ} (α : Fin d → ℝ)
    (hα : Function.Injective (angularFrequency α)) :
    (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (energy a) → energyNorm a ≤ 1 →
        ‖signedError T (angularHom α) a‖ < η) ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ k : Mode d, k ≠ 0 →
        c * Real.exp (-(ε * (1+‖k‖)^(((d:ℝ)+2)/2))) ≤ |angularFrequency α k| := by
  rw [uniform_critical_tests_iff_vanishing_small_inverse_mass]
  have h := vanishing_inverseMass_iff_subcritical_floor (angularHom α) hα
  have hs (k : Mode d) : Real.sqrt (FMZEndpointArithmetic.weight k) =
      (1+‖k‖)^(((d:ℝ)+2)/2) := by
    rw [FMZEndpointArithmetic.weight, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hn (k : Mode d) : angularHom α k ≠ 0 ↔ k ≠ 0 := by
    constructor
    · intro hk h0
      exact hk (h0 ▸ (angularHom α).map_zero)
    · intro hk he
      exact hk (hα (he.trans (angularHom α).map_zero.symm))
  simp_rw [hs, hn] at h
  exact h

end RiemannResearch.Analysis.GeneralFrequencyFMZ

namespace RiemannResearch.Analysis.FMZEndpointQuotient
open GeneralFrequencyFMZ FMZEndpointArithmetic FMZQuantitativeEndpoint FMZCriticalSobolev

/-- The complete uniform criterion in coordinates adapted to all integer
relations. The exponent uses the rational rank m, and rank zero is included.
There are no zeta-density, Landau-formula, RH, GUE, or PCC hypotheses. -/
theorem uniform_critical_tests_iff_quotient_subcritical_floor {d : ℕ} (α : Fin d → ℝ) :
    ∃ m q : ℕ, d = m+q ∧ m = Module.finrank ℚ (Submodule.span ℚ (Set.range α)) ∧
    ∃ e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d,
    ∃ w : Lattice m →+ ℝ, Function.Injective w ∧
      (∀ z, angularFrequency α (e z) = w z.1) ∧
      ((∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
        Summable (energy a) → energyNorm a ≤ 1 →
          ‖signedError T (angularHom α) a‖ < η) ↔
       ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ l : Lattice m, l ≠ 0 →
         c * Real.exp (-(ε * (1+‖l‖)^(((m:ℝ)+2)/2))) ≤ |w l|) := by
  obtain ⟨m,q,hd,hrank,e,w,hinj,hfreq,_⟩ := quotient_diophantine_criterion α
  refine ⟨m,q,hd,hrank,e,w,hinj,hfreq,?_⟩
  have hmass := vanishing_inverseMass_iff_coordinates hd (angularHom α) w e hfreq
  have harith := vanishing_inverseMass_iff_subcritical_floor w hinj
  have hs (l : Lattice m) : Real.sqrt (FMZEndpointArithmetic.weight l) =
      (1+‖l‖)^(((m:ℝ)+2)/2) := by
    rw [FMZEndpointArithmetic.weight, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hn (l : Lattice m) : w l ≠ 0 ↔ l ≠ 0 := by
    constructor
    · intro hl h0
      exact hl (h0 ▸ w.map_zero)
    · intro hl he
      exact hl (hinj (he.trans w.map_zero.symm))
  simp_rw [hs, hn] at harith
  exact ((uniform_critical_tests_iff_vanishing_small_inverse_mass α).trans hmass).trans harith

/-- info: 'RiemannResearch.Analysis.FMZEndpointQuotient.uniform_critical_tests_iff_quotient_subcritical_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_critical_tests_iff_quotient_subcritical_floor

end RiemannResearch.Analysis.FMZEndpointQuotient
