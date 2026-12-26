import RiemannResearch.Analysis.OrdinateFourierRigidity
import RiemannResearch.RH.CompactCriticalMixtureTriviality
import RiemannResearch.RH.CompactFrequencyMellinEntire
import RiemannResearch.RH.CompactFrequencyRigidity
import RiemannResearch.RH.CompactMixtureResidueIdentity
import RiemannResearch.RH.LogIntegerSamplingUniqueness
import RiemannResearch.RH.PrimeReciprocalTail
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith

/-!
# Ordinate tests for compact Pareto mixtures

Source: the user's distinct-ordinate Fourier rigidity question. Compare the
ordinate and prime uniqueness sets for the same Mellin defect, retaining its mass term.
-/

noncomputable section
open MeasureTheory Zeta23
open RiemannResearch.Analysis.OrdinateRigidity

namespace RiemannResearch.RH.Pareto.SpectralObstruction

/-- Prime logarithms alone form a uniqueness set. A linear Jensen count
would imply geometric decay of the reciprocals of the ordered primes. -/
theorem log_primes_unique (f : ℂ → ℂ) (he : EntireExponentialType f)
    (hz : ∀ p : ℕ, p.Prime → f (Real.log (p : ℝ)) = 0) (a : ℂ) : f a = 0 := by
  classical
  by_contra ha
  obtain ⟨hf,A,K,_,hK,hg⟩ := he
  obtain ⟨B,H,hB,hH,hbound⟩ := positive_zero_bound f hf (le_max_left (1 : ℝ) A) hK
    (fun z => (hg z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le)) ha
  let P := Nat.nth Nat.Prime
  let L (j : ℕ) := Real.log (P j : ℝ)
  have hp (j : ℕ) : (P j).Prime := Nat.prime_nth_prime j
  have hpos (j : ℕ) : (0 : ℝ) < P j := by exact_mod_cast (hp j).pos
  have hL (j : ℕ) : 0 < L j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hmono : StrictMono L := by
    intro i j hij
    exact Real.log_lt_log (hpos i) (by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hij)
  have hcount (n : ℕ) : (n : ℝ) ≤ B * (H + L n) := by
    have h := hbound (H + L n) (le_add_of_nonneg_right (hL n).le)
      ((Finset.range n).image L) (by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨hL j, (hmono (Finset.mem_range.mp hj)).le.trans
          (le_add_of_nonneg_left hH.le), hz _ (hp j)⟩)
    rwa [Finset.card_image_of_injective _ hmono.injective, Finset.card_range] at h
  have hs : Summable (fun n : ℕ => (1 : ℝ) / P n) := by
    have hr : Real.exp (-(1 / B)) < 1 := Real.exp_lt_one_iff.mpr (by
      exact neg_neg_of_pos (by positivity))
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (Real.exp H))
    intro n
    change 1 / (P n : ℝ) ≤ Real.exp H * Real.exp (-(1 / B)) ^ n
    rw [← Real.exp_nat_mul, ← Real.exp_add, one_div, ← Real.exp_log (hpos n),
      ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h : (n : ℝ) / B ≤ H + L n :=
      (div_le_iff₀ hB).mpr (by rw [mul_comm]; exact hcount n)
    unfold L at h
    rw [mul_neg, ← mul_div_assoc, mul_one]
    linarith
  let rank (p : {p : ℕ // p.Prime ∧ 0 ≤ p}) := Nat.count Nat.Prime p.val
  have hread (p : {p : ℕ // p.Prime ∧ 0 ≤ p}) : P (rank p) = p.val :=
    Nat.nth_count p.property.1
  have hir : Function.Injective rank := by
    intro p q heq
    exact Subtype.ext ((hread p).symm.trans ((congrArg P heq).trans (hread q)))
  apply not_summable_prime_reciprocal_tail 0
  exact (hs.comp_injective hir).congr fun p => by simp only [Function.comp_apply, hread]

/-- On compact Mellin data, testing the entire defect at actual ordinates
is equivalent to the full set of normalized Pareto residue equations. -/
theorem defect_samples_iff_residues (σ T : ℝ) (μ : Measure ℝ) (a : ℝ → ℂ)
    (hdata : CompactFrequencyData σ T μ a) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → samplingDefect σ μ a ρ.im = 0) ↔
      ∀ d : ℕ, 2 ≤ d → residuePairing (continuumMixture σ μ a) d = 0 := by
  have hid := mixtureResidueIdentity_of_compact_data σ T μ a hdata
  have he := samplingDefect_entireExponentialType σ T μ a hdata
  constructor
  · intro hz d hd
    obtain ⟨hf, A, K, _, hK, hg⟩ := he
    have hzero := entire_unique _ hf (le_max_left (1 : ℝ) A) hK
      (fun z => (hg z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le)) hz
    rw [(hid d hd).2, hzero _, mul_zero]
  · intro hann ρ _ _
    apply logIntegerSamplingUniqueness_proved _ he
    intro d hd
    have h := (hid d hd).2
    rw [hann d hd] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))

/-- The mass-corrected transform is determined by either family of samples.
In particular the prime equations imply all the ordinate equations. -/
theorem defect_samples_iff_prime_residues (σ T : ℝ) (μ : Measure ℝ) (a : ℝ → ℂ)
    (hdata : CompactFrequencyData σ T μ a) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → samplingDefect σ μ a ρ.im = 0) ↔
      ∀ p : ℕ, p.Prime → residuePairing (continuumMixture σ μ a) p = 0 := by
  have hid := mixtureResidueIdentity_of_compact_data σ T μ a hdata
  have he := samplingDefect_entireExponentialType σ T μ a hdata
  constructor
  · intro hz p hp
    exact (defect_samples_iff_residues σ T μ a hdata).mp hz p hp.two_le
  · intro hann ρ _ _
    apply log_primes_unique _ he
    intro p hp
    have h := (hid p hp.two_le).2
    rw [hann p hp] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))

/-- Identify exactly the ambiguity for arbitrary compact spectral measures,
including measures with atoms at zeros of zeta. -/
theorem defect_samples_iff_weighted_zero (σ T : ℝ) (μ : Measure ℝ) (a : ℝ → ℂ)
    (hdata : CompactFrequencyData σ T μ a) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → samplingDefect σ μ a ρ.im = 0) ↔
      zetaWeightedDensity σ a =ᵐ[μ] 0 :=
  (defect_samples_iff_residues σ T μ a hdata).trans
    (compactFrequencyRigidity_proved σ T μ a hdata)

/-- Compactly supported critical mixtures with finite Pareto energy have
trivial kernel under ordinate sampling of the defect. -/
theorem critical_mixture_zero_of_samples (T : ℝ) (μ : Measure ℝ) (a : ℝ → ℂ)
    (hdata : CompactFrequencyData (1 / 2) T μ a)
    (henergy : Summable (fun n => paretoWeight n *
      ‖continuumMixture (1 / 2) μ a n‖ ^ 2))
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → samplingDefect (1 / 2) μ a ρ.im = 0) :
    a =ᵐ[μ] 0 ∧ continuumMixture (1 / 2) μ a = 0 :=
  compactCriticalMixtureTriviality_proved T μ a hdata henergy
    ((defect_samples_iff_residues (1 / 2) T μ a hdata).mp hz)

end RiemannResearch.RH.Pareto.SpectralObstruction
