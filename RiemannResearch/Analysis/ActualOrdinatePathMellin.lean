import RiemannResearch.Analysis.JointMellinCharacters
import RiemannResearch.Analysis.ActualOrdinatePrimePathCriterion

/-!
# Mellin values of anchored ordinate ratios

The absolute ordinates are exponentiated before taking their ratios at the
chosen root. The finite-height Mellin transform on Re(s) = 1 is exactly a
balanced character of the absolute path. At Montgomery's scale the verified
prime approximation therefore tests the Mellin values of any specified
exponentiated target law. The dyadic occurrence count tends to infinity.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw

/-- A literal prime word at an ordinate is the imaginary power of its positive base. -/
theorem primeWord_cpow (P p q : Nat.Primes) (a k : ℤ) (t : ℝ) :
    character ([(P, a)] ++ ratioWord p q k) (phasePoint t) =
      (((P : ℝ) ^ a * ((q : ℝ) / (p : ℝ)) ^ k : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hP : 0 < (P : ℝ) := by exact_mod_cast P.property.pos
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  have hq : 0 < (q : ℝ) := by exact_mod_cast q.property.pos
  have hB : 0 < (P : ℝ) ^ a * ((q : ℝ) / (p : ℝ)) ^ k :=
    mul_pos (zpow_pos hP _) (zpow_pos (div_pos hq hp) _)
  rw [character_phasePoint, ← OrdinateLagEquidistribution.lagPhase_eq_zeroOrdinatePhase,
    wordFrequency_append, ratioWord_frequency]
  simp only [wordFrequency, add_zero]
  rw [JointMellin.positive_cpow_imag ⟨_, hB⟩ t]
  unfold OrdinateLagPhase.phase logPrimeStep
  rw [Real.log_mul (zpow_pos hP a).ne' (zpow_pos (div_pos hq hp) k).ne',
    Real.log_zpow, Real.log_zpow, Real.log_div hq.ne' hp.ne']

/-- Ratios of exponentiated absolute ordinates around the selected root. -/
def ratioPath (c : ℝ) (x : Path) (r : ℤ) : JointMellin.Positive :=
  ⟨Real.exp (c * x r) / Real.exp (c * x 0), div_pos (Real.exp_pos _) (Real.exp_pos _)⟩

theorem ratioPath_eq_exp_anchor (c : ℝ) :
    ratioPath c = JointMellin.expPath ∘ anchor c := by
  funext x r
  apply Subtype.ext
  change Real.exp (c * x r) / Real.exp (c * x 0) = Real.exp (c * (x r - x 0))
  rw [mul_sub, Real.exp_sub]

/-- Joint Mellin value of the exponentiated target path in the project's Fourier convention. -/
theorem expPath_mellin_eq_fourier {d : ℕ} (μ : Measure Path)
    (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    JointMellin.transform (μ.map JointMellin.expPath) r (fun j => JointMellin.unitLine (ξ j)) =
      fourier μ r ξ := by
  rw [JointMellin.transform_expPath_unitLine]
  simp only [fourier, cylinder, OrdinateLagPhase.phase, one_mul]

/-- All finite-height anchored ratio Mellin values are balanced tests of the absolute path. -/
theorem ratio_mellin_eq_balanced {d : ℕ} (μ : Measure Path) (c : ℝ)
    (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    JointMellin.transform (μ.map (ratioPath c)) r (fun j => JointMellin.unitLine (ξ j)) =
      fourier μ (Fin.cons 0 r) (Fin.cons (-(c * ∑ i, ξ i)) (fun i => c * ξ i)) := by
  rw [ratioPath_eq_exp_anchor, ← Measure.map_map JointMellin.measurable_expPath
    (continuous_anchor c).measurable, expPath_mellin_eq_fourier, fourier_anchor]

/-- For actual dyadic roots at Montgomery's scale, the sole target parameter is the
proposed real path law. Its exponentiated Mellin values characterize the weak limit. -/
theorem dyadic_unfolded_iff_prime_mellin (Q : ProbabilityMeasure Path) :
    Tendsto (fun T : ℝ =>
      (law (Ncount 0 T) (InfiniteDyadicPrimePath.count T)).map
        (continuous_anchor (MontgomeryPositiveGap.unfoldingScale T)).measurable.aemeasurable)
      atTop (𝓝 Q) ↔
      ∀ d (r : Fin (d + 1) → ℤ) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
        Tendsto (fun T : ℝ => resolvedFourier T (Ncount 0 T) (InfiniteDyadicPrimePath.count T)
          (Fin.cons 0 r) (Fin.cons (-(MontgomeryPositiveGap.unfoldingScale T * ∑ i, ξ i))
            (fun i => MontgomeryPositiveGap.unfoldingScale T * ξ i))) atTop
          (𝓝 (JointMellin.transform ((Q : Measure Path).map JointMellin.expPath) r
            (fun i => JointMellin.unitLine (ξ i)))) := by
  simpa only [expPath_mellin_eq_fourier] using anchored_path_iff_prime (fun T : ℝ => Ncount 0 T)
    InfiniteDyadicPrimePath.count InfiniteDyadicPrimePath.count_atTop
    MontgomeryPositiveGap.unfoldingScale Q

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.primeWord_cpow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeWord_cpow

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.ratio_mellin_eq_balanced'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratio_mellin_eq_balanced

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_unfolded_iff_prime_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_unfolded_iff_prime_mellin

end RiemannResearch.Analysis.ActualOrdinatePath
