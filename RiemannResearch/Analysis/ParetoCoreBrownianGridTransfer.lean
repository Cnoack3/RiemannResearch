import RiemannResearch.Analysis.ParetoCorePassage
import RiemannResearch.Analysis.FourPrimeWeakAiry
import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.PassageGridLawComparison
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The recovered field limit from separate KMT and Brownian grids

Source: the native marginal assembly in `FourPrimeWeakAiry`, combined with
the exact finite reconstruction in `ParetoCorePassage`. The scalar source is
Komlós--Major--Tusnády (1976), Theorem 1,
https://www.renyi.hu/~major/articles/KMT2.pdf. The Brownian/Airy calibration is
Dauvergne--Ortmann--Virág, Theorem 1.3,
https://arxiv.org/abs/1812.00309. These references identify the external
coupling statements; their providers remain explicit hypotheses below.

The physical clock is [-1,2], with 3*m unit-variance rewards divided by
sqrt(m), endpoints 2*x*n^(-1/3) and 1+2*y*n^(-1/3), and centered field
n^(1/6) * (passage - 2*sqrt(n) - 2*(y-x)*n^(1/6)). The decreasing row order
and the native cubic schedule are retained exactly. The existing grid
comparison proves the error n^(7/6)*log(2+m)/sqrt(m) vanishes for m=n^3.

`BrownianRowsLaw` certifies standard Brownian laws and independence of whole
rows. The KMT and Brownian certificates may use different probability
spaces at each integer row count. The supplied Brownian weak limit is a
separate input; it identifies an Airy sheet only when that input identifies
the target law. This field-marginal transfer requires no horizontal
tightness, scalar/field independence, or DPP particle-law assertion.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

variable (K : Set (ℝ × ℝ)) [CompactSpace K]
  [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- The native orbit marginal follows from the separate scalar KMT and
genuine Brownian row certificates, together with the compact Brownian limit. -/
theorem orbitFieldLaw_tendsto_of_brownian_grid
    (brownian : ℕ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {C D rate : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (hRows : ∀ᶠ n : ℕ in atTop,
      Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (jointLaw K (rows T) (mesh T) T .decreasing).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet) := by
  simp_rw [← orbit_sampleLaw K .decreasing]
  have hB := hBrownian.comp cubic_schedule_limits.rows_atTop
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨L, hL⟩
  have hbase := tendsto_iff_forall_lipschitz_integral_tendsto.mp hB f hb ⟨L, hL⟩
  have hd := orbit_brownian_grid_test_discrepancy K brownian μ ν
    hC hD hr hKMT hRows f hL hb
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hd.add hbase

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open SharedArray SharedArray.SparseCells

variable (K : Set (ℝ × ℝ)) [CompactSpace K]
  [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Strictly positive occupations recover the same native field at every
height, so the separate-grid comparison introduces no additional error. -/
theorem coreFieldLaw_tendsto_of_brownian_grid (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j)
    (brownian : ℕ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {C D rate : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (hRows : ∀ᶠ n : ℕ in atTop,
      Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T .decreasing).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet) := by
  have he : (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T .decreasing).map
      measurable_snd.aemeasurable) =
      (fun T => (jointLaw K (rows T) (mesh T) T .decreasing).map
        measurable_snd.aemeasurable) := by
    funext T
    rw [coreJointLaw_eq K (θ T) (hθ T)]
  rw [he]
  exact orbitFieldLaw_tendsto_of_brownian_grid K brownian sheet μ ν
    hC hD hr hKMT hRows hBrownian

/-- One scalar KMT source supplies all finite cubic grids. The genuine
Brownian row realization and its weak limit remain explicit certificates. -/
theorem coreFieldLaw_tendsto_of_scalar_kmt (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j)
    (brownian : ℕ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ Cells.rewardLaw)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (hRows : ∀ᶠ n : ℕ in atTop,
      Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T .decreasing).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet) := by
  obtain ⟨C, D, rate, hC, hD, hr, ⟨s⟩⟩ := hKMT kmtMomentConditions_rewardLaw
  apply coreFieldLaw_tendsto_of_brownian_grid K θ hθ brownian sheet
    (Ω := fun _ => Ω) (fun _ => μ) ν hC hD hr _ hRows hBrownian
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact ⟨s.toScalarRow (pow_pos hn 3)⟩

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
