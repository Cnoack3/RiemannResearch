import RiemannResearch.Analysis.PrimePhaseTensorFejer
import RiemannResearch.Analysis.PrimePassageTorusField
import RiemannResearch.Analysis.PrimePassageFieldLaws
import RiemannResearch.Analysis.PrimeCubicRowTransfer

/-!
# The actual prime field from a strong row coupling and a Brownian limit

The actual-to-Haar comparison is proved for every bounded Lipschitz test on
the whole compact endpoint field. The two remaining analytic inputs are an
interpolated KMT coupling and the Brownian marginal limit. In the parabolic
calibration, Dauvergne--Ortmann--Virág identify the latter with the Airy
sheet (https://arxiv.org/pdf/1812.00309, Theorem 1.3).
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open PrimeTorusHaar PrimeOrbitCosine ActualZeroOrdinate ActualInfinitePrimeTorus ActualPrimeTorusFMZ TensorFejer

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)]

/-- Product Haar pushed through exactly the same two-endpoint passage map. -/
def cubicHaarField (order : RowOrder) (T : ℝ) : ProbabilityMeasure C(K, ℝ) :=
  FieldLaws.haarFieldLaw (Cells.torusField K (rows T) (mesh T) order)

omit [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] in
theorem actualFieldLaw_orbit (order : RowOrder) (T : ℝ) :
    FieldLaws.actualFieldLaw T (Cells.torusField K (rows T) (mesh T) order) =
      sampleLaw T (observation K .orbit order T) := by
  unfold FieldLaws.actualFieldLaw
  congr 1
  funext ρ
  rw [Cells.torusField_primeOrbit,observation_orbit]

/-- The constant and the height cutoff are independent of the test, its bound
and its Lipschitz constant. This order of quantifiers permits shrinking ramps. -/
theorem actual_orbit_haar_uniform (order : RowOrder) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {l : ℝ≥0} (f : C(K, ℝ) → ℝ), LipschitzWith l f →
      ∀ V : ℝ, 0 ≤ V → (∀ x, |f x| ≤ V) →
      |(∫ x, f x ∂(sampleLaw T (observation K .orbit order T))) -
          ∫ x, f x ∂(cubicHaarField K order T)| ≤
        12 * Real.sqrt 2 * (l:ℝ) * fejerError (rows T) (mesh T) +
          V * C * modeError (rows T) (mesh T) T := by
  obtain ⟨C,hC,hF⟩ := eventually_scaled_passage_test_bound (α := 1/5) (β := 3)
    (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_count_pos, cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
    hF] with T hN hn hT l f hf V hV hab
  let n := rows T
  let m := mesh T
  let compareAtMesh (j : ℕ) : Prop :=
    let P := firstPrimes (dimension n j)
    ∀ A M : ℝ, 0 ≤ A → 0 ≤ M → ∀ h : C(Torus P, ℂ), ‖h‖ ≤ M →
      (∀ x y : Torus P, ‖h x - h y‖ ≤
        ∑ p, (A * passageCoordinateConstant n j) * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) h‖ ≤
        12 * Real.sqrt 2 * A * fejerError n j + M * C * modeError n j T
  have hgrowing : compareAtMesh (powerMesh 3 n) := hT
  have hcubic : compareAtMesh m := (congrArg compareAtMesh (powerMesh_three n)).mp hgrowing
  let F := Cells.torusField K n m order
  let g := FieldLaws.fieldTest F f hf.continuous
  have hnorm : ‖g‖ ≤ V := (ContinuousMap.norm_le _ hV).2 fun x => by
    change ‖(f (F x) : ℂ)‖ ≤ V
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hab (F x)
  have hcoord (x y : Cells.PhaseTorus n m) :
      ‖g x-g y‖ ≤ ∑ p, ((l:ℝ) * passageCoordinateConstant n m) * chord (x p-y p) := by
    have hd := hf.dist_le_mul (F x) (F y)
    have hs := Cells.torusField_dist_le K hn m order x y
    have hscale : Real.sqrt 2 * (n:ℝ)^(1/6:ℝ) / Real.sqrt m ≤ passageCoordinateConstant n m := by
      unfold passageCoordinateConstant
      rw [mul_add]
      have hz : 0 ≤ Real.sqrt 2 * (1/Real.sqrt (dimension n m)) := by positivity
      linarith only [hz,show Real.sqrt 2 * (n:ℝ)^(1/6:ℝ) / Real.sqrt m =
        Real.sqrt 2 * ((n:ℝ)^(1/6:ℝ) / Real.sqrt m) by ring]
    change ‖(f (F x) : ℂ) - (f (F y) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Real.dist_eq,
      ← Finset.mul_sum]
    simp_rw [chord_difference]
    apply hd.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ l.coe_nonneg
    exact hs.trans (mul_le_mul_of_nonneg_right hscale (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  change |(∫ x, f x ∂(sampleLaw T (observation K .orbit order T))) -
    ∫ x, f x ∂(FieldLaws.haarFieldLaw F)| ≤ _
  rw [← actualFieldLaw_orbit K order T, FieldLaws.abs_expectation_sub_eq_norm hN _ _ hf.continuous]
  exact hcubic (l:ℝ) V l.coe_nonneg hV g hnorm hcoord

/-- Uniform arithmetic comparison for the actual field, with multiplicity.
Every bounded Lipschitz test is permitted. -/
theorem actual_orbit_haar_bound (order : RowOrder) (f : C(K, ℝ) → ℝ)
    {l : ℝ≥0} (hf : LipschitzWith l f) (hb : ∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      |(∫ x, f x ∂(sampleLaw T (observation K .orbit order T))) -
          ∫ x, f x ∂(cubicHaarField K order T)| ≤
        A * (fejerError (rows T) (mesh T) + modeError (rows T) (mesh T) T) := by
  obtain ⟨M,hM⟩ := hb
  let V := M + |f 0|
  have hM0 : 0 ≤ M := (dist_nonneg : 0 ≤ dist (f 0) (f 0)).trans (hM 0 0)
  have hV : 0 ≤ V := add_nonneg hM0 (abs_nonneg _)
  have hab (x : C(K, ℝ)) : |f x| ≤ V := by
    calc
      |f x| = |(f x - f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ V := add_le_add (by simpa only [Real.dist_eq] using hM x 0) le_rfl
  obtain ⟨C,_,hF⟩ := actual_orbit_haar_uniform K order
  let A := max (12 * Real.sqrt 2 * (l : ℝ)) (V * C)
  refine ⟨A, (mul_nonneg (by positivity : 0 ≤ 12 * Real.sqrt 2) l.coe_nonneg).trans
    (le_max_left _ _), ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,hF] with T hlog hT
  let n := rows T
  let m := mesh T
  have ht := hT f hf V hV hab
  have hsm : 0 ≤ fejerError n m := by
    unfold fejerError
    have hl : 0 ≤ Real.log (2 + (cutoff n : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cutoff n)])
    positivity
  have hmo : 0 ≤ modeError n m T := by unfold modeError; positivity
  apply ht.trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hsm)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hmo)

/-- The classical KMT coupling and compact Brownian last-passage theorem imply
the orbit marginal, the joint diagonal and the pointwise minimum. The
empirical-to-Haar comparison for the actual orbit is proved above. -/
theorem orbit_and_minimum_of_strong_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (order : RowOrder)
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map measurable_snd.aemeasurable)
        atTop (𝓝 sheet) ∧
      Tendsto (fun T => sampleLaw T (three K order T)) atTop
        (𝓝 (sheet.map (f := diagonal) (continuous_id.prodMk
          (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) ∧
      Tendsto (fun T => sampleLaw T (minimum K ∘ three K order T)) atTop (𝓝 sheet) := by
  have hcomp : OrbitFieldComparisons K order (cubicHaarField K order) brownian := by
    intro f hb hl
    obtain ⟨l,hl⟩ := hl
    obtain ⟨A,hA,ha⟩ := actual_orbit_haar_bound K order f hl hb
    let B := 2 * (l:ℝ) * s.constant
    have hr := cubicStrongRows_test_bound μ K (cubicHaarField K order) brownian s f hl hb
    refine ⟨max A B,?_⟩
    filter_upwards [ha,hr,Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ha hr hlog
    have hs : 0 ≤ fejerError (rows T) (mesh T) + modeError (rows T) (mesh T) T := by
      unfold fejerError modeError
      have ht : 0 ≤ Real.log (2 + (cutoff (rows T) : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cutoff (rows T))])
      positivity
    have hB : 0 ≤ brownianError (rows T) (mesh T) := by
      unfold brownianError
      have h := Real.log_nonneg (show 1 ≤ 2 + (mesh T : ℝ) by
        linarith [Nat.cast_nonneg (α := ℝ) (mesh T)])
      positivity
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs),
      hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)⟩
  have h := orbit_marginal_of_field_comparisons K order _ _ sheet hcomp hBrownian
  exact ⟨h,three_tendsto_diagonal K order sheet h,minimum_tendsto_sheet K order sheet h⟩

/-- Each actual observation field on the cubic schedule converges to the same
specified sheet under the named strong-row coupling and compact Brownian limit.
The sampling law is cumulative through T, weighted by analytic multiplicity.
For the Airy identification in the decreasing-row convention see DOV, Theorem 1.3. -/
theorem all_three_marginals_of_strong_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (order : RowOrder)
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    ∀ v : View, Tendsto (fun T => sampleLaw T (observation K v order T)) atTop (𝓝 sheet) := by
  have hj := (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hBrownian).2.1
  exact view_tendsto_of_diagonal K order sheet hj

#print axioms all_three_marginals_of_strong_rows

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
