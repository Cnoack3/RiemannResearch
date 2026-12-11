import RiemannResearch.RH.ParetoOccupationCorrelations
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.RH.SparseParetoZeroMarks
import RiemannResearch.RH.SparseParetoZeroResponse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical zero holes cannot have the fixed sparse Fredholm law

The uniform physical center makes all fixed translates of a bounded window
asymptotically equivalent for the vacancy event. The sparse Fredholm series
has distinct first variations in the window length at zero and at the
certified first ordinate. This argument uses only bounded observables.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.ActualZeroOrdinate
open MellinFrequency

/-- The unfolded point measure counts every signed occurrence label. -/
def vacancyEvent (x w : ℝ) : Set (Measure ℝ) := {m | m (Ioc x (x+w)) = 0}

theorem vacancyEvent_measurable (x w : ℝ) : MeasurableSet (vacancyEvent x w) :=
  (Measure.measurable_coe measurableSet_Ioc) (measurableSet_singleton 0)

def physicalHole (x w T : ℝ) : ℝ := (unfoldedLaw T).real (vacancyEvent x w)

/-- Total variation of the sampling heights controls every translated hole. -/
theorem physicalHole_shift_bound {T : ℝ} (hT : 1 < T) (x w : ℝ) :
    |physicalHole x w T - physicalHole 0 w T| ≤ min 1 (|x| / unfoldingScale T / T) := by
  have he : {t | (unfoldedConfiguration T t).map (fun y => y-x) ∈ vacancyEvent 0 w} =
      unfoldedConfiguration T ⁻¹' vacancyEvent x w := by
    ext t
    change ((unfoldedConfiguration T t).map (fun y => y-x)) (Ioc 0 (0+w)) = 0 ↔
      unfoldedConfiguration T t (Ioc x (x+w)) = 0
    have hs : (fun y : ℝ => y-x) ⁻¹' Ioc 0 (0+w) = Ioc x (x+w) := by
      ext y
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [Measure.map_apply (show Measurable (fun y : ℝ => y - x) from
      measurable_id.sub_const x) measurableSet_Ioc, hs]
  have hs := unfolded_event_shift_bound hT x (vacancyEvent_measurable 0 w)
  have hm : physicalHole x w T = (heightMeasure T).real
      (unfoldedConfiguration T ⁻¹' vacancyEvent x w) := by
    simp only [physicalHole, unfoldedLaw, measureReal_def,
      Measure.map_apply (measurable_unfoldedConfiguration T) (vacancyEvent_measurable x w)]
  rw [he, ← hm] at hs
  exact hs

theorem physicalHole_shift_tendsto (x w : ℝ) :
    Tendsto (fun T => physicalHole x w T - physicalHole 0 w T) atTop (𝓝 0) := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hlim : Tendsto (fun T : ℝ => |x| / unfoldingScale T / T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      ((tendsto_const_nhds (x := |x|)).mul
        (tendsto_inv_atTop_zero.comp hL)).mul tendsto_inv_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim.eventually_lt_const hε] with T hT he
  rw [Real.dist_eq, sub_zero]
  exact (physicalHole_shift_bound hT x w).trans_lt ((min_le_right _ _).trans_lt he)

def sparseHole (x w : ℝ) : ℝ := (localFredholm (Ioc x (x+w)) (-1)).re

def intensity (t : ℝ) : ℝ := (1 / (2 * Real.pi)) * (sparseKernel t t).re

theorem intensity_continuous : Continuous intensity := by
  unfold intensity
  simp only [ArithmeticCore.global_kernel_factor]
  have hk := ArithmeticCore.coreKernel_continuous_uniform.1.comp
    (continuous_id.prodMk continuous_id)
  exact continuous_const.mul (Complex.continuous_re.comp
    ((ArithmeticCore.continuous_envelope.mul hk).mul ArithmeticCore.continuous_envelope.star))

/-- The right derivative of one minus the hole, at zero window width. -/
theorem sparseHole_first_variation (x : ℝ) :
    Tendsto (fun w => (1 - sparseHole x w) / w) (𝓝[>] 0) (𝓝 (intensity x)) := by
  let m (w : ℝ) := ∫ t in x..(x+w), intensity t
  have hc := intensity_continuous
  have hd : HasDerivAt (fun y => ∫ t in x..y, intensity t) (intensity x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : Tendsto (fun w => m w / w) (𝓝[>] 0) (𝓝 (intensity x)) := by
    simpa [m, div_eq_inv_mul, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hw0 : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlo : Tendsto (fun w => m w / w - w * (m w / w)^2) (𝓝[>] 0) (𝓝 (intensity x)) := by
    simpa only [zero_mul, sub_zero] using ht.sub (hw0.mul (ht.pow 2))
  have hb : ∀ᶠ w in 𝓝[>] (0 : ℝ),
      m w / w - w * (m w / w)^2 ≤ (1 - sparseHole x w) / w ∧
      (1 - sparseHole x w) / w ≤ m w / w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    change 0 < w at hw
    obtain ⟨R,hR⟩ := exists_nat_ge (|x|+w)
    have hB : Ioc x (x+w) ⊆ box R := by
      intro t ht'
      exact ⟨by linarith [ht'.1, neg_le_abs x], by linarith [ht'.2, le_abs_self x]⟩
    have hm : m w = ∑' k, mass (Ioc x (x+w)) k := by
      rw [← diagonal_integral_eq_mass hB]
      dsimp only [m, intensity]
      rw [intervalIntegral.integral_of_le (by linarith : x ≤ x+w), integral_const_mul,
        frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)), smul_eq_mul]
    have hr := fredholm_response_remainder hB measurableSet_Ioc (s := 1) ⟨zero_le_one, le_rfl⟩
    dsimp only at hr
    rw [← hm] at hr
    simp only [Complex.ofReal_one, one_mul] at hr
    change 0 ≤ sparseHole x w - 1 + m w ∧ sparseHole x w - 1 + m w ≤ (m w)^2 at hr
    constructor
    · rw [show m w / w - w * (m w / w)^2 = (m w - (m w)^2) / w by field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [hr.2]) hw.le
    · exact div_le_div_of_nonneg_right (by linarith only [hr.1]) hw.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem intensity_zero_pos : 0 < intensity 0 := by
  have hr : row 0 ≠ 0 := by
    intro he
    have h := row_coord (ArithmeticCore.sparse_good_of_core_good (ArithmeticCore.coreGood_all 0)) 0
    rw [he] at h
    exact ZeroQuadrature.first_feature_at_origin_ne_zero h.symm
  rw [intensity, sparseKernel_diagonal]
  exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hr))

/-- For one rational translate, every sufficiently small width gives
incompatible candidate limits. Only the two bounded vacancy events enter. -/
theorem incompatible_physical_holes :
    ∃ q : ℚ, ∀ᶠ w in 𝓝[>] (0 : ℝ), sparseHole 0 w < sparseHole q w ∧
      ¬ (Tendsto (physicalHole 0 w) atTop (𝓝 (sparseHole 0 w)) ∧
          Tendsto (physicalHole q w) atTop (𝓝 (sparseHole q w))) := by
  obtain ⟨ρ, hcut, _, _, hline, _⟩ :=
    RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate
  have hρ : criticalPoint ρ.im = ρ := by
    apply Complex.ext <;> simp [criticalPoint, hline, Complex.mul_im]
  have hz : riemannZeta (criticalPoint ρ.im) = 0 := by
    rw [hρ]
    exact (mem_cutoff_iff_zeta.mp (show ρ ∈ cutoff 15 by simp [hcut])).1
  have hzero : intensity ρ.im = 0 := by simp [intensity, kernel_at_critical_zero hz]
  have hd : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  obtain ⟨q,hq⟩ := hd.exists_mem_open
    (show IsOpen {y | intensity y < intensity 0} from
      isOpen_lt intensity_continuous continuous_const)
    ⟨ρ.im, hzero.trans_lt intensity_zero_pos⟩
  change intensity q < intensity 0 at hq
  refine ⟨q, ?_⟩
  have hdiff := (sparseHole_first_variation 0).sub (sparseHole_first_variation q)
  filter_upwards [self_mem_nhdsWithin, hdiff.eventually_const_lt (sub_pos.mpr hq)] with w hw hw'
  change 0 < w at hw
  have hlt : sparseHole 0 w < sparseHole q w := by
    have hh := (div_lt_div_iff_of_pos_right hw).mp (sub_pos.mp hw')
    linarith only [hh]
  refine ⟨hlt, ?_⟩
  rintro ⟨h0,h1⟩
  exact hlt.ne (sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h0)
    (physicalHole_shift_tendsto q w))).symm

/-- The obstruction already applies on the countable family of rational intervals. -/
theorem not_all_rational_physical_holes_sparse :
    ¬ ∀ x w : ℚ, 0 < w → Tendsto (physicalHole x w) atTop (𝓝 (sparseHole x w)) := by
  intro h
  obtain ⟨q, hq⟩ := incompatible_physical_holes
  let w (n : ℕ) : ℚ := 1 / ((n : ℚ)+1)
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have ht : Tendsto (fun n => (w n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [w] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), ?_⟩
    exact Eventually.of_forall fun n => (show (0 : ℝ) < (w n : ℝ) by exact_mod_cast hw n)
  obtain ⟨n, _, hn⟩ := (ht.eventually hq).exists
  exact hn ⟨by simpa only [Rat.cast_zero] using h 0 (w n) (hw n), h q (w n) (hw n)⟩

/-- The first R columns contribute at most R. Starting at R, the sparse
selection already gives geometric tails on this same box. -/
theorem box_mass_upper (R : ℕ) :
    (∑' k, mass (box R) k) ≤ (R : ℝ) + 2 * (1 / 2 : ℝ) ^ R := by
  have hunit (k : ℕ) : mass (box R) k ≤ 1 := by
    have h := mass_mono (Set.subset_univ (box R)) k
    simpa only [mass, MellinSpectralMass.localMellinModeMass,
      Measure.restrict_univ, OccupationLaw.mode_norm_integral] using h
  have hhead : (∑ k ∈ Finset.range R, mass (box R) k) ≤ (R : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.range R)
      (g := fun _ => (1 : ℝ)) (fun k _ => hunit k))
  rw [← (mass_summable (B := box R) (R := R) Subset.rfl).sum_add_tsum_nat_add R]
  exact add_le_add hhead (mass_tail (B := box R) (R := R) (N := R) Subset.rfl le_rfl).2

/-- Mean of the unweighted microscopic count, with every occurrence label. -/
def unweightedZeroMean (B : Set ℝ) (T : ℝ) : ℝ :=
  ∫ t, physicalTest (k := 0) (fun v => B.indicator (fun _ : ℝ => (1 : ℝ)) (v 0)) T t
    ∂heightMeasure T

theorem box_mean_tendsto (R : ℕ) :
    Tendsto (unweightedZeroMean (box R)) atTop (𝓝 (2 * (R : ℝ))) := by
  have h := first_factorial_borel (box R) (box R) measurableSet_Icc isCompact_Icc Subset.rfl
  have he : volume.real (box R) = 2 * (R : ℝ) := by
    rw [box, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [(Nat.cast_nonneg (α := ℝ) R)])]
    ring
  rw [he] at h
  exact h

/-- Uniform obstruction for every positive thinning of the sparse Fredholm
response, compared against the unweighted first statistic. -/
theorem box_response_gap (R : ℕ) {a : ℝ} (ha : a < (R : ℝ) - 2 * (1 / 2 : ℝ) ^ R) :
    ∀ᶠ T in atTop, ∀ s ∈ Ioc (0 : ℝ) 1,
      a < unweightedZeroMean (box R) T -
        (1 - (localFredholm (box R) (-(s : ℂ))).re) / s := by
  have he := (box_mean_tendsto R).eventually_const_lt
    (show a + ((R : ℝ) + 2 * (1 / 2 : ℝ) ^ R) < 2 * (R : ℝ) by linarith)
  filter_upwards [he] with T hT
  intro s hs
  have hr := (fredholm_response_remainder (B := box R) (R := R)
    Subset.rfl measurableSet_Icc (s := s) ⟨hs.1.le, hs.2⟩).1
  have hq : (1 - (localFredholm (box R) (-(s : ℂ))).re) / s ≤ ∑' k, mass (box R) k := by
    apply (div_le_iff₀ hs.1).mpr
    linarith only [hr]
  linarith only [hT, hq, box_mass_upper R]

end RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
