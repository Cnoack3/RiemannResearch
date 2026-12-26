import RiemannResearch.Analysis.SinePalmGapBlockSieve
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Joint sine-Palm density for arbitrary forward blocks

The reduced Palm factorial moment formula is the model input (Shirai and
Takahashi, JFA 205, 2003, Theorem 6.5). See also arXiv:2311.13441, §5.2
for consecutive positions, and equation (A) of the 26 December 2026 note
"Prime-power Gram matrices and GUE". No actual zero limit is assumed here.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SinePalmJanossy
open RiemannResearch.RH.Pareto.ResidueMellin SinePalmRankTail SinePalmGapBlockSieve

def joined {m r : ℕ} (x : Fin m → ℝ) (y : Fin r → ℝ) : Fin m ⊕ Fin r → ℝ :=
  Sum.elim x y

def rho {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) : ℝ :=
  (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det

theorem rho_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) :
    0 ≤ rho z ∧ rho z ≤ 1 :=
  ⟨(reducedSineKernel_posSemidef z).det_nonneg, reducedSineKernel_det_le_one z⟩

theorem rho_continuous {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (rho (ι := ι)) := by
  unfold rho reducedSineKernel
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop

/-- Insert the Palm point at zero, then take the Schur complement of its unit block. -/
theorem rho_anchor {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) :
    let p : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 0) z
    (Matrix.of fun i j => Real.sinc (Real.pi * (p i - p j))).det = rho z := by
  let b : Matrix Unit ι ℝ := Matrix.of fun _ j => Real.sinc (Real.pi * z j)
  let c : Matrix ι Unit ℝ := Matrix.of fun i _ => Real.sinc (Real.pi * z i)
  let D : Matrix ι ι ℝ := Matrix.of fun i j => Real.sinc (Real.pi * (z i - z j))
  intro p
  have he : (Matrix.of fun i j => Real.sinc (Real.pi * (p i - p j))) =
      Matrix.fromBlocks 1 b c D := by
    ext i j
    cases i <;> cases j <;> simp [p, b, c, D, Real.sinc_neg]
  rw [he, Matrix.det_fromBlocks_one₁₁, rho]
  congr 1
  ext i j
  simp [D, c, b, Matrix.mul_apply, reducedSineKernel]

def cumulative (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

def positions (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  Matrix.toLin' (cumulative m)

theorem positions_apply {m : ℕ} (s : Fin m → ℝ) (i : Fin m) :
    positions m s i = ∑ j ∈ Finset.Iic i, s j := by
  have he : Finset.Iic i = Finset.univ.filter (fun j => j ≤ i) := by ext; simp
  rw [he, Finset.sum_filter]
  simp [positions, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cumulative, ite_mul]

theorem positions_det (m : ℕ) : LinearMap.det (positions m) = 1 := by
  rw [positions, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular]
  · simp [cumulative]
  · intro i j hij
    change i < j at hij
    simpa [cumulative] using hij

theorem positions_preserves (m : ℕ) :
    MeasurePreserving (positions m) volume volume := by
  refine ⟨(positions m).continuous_of_finiteDimensional.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (positions m).continuous_of_finiteDimensional.measurable hs,
    Measure.addHaar_preimage_linearMap volume (f := positions m) (by simp [positions_det])]
  simp [positions_det]

/-- The extra coordinates lie strictly before the final marked position.
Their order is immaterial and is compensated by the factorial. -/
def extra (b : ℝ) (r : ℕ) : Set (Fin r → ℝ) := Set.univ.pi fun _ => Ioo 0 b

def coeff {d : ℕ} (r : ℕ) (x : Fin (d + 1) → ℝ) : ℝ :=
  (∫ y in extra (x (Fin.last d)) r, rho (joined x y)) / r.factorial

def density {d : ℕ} (x : Fin (d + 1) → ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ)^r * coeff r x

theorem coeff_measurable {d : ℕ} (r : ℕ) :
    Measurable (coeff (d := d) r) := by
  let f := fun (p : (Fin (d + 1) → ℝ) × (Fin r → ℝ)) => rho (joined p.1 p.2)
  have hf : Continuous f := by
    refine rho_continuous.comp (f := fun p : (Fin (d + 1) → ℝ) × (Fin r → ℝ) => joined p.1 p.2) ?_
    apply continuous_pi
    intro i
    cases i <;> simp only [joined, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  let U : Set ((Fin (d + 1) → ℝ) × (Fin r → ℝ)) :=
    {p | ∀ i, 0 < p.2 i ∧ p.2 i < p.1 (Fin.last d)}
  have hU : MeasurableSet U := by
    simp only [U, Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
  have hi : StronglyMeasurable (U.indicator f) := hf.stronglyMeasurable.indicator hU
  have he : coeff (d := d) r = fun x =>
      (∫ y : Fin r → ℝ, U.indicator f (x,y)) / (r.factorial : ℝ) := by
    funext x
    unfold coeff
    rw [← integral_indicator (show MeasurableSet (extra (x (Fin.last d)) r) from
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    simp [Set.indicator, U, extra, f]
  rw [he]
  exact (hi.integral_prod_right' (ν := volume)).measurable.div_const _

theorem coeff_bounds {d : ℕ} {x : Fin (d + 1) → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hx : x (Fin.last d) ≤ Q) (r : ℕ) :
    0 ≤ coeff r x ∧ coeff r x ≤ Q^r / r.factorial := by
  let B := extra (x (Fin.last d)) r
  let D := Set.univ.pi fun _ : Fin r => Ioc 0 Q
  have hsub : B ⊆ D := fun y hy i hi => ⟨(hy i hi).1, (hy i hi).2.le.trans hx⟩
  have hfin : volume D ≠ ⊤ := by simp [D, Real.volume_pi_Ioc]
  have hv : volume.real D = Q^r := by
    simpa [Measure.real, D] using (Real.volume_pi_Ioc_toReal
      (a := fun _ : Fin r => (0 : ℝ)) (b := fun _ => Q) (fun _ => hQ))
  constructor
  · exact div_nonneg (integral_nonneg fun y => (rho_bounds (joined x y)).1) (by positivity)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hi : IntegrableOn (fun _ : Fin r → ℝ => (1 : ℝ)) B :=
      (integrableOn_const hfin : IntegrableOn (fun _ => (1 : ℝ)) D).mono_set hsub
    have h := norm_integral_le_of_norm_le (μ := volume.restrict B)
        (f := fun y => rho (joined x y)) hi (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (rho_bounds _).1]
          exact (rho_bounds _).2)
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans ((ENNReal.toReal_mono hfin
      (measure_mono hsub)).trans_eq hv))

theorem density_series {d : ℕ} (x : Fin (d + 1) → ℝ) :
    Summable (fun r : ℕ => (-1 : ℝ)^r * coeff r x) ∧
    (∑' r : ℕ, ‖(-1 : ℝ)^r * coeff r x‖) ≤ Real.exp (max 0 (x (Fin.last d))) := by
  let Q := max 0 (x (Fin.last d))
  have hs := NormedSpace.expSeries_div_hasSum_exp Q
  have hu (r : ℕ) : ‖(-1 : ℝ)^r * coeff r x‖ ≤ Q ^ r / r.factorial := by
    obtain ⟨hp,hb⟩ := coeff_bounds (x := x) (le_max_left 0 _) (le_max_right _ _) r
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp, Q] using hb
  have ha : Summable (fun r : ℕ => (-1 : ℝ)^r * coeff r x) := hs.summable.of_norm_bounded hu
  exact ⟨ha, (ha.norm.tsum_le_tsum hu hs.summable).trans_eq
    (by rw [hs.tsum_eq, ← Real.exp_eq_exp_ℝ])⟩

/-- The marked tuples in a fixed event are counted on each sample.
The skip count is the number of unmarked points up to the final mark.
The factorial moment identity involves all eligible tuples, with no
consecutiveness requirement. -/
theorem event_density {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → Finset ι) (s : Ω → ι → ℕ)
    {d : ℕ} (E : Set (Fin (d + 1) → ℝ)) (hE : MeasurableSet E) (hfin : volume E ≠ ⊤)
    {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ x ∈ E, x (Fin.last d) ≤ Q)
    (hi : ∀ r : ℕ, Integrable (fun w => ∑ c ∈ C w, ((s w c).choose r : ℝ)) μ)
    (hm : Integrable (fun w => ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0) μ)
    (hPalm : ∀ r : ℕ, (∫ w, ∑ c ∈ C w, ((s w c).choose r : ℝ) ∂μ) =
       ∫ x in E, coeff r x) :
    (∫ w, ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0 ∂μ) =
      ∫ x in E, density x := by
  let ν := volume.restrict E
  let F := fun r : ℕ => fun x : Fin (d + 1) → ℝ => (-1 : ℝ)^r * coeff r x
  let K := fun r : ℕ => Q^r / r.factorial
  have hk (r : ℕ) : Integrable (fun _ => K r) ν := integrableOn_const hfin
  have hu (r : ℕ) : ∀ᵐ x ∂ν, ‖F r x‖ ≤ K r := by
    filter_upwards [ae_restrict_mem hE] with x hx
    obtain ⟨hp,h⟩ := coeff_bounds (x := x) hQ (hb x hx) r
    simpa [F, K, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp] using h
  have hF (r : ℕ) : Integrable (F r) ν :=
    (hk r).mono' ((measurable_const.mul (coeff_measurable r)).aestronglyMeasurable) (hu r)
  have hs : Summable (fun r => ∫ x, ‖F r x‖ ∂ν) := by
    apply ((NormedSpace.expSeries_div_hasSum_exp Q).summable.mul_left (volume.real E)).of_norm_bounded
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply (integral_mono_ae (hF r).norm (hk r) (hu r)).trans_eq
    simp [ν, K, Measure.real]
  have hsum : Summable (fun r => ∫ x, F r x ∂ν) :=
    hs.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  let good (w : Ω) := ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0
  let count (w : Ω) (r : ℕ) := ∑ c ∈ C w, ((s w c).choose r : ℝ)
  let poly (R : ℕ) (w : Ω) := ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * count w r
  have hpoly (R : ℕ) : Integrable (poly R) μ :=
    integrable_finsetSum _ fun r _ => (hi r).const_mul _
  have hInt (R : ℕ) : (∫ w, poly R w ∂μ) =
      ∑ r ∈ Finset.range R, ∫ x, F r x ∂ν := by
    simp only [poly, count, F, ν, integral_finsetSum _ (fun r _ => (hi r).const_mul ((-1 : ℝ)^r)),
      integral_const_mul, hPalm]
  have herr (R : ℕ) : ‖(∫ w, good w ∂μ) - ∑ r ∈ Finset.range R, ∫ x, F r x ∂ν‖ ≤
      ∫ x, ‖F R x‖ ∂ν := by
    have he : (∫ x, ‖F R x‖ ∂ν) = ∫ x in E, coeff R x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      have hp := (coeff_bounds (x := x) hQ (hb x hx) R).1
      simp [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    rw [← hInt, ← integral_sub hm (hpoly R), he, ← hPalm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hm.sub (hpoly R)).norm (hi R) ?_)
    intro w
    simpa only [Real.norm_eq_abs, good, poly, count, Pi.sub_apply] using
      marked_sieve_error (C w) (s w) R
  have hz := squeeze_zero_norm herr hs.tendsto_atTop_zero
  have hlim := (tendsto_const_nhds (x := ∫ w, good w ∂μ) (f := atTop)).sub
    hsum.hasSum.tendsto_sum_nat
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim hz)).trans
    (integral_tsum_of_summable_integral_norm hF hs)

theorem positions_embedding (m : ℕ) : MeasurableEmbedding (positions m) := by
  have hinj : Function.Injective (positions m) := by
    intro x y h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he : Finset.Iic i = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
        omega
      have hsum : ∑ j ∈ Finset.Iio i, x j = ∑ j ∈ Finset.Iio i, y j :=
        Finset.sum_congr rfl fun j hj => ih j (Finset.mem_Iio.mp hj)
      have h' := congrFun h i
      rw [positions_apply, positions_apply, he, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), hsum] at h'
      exact add_right_cancel h'
  exact (LinearEquiv.ofInjectiveEndo (positions m) hinj).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- Equation (A) in successive gap coordinates. The inputs give the factorial
counts of all marked tuples in the event, including those with skipped points. -/
theorem joint_gap_density {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → Finset ι) (s : Ω → ι → ℕ)
    {d : ℕ} (B : Set (Fin (d + 1) → ℝ)) (hB : MeasurableSet B)
    (hfin : volume B ≠ ⊤) {Q : ℝ} (hQ : 0 ≤ Q)
    (hb : ∀ g ∈ B, ∑ i, g i ≤ Q)
    (hi : ∀ r : ℕ, Integrable (fun w => ∑ c ∈ C w, ((s w c).choose r : ℝ)) μ)
    (hm : Integrable (fun w => ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0) μ)
    (hPalm : ∀ r : ℕ, (∫ w, ∑ c ∈ C w, ((s w c).choose r : ℝ) ∂μ) =
       ∫ x in positions (d + 1) '' B, coeff r x) :
    (∫ w, ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0 ∂μ) =
      ∫ g in B, density (positions (d + 1) g) := by
  rw [← (positions_preserves (d + 1)).setIntegral_image_emb
      (positions_embedding (d + 1)) density B]
  apply event_density μ C s _ ((positions_embedding _).measurableSet_image' hB) _ hQ _ hi hm hPalm
  · rw [Measure.addHaar_image_linearMap, positions_det]
    simpa using hfin
  · rintro _ ⟨g, hg, rfl⟩
    rw [positions_apply, show Finset.Iic (Fin.last d) = Finset.univ by
      ext j; simp [Fin.le_last]]
    exact hb g hg

/-- A plan chooses the number of labels to skip before each successive mark.
The labels are positive, with label zero reserved for the Palm point. -/
def marked {m : ℕ} (z : ℕ → ℝ) (c : Fin m → ℕ) (i : Fin m) : ℝ :=
  z (i.val + 1 + ∑ j ∈ Finset.Iic i, c j)

def skips {m : ℕ} (c : Fin m → ℕ) : ℕ := ∑ j, c j

theorem skips_zero {m : ℕ} (c : Fin m → ℕ) : skips c = 0 ↔ c = 0 := by
  simp only [skips, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- The count of consecutive marked tuples is exactly an indicator.
No distributional input is used for this step. -/
theorem no_skip_count {m : ℕ} (z : ℕ → ℝ) (g : Fin m → ℝ)
    (hg : ∀ i : Fin m, z (i.val + 1) = positions m g i)
    (C : Finset (Fin m → ℕ)) (B : Set (Fin m → ℝ))
    (hC : ∀ c, c ∈ C ↔ marked z c ∈ positions m '' B) :
    (∑ c ∈ C, if skips c = 0 then (1 : ℝ) else 0) =
      B.indicator (fun _ => (1 : ℝ)) g := by
  classical
  have h0 : marked z (0 : Fin m → ℕ) = positions m g := by
    funext i
    simpa [marked] using hg i
  have he : (0 : Fin m → ℕ) ∈ C ↔ g ∈ B := by
    rw [hC, h0]
    constructor
    · rintro ⟨v, hv, hv'⟩
      rwa [← (positions_embedding m).injective hv']
    · exact fun hg' => ⟨_, hg', rfl⟩
  simp [skips_zero, he, Set.indicator]

/-- Joint probability density on a bounded Borel gap event. The factorial
moment hypothesis counts *all* eligible tuples. It does not give the law
of the first marks, which is obtained here by sieving and change of variables. -/
theorem gap_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (z : Ω → ℕ → ℝ) (g : Ω → Fin (d + 1) → ℝ) (hg : Measurable g)
    (hz : ∀ w (i : Fin (d + 1)), z w (i.val + 1) = positions (d + 1) (g w) i)
    (B : Set (Fin (d + 1) → ℝ)) (hB : MeasurableSet B)
    (hfin : volume B ≠ ⊤) {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ t ∈ B, ∑ i, t i ≤ Q)
    (C : Ω → Finset (Fin (d + 1) → ℕ))
    (hC : ∀ w c, c ∈ C w ↔ marked (z w) c ∈ positions (d + 1) '' B)
    (hi : ∀ r : ℕ, Integrable (fun w => ∑ c ∈ C w, ((skips c).choose r : ℝ)) μ)
    (hPalm : ∀ r : ℕ, (∫ w, ∑ c ∈ C w, ((skips c).choose r : ℝ) ∂μ) =
       ∫ x in positions (d + 1) '' B, coeff r x) :
    μ.real (g ⁻¹' B) = ∫ t in B, density (positions (d + 1) t) := by
  classical
  have hm := hg hB
  have he : (fun w => ∑ c ∈ C w, if skips c = 0 then (1 : ℝ) else 0) =
      (g ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    funext w
    rw [no_skip_count (z w) (g w) (hz w) (C w) B (hC w)]
    simp [Set.indicator]
  have hi' : Integrable (fun w => ∑ c ∈ C w, if skips c = 0 then (1 : ℝ) else 0) μ := by
    rw [he]
    exact (integrable_const _).indicator hm
  have hh := joint_gap_density μ C (fun _ => skips) B hB hfin hQ hb hi hi' hPalm
  change (∫ w, ∑ c ∈ C w, if skips c = 0 then (1 : ℝ) else 0 ∂μ) = _ at hh
  rw [he, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hh
  exact hh

end RiemannResearch.Analysis.SinePalmJanossy
