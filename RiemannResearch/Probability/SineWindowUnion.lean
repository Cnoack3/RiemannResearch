import RiemannResearch.Probability.SineLocalProbability
import RiemannResearch.Probability.SineJanossyFiniteVolume
import RiemannResearch.Probability.JanossyInsertion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-! # Two-window Fredholm probabilities from the ordinary void functional

The exponential insertion operators commute. Expanding the two factors
separately and translating the second product measure gives the mixed series.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Probability.JanossyInsertion
open RiemannResearch.Analysis.DysonFourPoint

private def c (a : ℝ) (r : ℕ) : ℝ := (-a)^r / r.factorial

private theorem summable_c (a : ℝ) : Summable (fun r => ‖c a r‖) := by
  simpa [c,Real.norm_eq_abs,abs_div,abs_pow] using Real.summable_pow_div_factorial |a|

private theorem coefficient_volume (W : Window) (k : ℕ) (f : (Fin k → ℝ) → ℝ) :
    c W.length k * (∫ x, f x ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) =
    (-1:ℝ)^k / k.factorial * ∫ x in univ.pi fun _ : Fin k => W.carrier, f x := by
  rw [volume_pi,Measure.restrict_pi_pi,tuple_volume,integral_smul_measure]
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hl, smul_eq_mul]
  unfold c
  rw [neg_eq_neg_one_mul W.length,mul_pow]
  ring

private def mix (n : ℕ) {r s : ℕ} (x : Fin r → ℝ) (y : Fin s → ℝ) :=
  (sineGram (Sum.elim x (fun j => y j + n))).det

private theorem shifted_density (V : Window) (n : ℕ) {r : ℕ} (x : Fin r → ℝ) :
    density (V.translated n) x =
      ∑' s : ℕ, c V.length s *
        (∫ y, mix n x y ∂Measure.pi (fun _ : Fin s => (V.uniform : Measure ℝ))) := by
  unfold density
  apply tsum_congr
  intro s
  change c (V.translated n).length s * _ = _
  rw [coefficient_volume (V.translated n) s (fun y => (sineGram (Sum.elim x y)).det),
    coefficient_volume V s (mix n x)]
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => (V.translated n).measurable),
    ← integral_indicator (MeasurableSet.univ_pi fun _ => V.measurable),
    ← integral_add_right_eq_self _ (fun _ : Fin s => (n : ℝ))]
  refine congrArg (fun z : ℝ => (-1:ℝ)^s / s.factorial * z) ?_
  apply integral_congr_ae
  filter_upwards with y
  have he : y + (fun _ : Fin s => (n : ℝ)) ∈ univ.pi (fun _ => (V.translated n).carrier) ↔
      y ∈ univ.pi (fun _ => V.carrier) := by
    simp [Window.translated]
  change (univ.pi (fun _ : Fin s => (V.translated n).carrier)).indicator
      (fun z => (sineGram (Sum.elim x z)).det) (y + fun _ => (n : ℝ)) =
    (univ.pi (fun _ : Fin s => V.carrier)).indicator (mix n x) y
  by_cases hy : y ∈ univ.pi (fun _ : Fin s => V.carrier)
  · rw [Set.indicator_of_mem (he.mpr hy),Set.indicator_of_mem hy]
    rfl
  · rw [Set.indicator_of_notMem (mt he.mp hy),Set.indicator_of_notMem hy]

private theorem mix_int (U V : Window) (n r s : ℕ) :
    Integrable (fun p : (Fin r → ℝ) × (Fin s → ℝ) => mix n p.1 p.2)
      ((Measure.pi fun _ : Fin r => (U.uniform : Measure ℝ)).prod
        (Measure.pi fun _ : Fin s => (V.uniform : Measure ℝ))) := by
  have hc : Continuous (fun p : (Fin r → ℝ) × (Fin s → ℝ) => mix n p.1 p.2) := by
    let z (p : (Fin r → ℝ) × (Fin s → ℝ)) := Sum.elim p.1 (fun j => p.2 j + n)
    have hz (i) : Continuous (fun p => z p i) := by
      cases i with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr j => exact ((continuous_apply j).comp continuous_snd).add continuous_const
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Real.continuous_sinc.comp (continuous_const.mul ((hz i).sub (hz j)))
  exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun _ => norm_sineGram_det_le_one _)

private theorem integrated_density (U V : Window) (n r : ℕ) :
    (∫ x, density (V.translated n) x ∂Measure.pi (fun _ : Fin r => (U.uniform : Measure ℝ))) =
      ∑' s : ℕ, c V.length s * twoWindowMean U.uniform V.uniform r s n := by
  let M := Measure.pi fun _ : Fin r => (U.uniform : Measure ℝ)
  let N (s : ℕ) := Measure.pi fun _ : Fin s => (V.uniform : Measure ℝ)
  let F (s : ℕ) (x : Fin r → ℝ) := c V.length s * ∫ y, mix n x y ∂N s
  have hi (s : ℕ) : Integrable (F s) M :=
    (mix_int U V n r s).integral_prod_left.const_mul _
  have hs : Summable (fun s => ∫ x, ‖F s x‖ ∂M) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (summable_c V.length)
    intro s
    calc
      _ ≤ ∫ _x, ‖c V.length s‖ ∂M := by
        apply integral_mono (hi s).norm (integrable_const _)
        intro x
        dsimp only [F]
        rw [norm_mul]
        apply mul_le_of_le_one_right (norm_nonneg _)
        simpa using norm_integral_le_of_norm_le (μ := N s) (integrable_const (1 : ℝ))
          (ae_of_all _ fun y => show ‖mix n x y‖ ≤ 1 from norm_sineGram_det_le_one _)
      _ = _ := by simp [M]
  simp_rw [shifted_density]
  change (∫ x, ∑' s, F s x ∂M) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro s
  unfold F twoWindowMean
  rw [integral_const_mul]
  exact congrArg (fun z => c V.length s * z) (integral_prod _ (mix_int U V n r s)).symm

theorem windowSeries_union (U V : Window) (n : ℕ)
    (hd : Disjoint U.carrier (V.translated n).carrier) :
    windowSeries (joinWindows U (V.translated n)).uniform (joinWindows U (V.translated n)).length =
      twoWindowSeries U.uniform V.uniform U.length V.length n := by
  let T := V.translated n
  let B := joinWindows U T
  have hc : Commute (ins U) (ins T) :=
    ((op_commute (U.uniform : Measure ℝ) (T.uniform : Measure ℝ)).smul_left _).smul_right _
  have he : NormedSpace.exp (-ins B) = NormedSpace.exp (-ins U) * NormedSpace.exp (-ins T) := by
    rw [ins_decompose U T B hd rfl,neg_add]
    apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc.neg_left.neg_right
    all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  have first : windowSeries B.uniform B.length =
      ∑' r : ℕ, c U.length r *
        ∫ x, density T x ∂Measure.pi (fun _ : Fin r => (U.uniform : Measure ℝ)) := by
    rw [← density_zero B (Fin.elim0 : Fin 0 → ℝ), ← janossyTest_pack]
    have h0 : pack (Fin.elim0 : Fin 0 → ℝ) = 0 := by simp [pack]
    rw [h0,janossyTest,he,mul_apply_eq_comp]
    change NormedSpace.exp (-(U.length • op (U.uniform : Measure ℝ))) (janossyTest T) 0 = _
    rw [← neg_smul,exp_op_apply]
    simp only [insertTuple, add_zero, janossyTest_pack, c]
  let F (p : ℕ × ℕ) := (c U.length p.1 * c V.length p.2) *
    twoWindowMean U.uniform V.uniform p.1 p.2 n
  have hs : Summable F := by
    apply Summable.of_norm
    have major : Summable (fun p : ℕ × ℕ => ‖c U.length p.1‖ * ‖c V.length p.2‖) :=
      summable_mul_of_summable_norm (f := fun k => ‖c U.length k‖) (g := fun k => ‖c V.length k‖)
        (by simpa using summable_c U.length) (by simpa using summable_c V.length)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ major
    intro p
    unfold F
    rw [norm_mul,norm_mul]
    apply mul_le_of_le_one_right (by positivity)
    unfold twoWindowMean
    apply le_trans (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
      (ae_of_all _ fun _ => norm_sineGram_det_le_one _))
    simp
  change windowSeries B.uniform B.length = ∑' p, F p
  rw [first,hs.tsum_prod]
  apply tsum_congr
  intro r
  dsimp only [T]
  rw [integrated_density,← tsum_mul_left]
  apply tsum_congr
  intro s
  exact (mul_assoc _ _ _).symm

theorem voidLaw_of_single {P : Measure Config}
    (h : ∀ U : Window, P.real (void U.carrier) = windowSeries U.uniform U.length) :
    SineVoidLaw P := by
  refine ⟨h,fun U V => ?_⟩
  obtain ⟨a,b,hu⟩ := U.bounded
  obtain ⟨d,e,hv⟩ := V.bounded
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (b-d))] with n hn
  have hd : Disjoint U.carrier (V.translated n).carrier := by
    apply Set.disjoint_left.2
    intro x hx hy
    have h₁ := (hu hx).2
    have h₂ := (hv (show x - n ∈ V.carrier from hy)).1
    linarith
  have eq : void U.carrier ∩ advance^[n] ⁻¹' void V.carrier =
      void (joinWindows U (V.translated n)).carrier := by
    rw [preimage_void_iterate]
    ext x
    simp [void,joinWindows,forall_and]
  rw [eq,h,windowSeries_union U V n hd]

end RiemannResearch.Probability.OrderedPalm.Janossy
