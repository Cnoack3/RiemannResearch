import RiemannResearch.Analysis.SineFredholmSmallWidth
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SinePalmWindowModulus
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.OccupiedWindowPalm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Stationary sine occupation is the integrated Palm survival function

The strict-minimum decomposition adapts the maximum partition in
SinePalmFirstGapFredholm. A translation of the other points followed by the
Schur complement gives the stationary-to-Palm identity coefficient by
coefficient. No probabilistic realization is used.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open SinePalmGapBlockSieve SinePalmRankTail
open RiemannResearch.RH.Pareto.ResidueMellin

private def cube (s : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  univ.pi fun _ => Ioc 0 s

private def sDet {k : ℕ} (z : Fin k → ℝ) := (stationarySineGram z).det

private theorem sDet_integrableOn (s : ℝ) (k : ℕ) :
    IntegrableOn (sDet (k := k)) (cube s k) := by
  have hc : Continuous (sDet (k := k)) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))
  refine (integrableOn_const (by simp [cube, Real.volume_pi_Ioc]) :
    IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) (cube s k)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, sDet, abs_of_nonneg (stationarySineGram_det_bounds z).1]
  exact (stationarySineGram_det_bounds z).2


private def minCell {k : ℕ} (i : Fin k) : Set (Fin k → ℝ) :=
  {z | ∀ j, j ≠ i → z i < z j}

private theorem minCell_measurable {k : ℕ} (i : Fin k) : MeasurableSet (minCell i) := by
  classical
  have h :
      minCell i = ⋂ j : Fin k, if j = i then univ else {z : Fin k → ℝ | z i < z j} := by
    ext z
    simp only [minCell, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hz j
      by_cases hj : j = i <;> simp [hj, hz j]
    · intro hz j hj
      simpa [hj] using hz j
  rw [h]
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem sum_minCells {k : ℕ} (i₀ : Fin k) (z : Fin k → ℝ) :
    (∑ i, (minCell i).indicator sDet z) = sDet z := by
  classical
  by_cases hi : Function.Injective z
  · obtain ⟨i, _, hmax⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) z
      ⟨i₀, Finset.mem_univ _⟩
    have hmi : z ∈ minCell i :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_univ _)) (fun h => hj (hi h).symm)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact indicator_of_mem hmi _
    · intro j _ hj
      apply indicator_of_notMem
      exact fun hm => lt_asymm (hmi j hj) (hm i hj.symm)
  · have hz : sDet z = 0 := by
      obtain ⟨i,j,hij,hEq⟩ := Function.not_injective_iff.mp hi
      unfold sDet stationarySineGram
      apply Matrix.det_zero_of_row_eq (Ne.symm hEq)
      funext l
      simp only [Matrix.of_apply, hij]
    simp [Set.indicator_apply, hz]

private theorem integral_minCells_eq {s : ℝ} {k : ℕ} (a i : Fin k) :
    (∫ z in cube s k, (minCell i).indicator sDet z) =
      ∫ z in cube s k, (minCell a).indicator sDet z := by
  classical
  let p := Equiv.swap i a
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) p
  have he (z : Fin k → ℝ) (j : Fin k) : e z (p j) = z j :=
    by
      simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin k => ℝ) p z j)
  have hpa : p i = a := Equiv.swap_apply_left i a
  have hb : e ⁻¹' cube s k = cube s k := by
    ext z
    constructor
    · intro hz j _
      exact (he z j) ▸ hz (p j) (Set.mem_univ _)
    · intro hz j _
      obtain ⟨l, rfl⟩ := p.surjective j
      rw [he]
      exact hz l (Set.mem_univ _)
  have hm (z : Fin k → ℝ) : e z ∈ minCell a ↔ z ∈ minCell i := by
    constructor
    · intro h j hj
      have hne : p j ≠ a := fun hEq => hj (p.injective (hEq.trans hpa.symm))
      simpa only [← hpa, he] using h (p j) hne
    · intro h j hj
      obtain ⟨l, rfl⟩ := p.surjective j
      have hne : l ≠ i := fun hEq => hj ((congrArg p hEq).trans hpa)
      simpa only [← hpa, he] using h l hne
  have hd (z : Fin k → ℝ) : sDet (e z) = sDet z := by
    unfold sDet stationarySineGram
    rw [← Matrix.det_submatrix_equiv_self p (Matrix.of
      (fun (i j : Fin k) => Real.sinc (Real.pi * (e z i - e z j))))]
    congr 1
    ext j l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, he]
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) p).setIntegral_preimage_emb
    e.measurableEmbedding ((minCell a).indicator (sDet (k := k))) (cube s k)
  rw [hb] at h
  refine h.symm.trans ?_ |>.symm
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    change (minCell a).indicator sDet (e z) = (minCell i).indicator sDet z
    simp only [Set.indicator_apply, hm, hd])

private theorem cube_integral_eq_card_mul_min {s : ℝ} {k : ℕ} (a : Fin k) :
    (∫ z in cube s k, sDet z) =
      (k : ℝ) * ∫ z in cube s k, (minCell a).indicator sDet z := by
  classical
  calc
    _ = ∫ z in cube s k, ∑ i, (minCell i).indicator sDet z :=
      integral_congr_ae (ae_of_all _ fun z => (sum_minCells a z).symm)
    _ = ∑ i : Fin k, ∫ z in cube s k, (minCell i).indicator sDet z := by
      rw [integral_finsetSum _ (fun i _ =>
        (sDet_integrableOn s k).indicator (minCell_measurable i))]
    _ = _ := by
      simp_rw [integral_minCells_eq a]
      simp

private def reduced {k : ℕ} (z : Fin k → ℝ) :=
  (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det

private theorem slice {s t : ℝ} (ht : t ∈ Icc 0 s) (k : ℕ) :
    (∫ z in cube s k, {z : Fin k → ℝ | ∀ j, t < z j}.indicator
      (fun z => reduced (fun j => z j - t)) z) =
      ∫ z in cube (s-t) k, reduced z := by
  classical
  let B := univ.pi (fun _ : Fin k => Ioc t s)
  let c := fun _ : Fin k => t
  have he : (fun z => z - c) ⁻¹' cube (s-t) k = B := by
    ext z
    simp only [mem_preimage, cube, B, mem_pi, Pi.sub_apply, c, mem_Ioc, sub_pos,
      sub_le_sub_iff_right]
  have hem : MeasurableEmbedding (fun z => z - c) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-c)).measurableEmbedding
  have h := (measurePreserving_sub_right volume c).setIntegral_preimage_emb hem reduced
    (cube (s-t) k)
  rw [he] at h
  have hm : MeasurableSet {z : Fin k → ℝ | ∀ j, t < z j} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [setIntegral_indicator hm]
  have hb : cube s k ∩ {z : Fin k → ℝ | ∀ j, t < z j} = B := by
    ext z
    exact ⟨fun h j hj => ⟨h.2 j,(h.1 j hj).2⟩,
      fun h => ⟨fun j hj => ⟨ht.1.trans_lt (h j hj).1,(h j hj).2⟩, fun j => (h j (mem_univ _)).1⟩⟩
  rw [hb]
  exact h


private theorem first_min_integral {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∫ z in cube s (k+1), (minCell 0).indicator sDet z) =
      ∫ t in (0:ℝ)..s, ∫ z in cube t k, reduced z := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let B := (Ioc (0:ℝ) s) ×ˢ cube s k
  let f := (minCell (0 : Fin (k+1))).indicator sDet
  let g : ℝ × (Fin k → ℝ) → ℝ := fun p => f (e.symm p)
  have e0 (x) : (e x).1 = x 0 := rfl
  have es (x) (i : Fin k) : (e x).2 i = x i.succ := by
    change x ((0 : Fin (k+1)).succAbove i) = _
    rw [Fin.succAbove_zero]
  have ee (p : ℝ × (Fin k → ℝ)) : e.symm p 0 = p.1 := by
    rw [← e0 (e.symm p), e.apply_symm_apply]
  have ee' (p : ℝ × (Fin k → ℝ)) (i : Fin k) : e.symm p i.succ = p.2 i := by
    rw [← es (e.symm p) i, e.apply_symm_apply]
  have hb : e ⁻¹' B = cube s (k+1) := by
    ext x
    refine ⟨fun h i _ => ?_, fun h => ⟨h 0 (mem_univ _),fun i _ => ?_⟩⟩
    · cases i using Fin.cases with
      | zero => exact h.1
      | succ i => rw [← es x i]; exact h.2 i (mem_univ _)
    · rw [es]; exact h i.succ (mem_univ _)
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hg : IntegrableOn g B (volume.prod volume) := by
    have hi : IntegrableOn f (cube s (k+1)) :=
      (sDet_integrableOn _ _).indicator (minCell_measurable _)
    have hpre : IntegrableOn (g ∘ e) (e ⁻¹' B) := by
      simp only [hb, Function.comp_def, g, e.symm_apply_apply]
      exact hi
    exact (hp.integrableOn_comp_preimage e.measurableEmbedding).mp hpre
  have h := hp.setIntegral_preimage_emb e.measurableEmbedding g B
  rw [hb, setIntegral_prod g hg] at h
  simp only [g, e.symm_apply_apply] at h
  change (∫ x in cube s (k+1), f x) = _
  rw [h, ← intervalIntegral.integral_of_le hs]
  have hx (t : ℝ) (ht : t ∈ Icc 0 s) :
      (∫ z in cube s k, f (e.symm (t,z))) = ∫ z in cube (s-t) k, reduced z := by
    rw [← slice ht k]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hm : e.symm (t,z) ∈ minCell 0 ↔ ∀ j, t < z j := by
      constructor
      · intro h j
        simpa only [ee, ee'] using h j.succ (Fin.succ_ne_zero _)
      · intro h i hi
        cases i using Fin.cases with
        | zero => exact (hi rfl).elim
        | succ j => simpa only [ee,ee'] using h j
    simp only [f, Set.indicator_apply, hm, Set.mem_ofPred_eq, sDet,
      stationarySineGram_det_succ, ee, ee', reduced]
  refine Eq.trans (intervalIntegral.integral_congr (fun t ht => hx t ?_)) ?_
  · rwa [uIcc_of_le hs] at ht
  · simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
      (fun t => ∫ z in cube t k, reduced z) s


theorem sineWindowCoefficient_succ {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    sineWindowCoefficient q (k+1) = ∫ t in Ioc (0:ℝ) q, palmWindowMoment 0 t k := by
  change (∫ x in cube q (k+1), sDet x) / _ = _
  rw [cube_integral_eq_card_mul_min 0, first_min_integral hq,
    intervalIntegral.integral_of_le hq, Nat.factorial_succ, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : ((k+1:ℕ):ℝ) ≠ 0), ← integral_div]
  simp only [palmWindowMoment, neg_zero, cube, reduced]

private theorem palmWindowMoment_mono (k : ℕ) : Monotone (fun t => palmWindowMoment 0 t k) := by
  have hc : Continuous (reduced (k := k)) := by
    unfold reduced
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))).sub
      ((Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))).mul
        (Real.continuous_sinc.comp (continuous_const.mul (continuous_apply j))))
  intro a b hab
  have hi : IntegrableOn (reduced (k := k)) (cube b k) := by
    refine (integrableOn_const (by simp [cube, Real.volume_pi_Ioc]) :
      IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) (cube b k)).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, reduced, abs_of_nonneg (reducedSineKernel_posSemidef z).det_nonneg]
    exact reducedSineKernel_det_le_one z
  simp only [palmWindowMoment, neg_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact setIntegral_mono_set hi (ae_of_all _ fun z => (reducedSineKernel_posSemidef z).det_nonneg)
    (ae_of_all _ fun _ h i hi => ⟨(h i hi).1,(h i hi).2.trans hab⟩)

theorem sine_occupation_integral {q : ℝ} (hq : 0 ≤ q) :
    1 - sineFredholmVoid q = ∫ t in Ioc (0:ℝ) q, palmTwoGapVoid 0 t := by
  let f (k : ℕ) (t : ℝ) := (-1:ℝ)^k * palmWindowMoment 0 t k
  have hi (k) : IntegrableOn (f k) (Ioc 0 q) :=
    (palmWindowMoment_mono k).intervalIntegrable.1.const_mul _
  have hs : Summable (sineWindowCoefficient q) := by
    apply (NormedSpace.expSeries_div_hasSum_exp q).summable.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (sineWindowCoefficient_bounds hq k).1]
    exact (sineWindowCoefficient_bounds hq k).2
  have hs' : Summable (fun k => ∫ t in Ioc 0 q, ‖f k t‖) := by
    apply ((summable_nat_add_iff 1).mpr hs).congr
    intro k
    rw [sineWindowCoefficient_succ hq]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (palmWindowMoment_bounds le_rfl ht.1.le k).1]
  have hm : Summable (fun k : ℕ => (-1 : ℝ)^k * sineWindowCoefficient q k) :=
    hs.norm.of_norm_bounded (fun k => by simp [norm_mul])
  unfold sineFredholmVoid palmTwoGapVoid
  rw [← integral_tsum_of_summable_integral_norm hi hs', hm.tsum_eq_zero_add,
    sineWindowCoefficient_zero, pow_zero, one_mul]
  have he : ∀ k : ℕ,
      (-1:ℝ)^(k+1) * sineWindowCoefficient q (k+1) =
        -(∫ t in Ioc (0:ℝ) q, f k t) := by
          intro k
          rw [sineWindowCoefficient_succ hq, pow_succ]
          simp only [f, integral_const_mul]
          ring
  simp_rw [he, tsum_neg]
  ring

theorem sine_occupation_eq_model {q : ℝ} (hq : 0 < q) :
    1 - sineFredholmVoid q = q - FixedRankContour.model 0 q := by
  rw [sine_occupation_integral hq.le, FixedRankContour.model_eq_coverage hq,
    palmCoverageLoss, mul_div_cancel₀ _ hq.ne', intervalIntegral.integral_of_le hq.le]
  have hi : IntegrableOn palmFirstGapCDF (Ioc 0 q) :=
    ((continuousOn_palmFirstGapCDF.mono
      (show Icc 0 q ⊆ Ici 0 from fun _ h => h.1)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 q) := integrableOn_const (by simp)
  have he : (fun t => palmTwoGapVoid 0 t) = (fun t => 1 - palmFirstGapCDF t) := by
    funext t; simp [palmFirstGapCDF]
  rw [he, integral_sub hc hi, setIntegral_const, smul_eq_mul, mul_one]
  simp [Measure.real, Real.volume_Ioc, hq.le]

end RiemannResearch.Analysis.PrimeCountingWindow
