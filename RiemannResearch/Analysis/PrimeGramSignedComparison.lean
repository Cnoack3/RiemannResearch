import RiemannResearch.Analysis.PrimeGramMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moving positive gaps and the signed dyadic residual
The model yields explicit integrated curvature. Its comparison at actual
occurrence anchors keeps both the finite prime mass and the clipped endpoint.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace MontgomeryPositiveGap DyadicAnchoredSinePairs

theorem integrated_curvature {T A B q : ℝ} (hq : 0 ≤ q)
    (h : ∀ u, |rawDet T u - Real.pi^2/3*u^2| ≤ A*u^2 + B*u^4) :
    |rawIntegral T q - Real.pi^2/9*q^3| ≤ A*q^3/3 + B*q^5/5 := by
  have hc : Continuous (rawDet T) := by
    unfold rawDet primeOnlyKernel centeredLogPhase
    fun_prop
  have hd : Continuous (fun u : ℝ ↦ rawDet T u - Real.pi^2/3*u^2) := hc.sub (by fun_prop)
  have he : rawIntegral T q - Real.pi^2/9*q^3 =
      ∫ u in (0:ℝ)..q, rawDet T u - Real.pi^2/3*u^2 := by
    unfold rawIntegral
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ ↦ Real.pi^2/3*u^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num <;> ring
  rw [he]
  calc
    _ ≤ ∫ u in (0:ℝ)..q, |rawDet T u - Real.pi^2/3*u^2| :=
      intervalIntegral.abs_integral_le_integral_abs hq
    _ ≤ ∫ u in (0:ℝ)..q, A*u^2 + B*u^4 := by
      apply intervalIntegral.integral_mono_on hq (hd.abs.intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ ↦ A*u^2+B*u^4) by fun_prop).intervalIntegrable _ _)
      exact fun u _ ↦ h u
    _ = _ := by
      rw [intervalIntegral.integral_add
        ((show Continuous (fun u : ℝ ↦ A*u^2) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ ↦ B*u^4) by fun_prop).intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const_mul, integral_pow]
      norm_num <;> ring

theorem shrinking_integral_curvature {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ rawIntegral T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) := by
  obtain ⟨B,_,h⟩ := eventual_pair_bound
  have hlim : Tendsto (fun T : ℝ ↦ ((40*Real.pi^2)/3)*(B/Real.log T) +
      ((4/3:ℝ)*Real.pi^4/5)*(q T)^2) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_log_atTop.const_div_atTop B).const_mul _).add
      ((hq.pow 2).const_mul ((4/3:ℝ)*Real.pi^4/5))
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ hlim
  filter_upwards [h,hp] with T hb hq₀
  have hh := integrated_curvature hq₀.le (hb : ∀ u, _)
  have hpos := pow_pos hq₀ 3
  rw [Real.norm_eq_abs, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = |rawIntegral T (q T) - Real.pi^2/9*(q T)^3| := by congr 1 <;> ring
    _ ≤ _ := hh.trans_eq (by ring)

theorem sharp_pair_law_iff_signed_surplus {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) ↔
    Tendsto (fun T ↦ (forwardMean T (q T)-rawIntegral T (q T))/(q T)^3) atTop (𝓝 0) := by
  have h := shrinking_integral_curvature hq hp
  constructor
  · intro hc
    simpa only [sub_div, sub_self] using hc.sub h
  · intro hs
    have he (T : ℝ) :
        (forwardMean T (q T)-rawIntegral T (q T))/(q T)^3 + rawIntegral T (q T)/(q T)^3 =
          forwardMean T (q T)/(q T)^3 := by rw [sub_div, sub_add_cancel]
    simpa only [Pi.add_apply, he, zero_add] using hs.add h

theorem exists_empty_positive_width (T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ, q ≤ r → forwardMean T q = 0 := by
  classical
  let d := fun z : ℂ × ℂ ↦ unfoldingScale T * (z.2.im-z.1.im)
  let gaps := (((block T).product (block T)).image d).filter (0 < ·)
  let s := insert 1 gaps
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let r := s.min' hs
  have hr : 0 < r := by
    rcases Finset.mem_insert.mp (Finset.min'_mem s hs) with e | e
    · change 0 < s.min' hs; rw [e]; norm_num
    · exact (Finset.mem_filter.mp e).2
  refine ⟨r/2, by positivity, ?_⟩
  intro q hq
  have hz (a : ℂ) (ha : a ∈ block T) (b : ℂ) (hb : b ∈ block T) :
      ¬(0 < d (a,b) ∧ d (a,b) ≤ q) := by
    intro h
    have hmem : d (a,b) ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,h.1⟩
    have hmin : r ≤ d (a,b) := Finset.min'_le _ _ (Finset.mem_insert_of_mem hmem)
    linarith [h.2]
  unfold forwardMean anchoredTest pairSum
  have hn : (∑ a ∈ block T, ∑ b ∈ block T, (Zeta23.zeroMult a:ℝ)*Zeta23.zeroMult b*
      (if 0 < d (a,b) ∧ d (a,b) ≤ q then (1:ℝ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp [hz a ha b hb]
  dsimp only [d] at hn
  rw [hn]
  simp

/-- Every finite dyadic sample admits a positive shrinking schedule that sees no
strict pairs. Thus a sharp two-sided cubic law cannot hold on all schedules. -/
theorem exists_shrinking_empty_schedule :
    ∃ q : ℝ → ℝ, Tendsto q atTop (𝓝 0) ∧ (∀ T, 0 < q T) ∧
      (∀ T, forwardMean T (q T) = 0) := by
  classical
  choose r hr he using exists_empty_positive_width
  let q := fun T : ℝ ↦ min (r T) (1 / max 1 T)
  have hp (T : ℝ) : 0 < q T := lt_min (hr T) (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  refine ⟨q, ?_, hp, fun T ↦ he T _ (min_le_left _ _)⟩
  apply squeeze_zero' (Filter.Eventually.of_forall (fun T ↦ (hp T).le)) _ ((tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop).const_div_atTop 1)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  simpa [q,max_eq_right hT] using (min_le_right (r T) (1 / max 1 T))

end RiemannResearch.Analysis.PrimeGramCurvature
