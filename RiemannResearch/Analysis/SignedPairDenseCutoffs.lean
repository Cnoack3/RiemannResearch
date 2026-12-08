import RiemannResearch.Analysis.SignedPairIntervalTests
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Recovering closed signed pair windows from dense cutoff heights

The finite list of occurrence labels is constant immediately to the right
of every cutoff. Scaling both interval endpoints by the ratio of the two
unfolding factors preserves the exact closed count, including endpoint
atoms. Continuity of the sine target in the radius then upgrades the signed
tests on dense cutoff heights to their full real-height formulation.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate

/-- The dyadic label set persists on some interval immediately above T,
including when T or 2*T is itself a zero ordinate. -/
theorem ranks_eq_on_right (T : ℝ) :
    ∃ v : ℝ, T < v ∧ ∀ U ∈ Ioo T v, ranks U = ranks T := by
  obtain ⟨s, hs, hlow⟩ := PrimeCountingWindow.exists_right_gap T
  obtain ⟨r, hr, hhigh⟩ := PrimeCountingWindow.exists_right_gap (2*T)
  refine ⟨min s (r/2), lt_min hs (by linarith), ?_⟩
  intro U hU
  have hlo := (hlow U ⟨hU.1, hU.2.trans_le (min_le_left _ _)⟩).1
  have hu := hU.2.trans_le (min_le_right _ _)
  have hhi := (hhigh (2*U) ⟨by linarith [hU.1], by linarith⟩).1
  have hcount {a b : ℝ} (he : cutoff a = cutoff b) : Ncount 0 a = Ncount 0 b := by
    rw [ActualZeroOrdinate.count_eq_sum, ActualZeroOrdinate.count_eq_sum, he]
  simp only [ranks, hcount hlo, hcount hhi]

/-- Exact simultaneous transport of both closed endpoints. -/
theorem actualIntervalMean_rescale_of_ranks_eq {T U : ℝ} (ht : 2*Real.pi < T)
    (hu : 2*Real.pi < U) (h : ranks U = ranks T) (l r : ℝ) :
    actualIntervalMean U ((scale U / scale T)*l) ((scale U / scale T)*r) =
      actualIntervalMean T l r := by
  have hk : 0 < scale U / scale T := div_pos (scale_pos hu) (scale_pos ht)
  have hscale : scale U = (scale U / scale T)*scale T :=
    (div_mul_cancel₀ _ (scale_pos ht).ne').symm
  have he {n : ℕ} (hn : n ∈ ranks T) : cutoffOrdinate (2*U) n = cutoffOrdinate (2*T) n := by
    have hn' : n ∈ ranks U := h.symm ▸ hn
    exact (ThreePrimeFirstGap.ordinate_eq_cutoff (Finset.mem_Ico.mp hn').2).symm.trans
      (ThreePrimeFirstGap.ordinate_eq_cutoff (Finset.mem_Ico.mp hn).2)
  unfold actualIntervalMean
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [weight, weight, he hi, he (Finset.mem_of_mem_erase hj)]
  have hd : scale U * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) =
      (scale U / scale T) * (scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i)) := by
    nth_rw 1 [hscale]
    ring
  rw [hd]
  simp only [mul_le_mul_iff_of_pos_left hk]

/-- The two fixed radii bracket the exact transported radius at an available
cutoff arbitrarily close on the right. -/
theorem exists_sampled_count_bracket {S : Set ℝ}
    (hS : ∀ a b : ℝ, a < b → ∃ u ∈ S, a < u ∧ u < b)
    {T a q b : ℝ} (ht : 2*Real.pi < T) (ha : a < q) (hb : q < b) :
    ∃ U ∈ S, T < U ∧ actualIntervalMean U (-a) a ≤ actualIntervalMean T (-q) q ∧
      actualIntervalMean T (-q) q ≤ actualIntervalMean U (-b) b := by
  obtain ⟨v, hv, hrank⟩ := ranks_eq_on_right T
  let f (U : ℝ) := (scale U / scale T)*q
  have hf : ContinuousAt f T := by
    have hpos : 0 < T := (by positivity : 0 < 2*Real.pi).trans ht
    have hn : T/(2*Real.pi) ≠ 0 := (div_pos hpos (by positivity)).ne'
    dsimp only [f, scale]
    fun_prop (disch := assumption)
  have hfT : f T = q := by simp [f, (scale_pos ht).ne']
  have hnb : ∀ᶠ U : ℝ in 𝓝 T, f U ∈ Ioo a b :=
    hf.tendsto.eventually (Ioo_mem_nhds (by simpa only [hfT] using ha)
      (by simpa only [hfT] using hb))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨U, hUS, hTU, hU⟩ := hS T (min v (T+δ)) (lt_min hv (by linarith))
  have hnear : U ∈ Metric.ball T δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hTU)]
    linarith only [hU.trans_le (min_le_right _ _)]
  obtain ⟨hlo, hhi⟩ := hball hnear
  have he := actualIntervalMean_rescale_of_ranks_eq ht (ht.trans hTU)
    (hrank U ⟨hTU, hU.trans_le (min_le_left _ _)⟩) (-q) q
  rw [mul_neg] at he
  change actualIntervalMean U (-(f U)) (f U) = actualIntervalMean T (-q) q at he
  refine ⟨U, hUS, hTU, ?_, ?_⟩
  · rw [← he]
    exact SignedPairEndpoints.actual_nested U (neg_le_neg hlo.le) hlo.le
  · rw [← he]
    exact SignedPairEndpoints.actual_nested U (neg_le_neg hhi.le) hhi.le

private def centeredTarget (q : ℝ) : ℝ := 2*q - ∫ u in (-q)..q, Real.sinc (Real.pi*u)^2

private theorem centeredTarget_continuous : Continuous centeredTarget := by
  let f := fun u : ℝ => Real.sinc (Real.pi*u)^2
  let G := fun x : ℝ => ∫ u in (0:ℝ)..x, f u
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hG : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have he (q : ℝ) : (∫ u in (-q)..q, f u) = G q - G (-q) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (-q)) (hf.intervalIntegrable (-q) q)
    change G (-q) + _ = G q at h
    linarith
  have hfun : centeredTarget = fun q => 2*q - (G q - G (-q)) := by
    funext q
    exact congrArg (fun x => 2*q-x) (he q)
  rw [hfun]
  exact (continuous_const.mul continuous_id).sub (hG.sub (hG.comp continuous_neg))

private theorem centeredCount_iff_signed_on {F : Filter ℝ} (hF : F ≤ atTop) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => actualIntervalMean T (-q) q) F (𝓝 (centeredTarget q)) ↔
      Tendsto (fun T => horizontalMean T (-q) q) F
        (𝓝 (selfWeight (-q) q - ∫ u in (-q)..q, Real.sinc (Real.pi*u)^2)) := by
  have he := (actual_sub_horizontal_tendsto (l := -q) (r := q) (by linarith)).mono_left hF
  have hself : selfWeight (-q) q = 1 := by simp [selfWeight, hq, neg_nonpos.mpr hq]
  rw [hself, sub_neg_eq_add, ← two_mul] at he
  rw [hself]
  constructor
  · intro h
    have hd := h.sub he
    have hv : centeredTarget q - (2*q-1) = 1 - ∫ u in (-q)..q, Real.sinc (Real.pi*u)^2 := by
      unfold centeredTarget
      ring
    simpa only [sub_sub_cancel, hv] using hd
  · intro h
    have hd := he.add h
    have hv : (2*q-1) + (1 - ∫ u in (-q)..q, Real.sinc (Real.pi*u)^2) = centeredTarget q := by
      unfold centeredTarget
      ring
    simpa only [sub_add_cancel, hv] using hd

private theorem centeredCount_of_dense_cutoffs {S : Set ℝ}
    (hS : ∀ a b : ℝ, a < b → ∃ u ∈ S, a < u ∧ u < b)
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => actualIntervalMean T (-(q:ℝ)) q)
      (atTop ⊓ 𝓟 S) (𝓝 (centeredTarget q))) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => actualIntervalMean T (-q) q) atTop (𝓝 (centeredTarget q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    (centeredTarget_continuous.continuousAt (x := q)) (ε/2) (half_pos hε)
  obtain ⟨a, ha, haq⟩ := exists_rat_btwn
    (show max 0 (q-δ) < q from max_lt_iff.mpr ⟨hq, by linarith⟩)
  obtain ⟨b, hqb, hb⟩ := exists_rat_btwn (show q < q+δ by linarith)
  have ha0 : 0 < (a:ℝ) := (le_max_left _ _).trans_lt ha
  have hnearA := hnear (show dist (a:ℝ) q < δ by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr haq)]
    linarith only [ha, le_max_right 0 (q-δ)])
  have hnearB := hnear (show dist (b:ℝ) q < δ by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqb)]
    linarith only [hb])
  rw [Real.dist_eq] at hnearA hnearB
  have hlow := (h a (by exact_mod_cast ha0)).eventually_const_lt
    (show centeredTarget q - ε < centeredTarget a by linarith only [(abs_lt.mp hnearA).1, hε])
  have hhigh := (h b (by exact_mod_cast (hq.trans hqb))).eventually_lt_const
    (show centeredTarget b < centeredTarget q + ε by linarith only [(abs_lt.mp hnearB).2, hε])
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_inf_principal.mp (hlow.and hhigh))
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (2*Real.pi)] with T hT ht
  obtain ⟨U, hUS, hTU, hl, hu⟩ := exists_sampled_count_bracket hS ht haq hqb
  obtain ⟨h1,h2⟩ := hB U (hT.trans hTU.le) hUS
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h1,h2,hl,hu]

/-- Dense cutoff heights and positive rational radii suffice for every closed
interval at every real cutoff in the limiting law. -/
theorem signed_all_iff_dense_centered_rational {S : Set ℝ}
    (hS : ∀ a b : ℝ, a < b → ∃ u ∈ S, a < u ∧ u < b) :
    (∀ l r : ℝ, l ≤ r → Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2))) ↔
    (∀ q : ℚ, 0 < q → Tendsto (fun T => horizontalMean T (-(q:ℝ)) q)
      (atTop ⊓ 𝓟 S) (𝓝 (selfWeight (-(q:ℝ)) q -
        ∫ u in (-(q:ℝ))..(q:ℝ), Real.sinc (Real.pi*u)^2))) := by
  rw [signed_all_iff_centered_rational]
  constructor
  · intro h q hq
    exact (h q hq).mono_left inf_le_left
  · intro h q hq
    have hp : 0 < (q:ℝ) := by exact_mod_cast hq
    apply (centeredCount_iff_signed_on le_rfl hp.le).mp
    apply centeredCount_of_dense_cutoffs hS _ hp
    intro a ha
    have he : 0 ≤ (a:ℝ) := by exact_mod_cast ha.le
    exact (centeredCount_iff_signed_on inf_le_left he).mpr (h a ha)

/-- In particular the signed arithmetic estimate needs only rational cutoff
heights and positive rational radii, with the tail bound uniform in height
after fixing the radius. -/
theorem signed_all_iff_rational_cutoffs_and_radii :
    (∀ l r : ℝ, l ≤ r → Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2))) ↔
    (∀ q : ℚ, 0 < q → Tendsto (fun T => horizontalMean T (-(q:ℝ)) q)
      (atTop ⊓ 𝓟 (range ((↑) : ℚ → ℝ))) (𝓝 (selfWeight (-(q:ℝ)) q -
        ∫ u in (-(q:ℝ))..(q:ℝ), Real.sinc (Real.pi*u)^2))) := by
  apply signed_all_iff_dense_centered_rational
  intro a b hab
  obtain ⟨r, ha, hb⟩ := exists_rat_btwn hab
  exact ⟨r, ⟨r, rfl⟩, ha, hb⟩

/-- Uniform tail estimates away from a specified countable exceptional set
of heights imply the closed-interval limits at all real cutoffs. -/
theorem signed_all_iff_off_countable_cutoffs {E : Set ℝ} (hE : E.Countable) :
    (∀ l r : ℝ, l ≤ r → Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2))) ↔
    (∀ q : ℚ, 0 < q → Tendsto (fun T => horizontalMean T (-(q:ℝ)) q)
      (atTop ⊓ 𝓟 Eᶜ) (𝓝 (selfWeight (-(q:ℝ)) q -
        ∫ u in (-(q:ℝ))..(q:ℝ), Real.sinc (Real.pi*u)^2))) :=
  signed_all_iff_dense_centered_rational fun _ _ hab => (hE.dense_compl ℝ).exists_between hab

#print axioms actualIntervalMean_rescale_of_ranks_eq
#print axioms signed_all_iff_dense_centered_rational
#print axioms signed_all_iff_rational_cutoffs_and_radii
end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
