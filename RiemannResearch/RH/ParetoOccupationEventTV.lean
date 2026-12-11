import RiemannResearch.RH.ParetoOccupationLocalGenerating
import Mathlib.Data.Fintype.Perm

/-!
# Total variation of the spatial occupation cutoffs

Source: PARETO_OCCUPATION_LAWS.md, Theorem 4 (statement and Boolean inversion).
The proof uses positivity of all factorial differences of 3^count + 2H.
This bounds the event error by half the difference of the actual PGFs at 3.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Probability.FiniteSelection RiemannResearch.Probability.DPP
open RiemannResearch.Probability.ConfigurationDifference
open ProbabilityTheory.ContinuousProjectionDPP

private def labels {n k : ℕ} (e : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.image e

private def labelsFiber {n k : ℕ} (s : Finset (Fin n)) :
    {e : Fin k ↪ Fin n // labels e = s} ≃ (Fin k ≃ ↥s) where
  toFun e := by
    let g : Fin k → s := fun i => ⟨e.val i, by
      exact (congrArg (fun t : Finset (Fin n) => e.val i ∈ t) e.property).mp
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
    refine Equiv.ofBijective g ⟨fun _ _ h => e.val.injective (congrArg Subtype.val h), ?_⟩
    intro j
    have hj : j.val ∈ labels e.val :=
      (congrArg (fun t : Finset (Fin n) => j.val ∈ t) e.property).mpr j.property
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, Subtype.ext he⟩
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    ext j
    simp only [labels, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, congrArg Subtype.val hi⟩⟩
  left_inv e := by ext i; rfl
  right_inv e := by ext i; rfl

private theorem labels_card {n k : ℕ} (e : Fin k ↪ Fin n) : (labels e).card = k := by
  rw [labels, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]

/-- Each subconfiguration occurs exactly once per ordering of its labels. -/
private theorem sum_ordered {n : ℕ} (w : Finset (Fin n) → ℝ) :
    (∑' k : ℕ, ∑ e : Fin k ↪ Fin n, ENNReal.ofReal (w (labels e) / k.factorial)) =
      ∑ s : Finset (Fin n), ENNReal.ofReal (w s) := by
  classical
  have hk (k : ℕ) : (∑ e : Fin k ↪ Fin n, ENNReal.ofReal (w (labels e) / k.factorial)) =
      ∑' s : Finset (Fin n), if s.card = k then ENNReal.ofReal (w s) else 0 := by
    rw [tsum_fintype, ← Fintype.sum_fiberwise (labels (k := k) (n := n))
      (fun e => ENNReal.ofReal (w (labels e) / k.factorial))]
    apply Finset.sum_congr rfl
    intro s _
    let T := {e : Fin k ↪ Fin n // labels e = s}
    by_cases hs : s.card = k
    · rw [if_pos hs]
      let e : Fin k ≃ ↥s := Fintype.equivOfCardEq (by simp [hs])
      have hc : Fintype.card T = k.factorial := by
        rw [Fintype.card_congr (labelsFiber (k := k) s)]
        simpa using Fintype.card_equiv e
      calc
        _ = ∑ _e : T, ENNReal.ofReal (w s / k.factorial) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [a.property]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have hn : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
          field_simp
    · rw [if_neg hs]
      exact Finset.sum_eq_zero fun e _ => (hs (e.property ▸ labels_card e.val)).elim
  simp_rw [hk]
  rw [ENNReal.tsum_comm]
  simp

private def subTest (H : Measure ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) :=
  H (∑ i ∈ s, Measure.dirac (x i))

private theorem difference_labels (H : Measure ℝ → ℝ) {n k : ℕ} (x : Fin n → ℝ)
    (e : Fin k ↪ Fin n) :
    difference (subTest H (takeLabels e x)) Finset.univ = difference (subTest H x) (labels e) := by
  unfold difference
  rw [labels, Finset.powerset_image, Finset.sum_image
    (Finset.image_injOn_powerset_of_injOn e.injective.injOn)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ e.injective,
    subTest, subTest, Finset.sum_image e.injective.injOn]
  rfl

private def tupleBoost (B : Set ℝ) (H : Measure ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ≥0∞ :=
  (Set.univ.pi (fun _ : Fin k => B)).indicator
    (fun y => ENNReal.ofReal (((2 : ℝ)^k + 2 * difference (subTest H y) Finset.univ) / k.factorial)) x

private theorem measurable_boost {B : Set ℝ} (hB : MeasurableSet B)
    {H : Measure ℝ → ℝ} (hH : Measurable H) (k : ℕ) : Measurable (tupleBoost B H k) := by
  apply Measurable.indicator _ (MeasurableSet.univ_pi fun _ => hB)
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.div_const
  apply Measurable.add measurable_const
  apply Measurable.const_mul
  unfold difference
  apply Finset.measurable_fun_sum
  intro t _
  exact measurable_const.mul (hH.comp (Finset.measurable_sum _ fun i _ =>
    Measure.measurable_dirac.comp (measurable_pi_apply i)))

private theorem boost_atoms {B : Set ℝ} (hB : MeasurableSet B) {H : Measure ℝ → ℝ}
    (h01 : ∀ c, H c ∈ Icc (0 : ℝ) 1) {n : ℕ} (x : Fin n → ℝ) :
    ENNReal.ofReal ((3 : ℝ)^count B (atoms x) + 2 * H ((atoms x).restrict B)) =
      ∑' k : ℕ, ∑ e : Fin k ↪ Fin n, tupleBoost B H k (takeLabels e x) := by
  classical
  let L := Finset.univ.filter (fun i => x i ∈ B)
  let a := fun s : Finset (Fin n) => (2 : ℝ)^s.card + 2 * difference (subTest H x) s
  have ha (s : Finset (Fin n)) : 0 ≤ a s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [a,difference,subTest]
      linarith [(h01 0).1]
    · have ht := (abs_le.mp (abs_difference_unit hs (subTest H x) (fun _ _ => h01 _))).1
      have hp : (2 : ℝ)^s.card = 2^(s.card-1)*2 := by
        rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
      unfold a
      linarith
  let w := fun s : Finset (Fin n) => if s ⊆ L then a s else 0
  have he (k : ℕ) (e : Fin k ↪ Fin n) :
      tupleBoost B H k (takeLabels e x) = ENNReal.ofReal (w (labels e) / k.factorial) := by
    have hm : takeLabels e x ∈ Set.univ.pi (fun _ : Fin k => B) ↔ labels e ⊆ L := by
      simp [Set.mem_pi, labels, L, Finset.subset_iff, takeLabels]
    simp only [tupleBoost, Set.indicator_apply, hm, w, a, labels_card, difference_labels]
    split <;> simp
  simp_rw [he]
  rw [sum_ordered]
  have hL : (atoms x).restrict B = ∑ i ∈ L, Measure.dirac (x i) := by
    ext A hA
    rw [Measure.restrict_apply hA, atoms, Measure.finsetSum_apply, Measure.finsetSum_apply,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hA.inter hB),
      Set.indicator_apply, hi]
  have hsum : (∑ s : Finset (Fin n), ENNReal.ofReal (w s)) =
      ENNReal.ofReal (∑ s ∈ L.powerset, a s) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => ha s)]
    have hp : L.powerset = Finset.univ.filter (fun s => s ⊆ L) := by ext s; simp
    rw [hp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ⊆ L <;> simp [w,hs]
  rw [hsum]
  have hpow : (∑ s ∈ L.powerset, (2 : ℝ)^s.card) = (3 : ℝ)^L.card := by
    have ht := Finset.prod_one_add (f := fun _ => (2 : ℝ)) L
    norm_num at ht
    exact ht.symm
  simp only [a,Finset.sum_add_distrib,← Finset.mul_sum,sum_difference,hpow,count_atoms hB,hL]
  rfl

private theorem measurable_clip {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun c : Measure ℝ => c.restrict B) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hB)

private theorem boost_integral (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) {H : Measure ℝ → ℝ}
    (hH : Measurable H) (h01 : ∀ c, H c ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    (∫⁻ c, ENNReal.ofReal ((3 : ℝ)^count B c + 2 * H (c.restrict B)) ∂truncation p hp N) =
      ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((cutoffTupleGram p N x).det.re) * tupleBoost B H k x
        ∂(Measure.pi fun _ : Fin k => frequencyMeasure) := by
  let m := (diagonalLaw p hp).map (prefixSelection N)
  let F := fun c : Measure ℝ => ENNReal.ofReal ((3 : ℝ)^count B c + 2 * H (c.restrict B))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((measurable_of_countable (fun n : ℕ => (3 : ℝ)^n)).comp (measurable_count hB)).add
      (measurable_const.mul (hH.comp (measurable_clip hB))))
  have hm (J : Finset ℕ) (k : ℕ) : Measurable (fun x : Fin J.card → ℝ =>
      ∑ e : Fin k ↪ Fin J.card, tupleBoost B H k (takeLabels e x)) :=
    Finset.measurable_fun_sum _ fun e _ => (measurable_boost hB hH k).comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply (e i))
  rw [truncation,mix_eq_sum,lintegral_sum_measure]
  calc
    _ = ∑' J : Finset ℕ, ∑' k : ℕ, m {J} *
        ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, tupleBoost B H k (takeLabels e x) ∂labelled J := by
      apply tsum_congr
      intro J
      rw [lintegral_smul_measure,component,lintegral_map hF measurable_atoms,
        ENNReal.tsum_mul_left, ← lintegral_tsum (fun k => (hm J k).aemeasurable)]
      exact congrArg (fun z => m {J} * z) (lintegral_congr (fun x => boost_atoms hB h01 x))
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro k
      exact truncation_factorial_tuple_integral p hp N k _ (measurable_boost hB hH k)

private theorem pgf_three_integrable (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    Integrable (fun c => (3 : ℂ)^count B c) (truncation p hp N) := by
  rw [truncation_eq_finite_schedule]
  exact pgf_integrable _ hB 3

/-- The factorial differences of the boosted event are nonnegative, hence its
expectation is increasing under cutoff extension. -/
theorem truncation_boost_mono (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) {H : Measure ℝ → ℝ}
    (hH : Measurable H) (h01 : ∀ c, H c ∈ Icc (0 : ℝ) 1) :
    Monotone (fun N => (∫ c, (3 : ℂ)^count B c ∂truncation p hp N).re +
      2 * ∫ c, H (c.restrict B) ∂truncation p hp N) := by
  let F := fun c : Measure ℝ => (3 : ℝ)^count B c + 2 * H (c.restrict B)
  have hpos (c : Measure ℝ) : 0 ≤ F c :=
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (h01 _).1)
  have hi (N : ℕ) : Integrable (fun c => (3 : ℝ)^count B c) (truncation p hp N) := by
    simpa only [norm_pow,Complex.norm_ofNat] using (pgf_three_integrable p hp hB N).norm
  have hj (N : ℕ) : Integrable (fun c : Measure ℝ => H (c.restrict B)) (truncation p hp N) := by
    apply (integrable_const (1 : ℝ)).mono' (hH.comp (measurable_clip hB)).aestronglyMeasurable
    filter_upwards [] with c
    change ‖H (c.restrict B)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (h01 _).1]
    exact (h01 _).2
  have hfi (N : ℕ) : Integrable F (truncation p hp N) := (hi N).add ((hj N).const_mul 2)
  have he (N : ℕ) : (∫ c, (3 : ℂ)^count B c ∂truncation p hp N).re +
      2 * (∫ c, H (c.restrict B) ∂truncation p hp N) =
      (∫⁻ c, ENNReal.ofReal (F c) ∂truncation p hp N).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi N) (ae_of_all _ hpos),
      ENNReal.toReal_ofReal (integral_nonneg hpos)]
    unfold F
    rw [integral_add (hi N) ((hj N).const_mul 2),integral_const_mul]
    have hc := integral_complex_ofReal (μ := truncation p hp N)
      (f := fun c => (3 : ℝ)^count B c)
    push_cast at hc
    rw [hc,Complex.ofReal_re]
  intro N M hNM
  simp only [he]
  apply ENNReal.toReal_mono
  · rw [← ofReal_integral_eq_lintegral_ofReal (hfi M) (ae_of_all _ hpos)]
    exact ENNReal.ofReal_ne_top
  · unfold F
    rw [boost_integral p hp hB hH h01 N,boost_integral p hp hB hH h01 M]
    exact ENNReal.tsum_le_tsum (fun k => lintegral_mono (fun x => mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (cutoffTupleGram_det_mono p x hNM)) bot_le))

/-- Uniform over every Borel observable in the unit interval of the complete
restricted configuration, including arbitrary configuration events. -/
theorem truncation_spatial_tv (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) {N M : ℕ} (hNM : N ≤ M)
    {H : Measure ℝ → ℝ} (hH : Measurable H) (h01 : ∀ c, H c ∈ Icc (0 : ℝ) 1) :
    |(∫ c, H (c.restrict B) ∂truncation p hp M) - (∫ c, H (c.restrict B) ∂truncation p hp N)| ≤
      Real.exp (2*∑ j ∈ Finset.range M, p j*localMellinModeMass B j) *
        ∑ j ∈ Finset.Ico N M, p j*localMellinModeMass B j := by
  have h := truncation_boost_mono p hp hB hH h01 hNM
  have h' := truncation_boost_mono p hp hB (measurable_const.sub hH : Measurable (fun c => 1-H c))
    (fun c => ⟨sub_nonneg.mpr (h01 c).2,sub_le_self _ (h01 c).1⟩) hNM
  have hc (n : ℕ) : (∫ c, 1-H (c.restrict B) ∂truncation p hp n) =
      1 - ∫ c, H (c.restrict B) ∂truncation p hp n := by
    have hi : Integrable (fun c : Measure ℝ => H (c.restrict B)) (truncation p hp n) := by
      apply (integrable_const (1 : ℝ)).mono' (hH.comp (measurable_clip hB)).aestronglyMeasurable
      filter_upwards [] with c
      change ‖H (c.restrict B)‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (h01 _).1]
      exact (h01 _).2
    rw [integral_sub (integrable_const _) hi]
    simp
  simp only [Pi.sub_apply,hc] at h'
  dsimp only at h
  have he : ‖(3 : ℂ)-1‖ ≤ 2 := by rw [show (3 : ℂ)-1=2 by norm_num, Complex.norm_two]
  have hpgf := (Complex.re_le_norm _).trans (truncation_pgf_mass_error p hp hB hNM he)
  rw [Complex.sub_re] at hpgf
  exact abs_le.mpr ⟨by linarith only [h,hpgf],by linarith only [h',hpgf]⟩

end RiemannResearch.RH.Pareto.OccupationLaw
