import RiemannResearch.Analysis.FourPrimeWeakAiry
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Constructing a compact last-passage law from finite ranks

A common realization of the normalized finite fields is compared only with
other finite ranks. A uniform stretched-exponential bound tending to one makes
the fields Cauchy in the expected compact supremum norm. Completeness constructs
the limiting random continuous field. Fatou's lemma transfers the same exponent
and exponential rate to its coupling with the finite fields.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open PassageCouplingMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Only pairs of finite ranks occur in this estimate. The distance is the
supremum distance when the random variables are compact continuous fields. -/
def FiniteRankMoment (F : ℕ → Lp E 1 μ) (rate : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    Integrable (fun ω => weight rate (dist (F n ω) (F m ω))) μ ∧
    (∫ ω, weight rate (dist (F n ω) (F m ω)) ∂μ) ≤ 1 + ε

private theorem dist_le_weight_excess {rate δ : ℝ} (hr : 0 < rate) (hδ : 0 < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    t ≤ δ + (rate * δ^(1/2:ℝ))⁻¹ * (weight rate t - 1) := by
  have hk : 0 < rate * δ^(1/2:ℝ) := mul_pos hr (Real.rpow_pos_of_pos hδ _)
  have hw : 0 ≤ weight rate t - 1 := sub_nonneg.mpr (weight_ge_one hr.le ht)
  by_cases h : t ≤ δ
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hk).le hw))
  have ht' : 0 < t := hδ.trans (lt_of_not_ge h)
  have hid : t^(3/2:ℝ) = t * t^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num, Real.rpow_add ht', Real.rpow_one]
  have he : (rate * δ^(1/2:ℝ)) * t ≤ weight rate t - 1 := by
    have hpow := Real.rpow_le_rpow hδ.le (le_of_not_ge h) (by norm_num : 0 ≤ (1/2:ℝ))
    have hex := Real.add_one_le_exp (rate * t^(3/2:ℝ))
    rw [hid] at hex
    unfold weight
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hr.le ht)]
  have hinv := mul_le_mul_of_nonneg_left he (inv_pos.mpr hk).le
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at hinv
  linarith

theorem FiniteRankMoment.cauchySeq {F : ℕ → Lp E 1 μ} {rate : ℝ}
    (h : FiniteRankMoment F rate) (hr : 0 < rate) : CauchySeq F := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b := (rate * δ^(1/2:ℝ))⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos hr (Real.rpow_pos_of_pos hδ _))
  obtain ⟨N, hN⟩ := h (δ/b) (div_pos hδ hb)
  refine ⟨N, fun n hn m hm => ?_⟩
  obtain ⟨hi, hmean⟩ := hN n hn m hm
  let w := fun ω => weight rate (dist (F n ω) (F m ω))
  change Integrable w μ at hi
  have hdiff : Integrable (fun ω => w ω - 1) μ := hi.sub (integrable_const _)
  have hd : Integrable (fun ω => dist (F n ω) (F m ω)) μ := by
    simpa only [dist_eq_norm, Pi.sub_apply] using ((L1.integrable_coeFn (F n)).sub (L1.integrable_coeFn (F m))).norm
  have hnorm := L1.dist_eq_integral_dist (F n) (F m)
  have hup : (∫ ω, dist (F n ω) (F m ω) ∂μ) ≤ δ + b * ((∫ ω, w ω ∂μ) - 1) := by
    calc
      _ ≤ ∫ ω, δ + b * (w ω - 1) ∂μ :=
        integral_mono hd ((integrable_const _).add (hdiff.const_mul b))
          (fun ω => dist_le_weight_excess hr hδ dist_nonneg)
      _ = _ := by
        rw [integral_add (f := fun _ : Ω => δ) (g := fun ω => b * (w ω - 1))
          (integrable_const _) (hdiff.const_mul b), integral_const_mul,
          integral_sub (f := w) (g := fun _ : Ω => (1 : ℝ)) hi (integrable_const _)]
        simp
  have hsmall : b * ((∫ ω, w ω ∂μ)-1) ≤ δ := by
    calc
      _ ≤ b * (δ/b) := mul_le_mul_of_nonneg_left (by linarith only [hmean]) hb.le
      _ = _ := by field_simp
  rw [hnorm]
  dsimp only [δ] at hup hsmall
  linarith

private theorem continuous_weight_dist (rate : ℝ) :
    Continuous (fun p : E × E => weight rate (dist p.1 p.2)) := by
  unfold weight
  fun_prop (disch := norm_num)

private theorem weight_triangle (rate : ℝ) (hr : 0 ≤ rate) (x y z : E) :
    weight (rate / (2:ℝ)^(3/2:ℝ)) (dist x y) ≤
      weight rate (dist x z) + weight rate (dist y z) - 1 := by
  let D := max (dist x z) (dist y z)
  have hD : 0 ≤ D := dist_nonneg.trans (le_max_left _ _)
  have hd : dist x y ≤ 2 * D := by
    have ht := dist_triangle x z y
    rw [dist_comm z y] at ht
    linarith only [ht, show dist x z ≤ D from le_max_left _ _, show dist y z ≤ D from le_max_right _ _]
  have hp : 0 < (2:ℝ)^(3/2:ℝ) := by positivity
  have he : weight (rate / (2:ℝ)^(3/2:ℝ)) (2*D) = weight rate D := by
    unfold weight
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hD]
    congr 1
    field_simp
  calc
    _ ≤ weight (rate / (2:ℝ)^(3/2:ℝ)) (2*D) :=
      weight_mono (div_nonneg hr hp.le) dist_nonneg hd
    _ = weight rate D := he
    _ ≤ _ := by
      rcases le_total (dist x z) (dist y z) with h | h
      · rw [show D = dist y z from max_eq_right h]
        linarith only [weight_ge_one hr (dist_nonneg (x:=x) (y:=z))]
      · rw [show D = dist x z from max_eq_left h]
        linarith only [weight_ge_one hr (dist_nonneg (x:=y) (y:=z))]

/-- The published common coupling with a reference field yields the two-rank
estimate after the explicit rate change `r ↦ r / 2^(3/2)`. The construction of
the limit below only uses the resulting two-rank estimate. -/
theorem finiteRankMoment_of_reference {F : ℕ → Lp E 1 μ} (Y : Ω → E) {rate : ℝ}
    (hr : 0 < rate)
    (hint : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => weight rate (dist (F n ω) (Y ω))) μ)
    (hlim : Tendsto (fun n => ∫ ω, weight rate (dist (F n ω) (Y ω)) ∂μ) atTop (𝓝 1)) :
    FiniteRankMoment F (rate / (2:ℝ)^(3/2:ℝ)) := by
  let r := rate / (2:ℝ)^(3/2:ℝ)
  have hr' : 0 ≤ r := by dsimp [r]; positivity
  let V n ω := weight rate (dist (F n ω) (Y ω))
  intro ε hε
  have ht := (tendsto_order.1 hlim).2 (1+ε/2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hint.and ht)
  refine ⟨N, ?_⟩
  intro n hn m hm
  have hnI : Integrable (V n) μ := (hN n hn).1
  have hmI : Integrable (V m) μ := (hN m hm).1
  let Z ω := weight r (dist (F n ω) (F m ω))
  have hz (ω : Ω) : Z ω ≤ V n ω + V m ω - 1 := weight_triangle rate hr.le _ _ _
  have hZ : Integrable Z μ := by
    apply (hnI.add hmI).mono'
    · exact ((continuous_weight_dist r).measurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable (F n)).aemeasurable.prodMk
          (Lp.aestronglyMeasurable (F m)).aemeasurable)).aestronglyMeasurable
    · apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Z ω from zero_le_one.trans (weight_ge_one hr' dist_nonneg))]
      exact (hz ω).trans (sub_le_self _ zero_le_one)
  refine ⟨hZ, ?_⟩
  have hb := integral_mono hZ ((hnI.add hmI).sub (integrable_const (1:ℝ))) hz
  change (∫ ω, Z ω ∂μ) ≤ (∫ ω, V n ω + V m ω - 1 ∂μ) at hb
  rw [integral_sub (f := fun ω => V n ω + V m ω) (g := fun _ => (1 : ℝ))
    (hnI.add hmI) (integrable_const _), integral_add hnI hmI] at hb
  rw [show (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 by simp] at hb
  change (∫ ω, Z ω ∂μ) ≤ 1 + ε
  have h1 : (∫ ω, V n ω ∂μ) < 1+ε/2 := (hN n hn).2
  have h2 : (∫ ω, V m ω ∂μ) < 1+ε/2 := (hN m hm).2
  linarith

private theorem tendsto_weighted_distance {ι : Type*} {L : Filter ι} (rate : ℝ) (x : E)
    {z : ι → E} {y : E} (hz : Tendsto z L (𝓝 y)) :
    Tendsto (fun k => ENNReal.ofReal (weight rate (dist x (z k)))) L
      (𝓝 (ENNReal.ofReal (weight rate (dist x y)))) := by
  have hw : Continuous (fun u : E => weight rate (dist x u)) := by
    unfold weight
    fun_prop (disch := norm_num)
  have hc : Continuous (fun u : E => ENNReal.ofReal (weight rate (dist x u))) :=
    ENNReal.continuous_ofReal.comp hw
  exact (hc.tendsto y).comp hz

/-- A subsequential almost-sure limit inherits the uniform two-rank
stretched-exponential estimate with its original rate. -/
private theorem finiteRankMoment_limit_bound {F : ℕ → Lp E 1 μ} {G : Lp E 1 μ}
    {rate ε : ℝ} {N : ℕ} (hr : 0 < rate) (hε : 0 < ε)
    (hn : ∀ n ≥ N, ∀ m ≥ N, Integrable (fun ω => weight rate (dist (F n ω) (F m ω))) μ ∧
      (∫ ω, weight rate (dist (F n ω) (F m ω)) ∂μ) ≤ 1 + ε)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hG : ∀ᵐ ω ∂μ, Tendsto (fun k => F (φ k) ω) atTop (𝓝 (G ω))) (n : ℕ) (hn' : N ≤ n) :
    Integrable (fun ω => weight rate (dist (F n ω) (G ω))) μ ∧
      (∫ ω, weight rate (dist (F n ω) (G ω)) ∂μ) ≤ 1 + ε := by
  let V (X : Lp E 1 μ) (ω : Ω) := weight rate (dist (F n ω) (X ω))
  have hV (X : Lp E 1 μ) : AEStronglyMeasurable (V X) μ :=
    ((continuous_weight_dist rate).measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable (F n)).aemeasurable.prodMk
        (Lp.aestronglyMeasurable X).aemeasurable)).aestronglyMeasurable
  have hnon (X : Lp E 1 μ) : 0 ≤ᵐ[μ] V X :=
    ae_of_all _ fun _ => zero_le_one.trans (weight_ge_one hr.le dist_nonneg)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => ENNReal.ofReal (V (F (φ k)) ω))
      atTop (𝓝 (ENNReal.ofReal (V G ω))) := by
    filter_upwards [hG] with ω hω
    change Tendsto (fun k => ENNReal.ofReal (weight rate (dist (F n ω) (F (φ k) ω))))
      atTop (𝓝 (ENNReal.ofReal (weight rate (dist (F n ω) (G ω)))))
    exact tendsto_weighted_distance rate (F n ω) hω
  have hfat : (∫⁻ ω, ENNReal.ofReal (V G ω) ∂μ) ≤ ENNReal.ofReal (1 + ε) := by
    calc
      _ = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (V (F (φ k)) ω)) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (V (F (φ k)) ω) ∂μ) atTop :=
        lintegral_liminf_le' fun k => (hV _).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        apply Filter.liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
        obtain ⟨hi, hbound⟩ := hn n hn' (φ k) hk
        rw [← ofReal_integral_eq_lintegral_ofReal hi (hnon _)]
        exact ENNReal.ofReal_le_ofReal hbound
  have hi : Integrable (V G) μ := ⟨hV G, (hasFiniteIntegral_iff_ofReal (hnon G)).2
    (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hnon G)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ 1+ε)).mp hfat

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Existence and uniqueness of the compact law from finite-rank comparisons.
The statement does not take a proposed limiting measure or a Brownian weak
limit. The conclusion includes the DOV exponential moment coupling itself. -/
theorem existsUnique_compactDOVMoment_of_finiteRanks
    (brownian : ℕ → ProbabilityMeasure C(K, ℝ)) (F : ℕ → Lp C(K, ℝ) 1 μ)
    (hF : ∀ n, (brownian n : Measure C(K, ℝ)) = μ.map (F n))
    {rate : ℝ} (hr : 0 < rate) (h : FiniteRankMoment F rate) :
    ∃! sheet : ProbabilityMeasure C(K, ℝ), CompactDOVMoment K brownian sheet := by
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq hr)
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hg := (Lp.aestronglyMeasurable G).aemeasurable
  let sheet : ProbabilityMeasure C(K, ℝ) := ⟨μ.map G, Measure.isProbabilityMeasure_map hg⟩
  let pair (n : ℕ) (ω : Ω) := (F n ω, G ω)
  have hp (n : ℕ) : AEMeasurable (pair n) μ := (Lp.aestronglyMeasurable (F n)).aemeasurable.prodMk hg
  let q (n : ℕ) : ProbabilityMeasure (C(K,ℝ) × C(K,ℝ)) :=
    ⟨μ.map (pair n), Measure.isProbabilityMeasure_map (hp n)⟩
  have ha : 1 < Real.exp rate := Real.one_lt_exp_iff.mpr hr
  have formula (z : C(K,ℝ) × C(K,ℝ)) :
      Real.exp rate ^ (dist z.1 z.2 ^ (3/2:ℝ)) = weight rate (dist z.1 z.2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rfl
  have hd : CompactDOVMoment K brownian sheet := by
    refine ⟨Real.exp rate, ha, q, .of_forall fun n => ⟨?_, ?_⟩, ?_⟩
    · exact (hF n).trans (measurable_fst.aemeasurable.map_map_of_aemeasurable (hp n)).symm
    · exact (measurable_snd.aemeasurable.map_map_of_aemeasurable (hp n)).symm
    · simp_rw [formula]
      have eval (n : ℕ) : (∫ z, weight rate (dist z.1 z.2) ∂(q n : Measure (C(K,ℝ) × C(K,ℝ)))) =
          ∫ ω, weight rate (dist (F n ω) (G ω)) ∂μ :=
        integral_map (hp n) (continuous_weight_dist rate).aestronglyMeasurable
      simp_rw [eval]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := h (ε/2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hi, hb⟩ := finiteRankMoment_limit_bound hr (half_pos hε) hN φ hφ hlim n hn
      have hlow : 1 ≤ ∫ ω, weight rate (dist (F n ω) (G ω)) ∂μ := by
        calc
          1 = ∫ _ : Ω, (1:ℝ) ∂μ := by simp
          _ ≤ _ := integral_mono (integrable_const _) hi fun _ => weight_ge_one hr.le dist_nonneg
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
  exact ⟨sheet, hd, fun other hother => hother.unique K hd⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.existsUnique_compactDOVMoment_of_finiteRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_compactDOVMoment_of_finiteRanks

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
