/- Ford–Zaharescu, arXiv:math/0405459, Theorems 4 and 7. -/
import RiemannResearch.Analysis.FordZaharescuVariation
import RiemannResearch.Analysis.FZAbsoluteContinuity

/-! Ford–Zaharescu, Theorem 7 direction. Continuous tests only.
Moving targets may approach the logarithmic norm scale arbitrarily slowly.
The accuracy can shrink independently and arbitrarily fast. -/
noncomputable section
open Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.FordZaharescuVariation

private theorem hit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) (b δ : ℝ) (hd : 0 < δ)
    (h : |b - L x| < δ * ‖L‖) :
    ∃ y, dist y x < δ ∧ L y = b := by
  obtain ⟨v, hv⟩ : ∃ v : E, (|b - L x| / δ) * ‖v‖ < ‖L v‖ := by
    by_contra! hn
    have he := L.opNorm_le_bound (div_nonneg (abs_nonneg _) hd.le) hn
    exact (not_le_of_gt h) (by rw [mul_comm]; exact (le_div_iff₀ hd).mp he)
  rw [Real.norm_eq_abs] at hv
  have hp := (mul_nonneg (div_nonneg (abs_nonneg (b - L x)) hd.le)
    (norm_nonneg v)).trans_lt hv
  refine ⟨x + ((b - L x) / L v) • v, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      div_mul_eq_mul_div, div_lt_iff₀ hp]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hv
    exact hv.trans_eq (mul_comm _ _)
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (abs_pos.mp hp)]
    ring

/-- Every tail hits every prescribed open tube, for a residual set of tests.
The same test works for all countably many rows. Heights need not be monotone. -/
theorem moving_targets {I : Type*} [Countable I] (α : I → ℝ)
    (T b ε : I → ℕ → ℝ) (ha : ∀ i, α i ≠ 0)
    (ht : ∀ i, Tendsto (T i) atTop atTop)
    (hb : ∀ i, Tendsto (fun n => b i n / Real.log (T i n)) atTop (𝓝 0))
    (he : ∀ i n, 0 < ε i n) :
    let S := {f : C(UnitAddCircle, ℝ) | ∀ i, ∀ k : ℕ, ∃ n ≥ k,
      |pairing (α i) (T i n) f - b i n| < ε i n}
    Dense S ∧ IsGδ S := by
  let U (i : I) (k : ℕ) := ⋃ n ≥ k, {f : C(UnitAddCircle, ℝ) |
    |pairing (α i) (T i n) f - b i n| < ε i n}
  have ho (i : I) (k : ℕ) : IsOpen (U i k) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ =>
      isOpen_lt (((pairing (α i) (T i n)).continuous.sub continuous_const).abs)
        continuous_const
  have hd (i : I) (k : ℕ) : Dense (U i k) := by
    intro f
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hl := ((hb i).sub ((pairing_div_log_tendsto_zero (ha i) f).comp (ht i))).abs
    have hr := ((pairing_norm_div_log_tendsto (α i)).comp (ht i)).const_mul δ
    have hp : |(0 : ℝ) - 0| < δ * (1 / Real.pi) := by
      rw [sub_zero, abs_zero]
      positivity
    obtain ⟨c,hc,hc'⟩ := exists_between hp
    have hlt := (hl.eventually (gt_mem_nhds hc)).and (hr.eventually (lt_mem_nhds hc'))
    obtain ⟨n, hn, hnT, hn'⟩ := ((eventually_ge_atTop k).and
      (((ht i).eventually (eventually_gt_atTop (1 : ℝ))).and
        (hlt.mono fun _ h => lt_trans h.1 h.2))).exists
    have hlog := Real.log_pos hnT
    change |b i n / Real.log (T i n) - pairing (α i) (T i n) f / Real.log (T i n)| <
      δ * (‖pairing (α i) (T i n)‖ / Real.log (T i n)) at hn'
    rw [← sub_div, abs_div, abs_of_pos hlog, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hlog] at hn'
    obtain ⟨y, hy, hy'⟩ := hit _ _ _ _ hδ hn'
    refine ⟨y, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, ?_⟩⟩, (dist_comm _ _).trans_lt hy⟩
    simp only [mem_ofPred_eq, hy', sub_self, abs_zero, he i n]
  dsimp only
  have eq : {f : C(UnitAddCircle, ℝ) | ∀ i, ∀ k : ℕ, ∃ n ≥ k,
      |pairing (α i) (T i n) f - b i n| < ε i n} = ⋂ i, ⋂ k, U i k := by
    ext f
    simp [U]
  rw [eq]
  have hg (i : I) := IsGδ.iInter fun k => (ho i k).isGδ
  exact ⟨dense_iInter_of_Gδ hg (fun i => dense_iInter_of_isOpen (ho i) (hd i)),
    IsGδ.iInter hg⟩

#print axioms moving_targets
end RiemannResearch.Analysis.FordZaharescuVariation

open MeasureTheory
namespace RiemannResearch.Analysis.FZInterval

private theorem exact_error {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    ∀ T, reading α T (fun x => (f x : ℂ)) -
      (∫ x, (↑(deriv G x * f x : ℝ) : ℂ) ∂unitMeasure) =
        -pair (centered α G T) (fun x => ((deriv f x : ℝ) : ℂ)) := by
  intro T
  have hi : Integrable (fun x => (↑(deriv f x : ℝ) : ℂ)) unitMeasure :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hf.intervalIntegrable_deriv).ofReal
  have hz : (∫ x, (↑(deriv f x : ℝ) : ℂ) ∂unitMeasure) = 0 := by
    rw [integral_complex_ofReal]
    unfold unitMeasure
    rw [← intervalIntegral.integral_of_le zero_le_one,hf.integral_deriv_eq_sub,he]
    simp
  have hx := hG.integral_mul_deriv_eq_deriv_mul hf
  simp only [intervalIntegral.integral_of_le zero_le_one,h0,h1,zero_mul,sub_zero,zero_sub] at hx
  have hy : pair G (fun x => (↑(deriv f x : ℝ) : ℂ)) =
      -(∫ x, (↑(deriv G x * f x : ℝ) : ℂ) ∂unitMeasure) := by
    unfold pair unitMeasure
    simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hx,Complex.ofReal_neg]
  rw [field_pair h.cont hi hz, reading_ac α T hf, hy]
  ring

/-- Uniform Ford–Zaharescu Theorem 4 on families with totally bounded
derivatives in L¹. No upper bound on the additive constants is needed. -/
theorem uniform_ac {α C : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hc : ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T)
    {I : Type*} (f : I → ℝ → ℝ)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) 0 1)
    (he : ∀ i, f i 1 = f i 0)
    (net : ∀ δ : ℝ, 0 < δ → ∃ s : Finset I, ∀ i, ∃ j ∈ s,
      (∫ x, ‖((deriv (f i) x : ℝ) : ℂ) - ((deriv (f j) x : ℝ) : ℂ)‖ ∂unitMeasure) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ i, ‖reading α T (fun x => (f i x : ℂ)) -
      (∫ x, (↑(deriv G x * f i x : ℝ) : ℂ) ∂unitMeasure)‖ < ε := by
  let d (i : I) := fun x => ((deriv (f i) x : ℝ) : ℂ)
  have hi (i : I) : Integrable (d i) unitMeasure :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hf i).intervalIntegrable_deriv).ofReal
  have hs := bounded_of_log hc
  obtain ⟨K,hK,hk⟩ := centered_uniform hs h.cont
  obtain ⟨s,hn⟩ := net _ (div_pos (half_pos hε) hK)
  have hall : ∀ᶠ T : ℝ in atTop, ∀ j ∈ s, ‖pair (centered α G T) (d j)‖ < ε/2 := by
    apply (eventually_all_finset s).mpr
    intro j _
    simpa only [dist_zero_right] using
      Metric.tendsto_nhds.mp (integrable_test ha h hs (hi j)) _ (half_pos hε)
  filter_upwards [hk,hall] with T hT hsmall
  intro i
  obtain ⟨j,hj,hij⟩ := hn i
  rw [exact_error ha h hG h0 h1 (hf i) (he i) T, norm_neg]
  have hm : Measurable (centered α G T) :=
    ((meas_M α T).sub h.cont.measurable).sub measurable_const
  have hdiff : ‖pair (centered α G T) (d i) - pair (centered α G T) (d j)‖ ≤ ε/2 := by
    have hi₁ := int_pair hm hT (hi i)
    have hi₂ := int_pair hm hT (hi j)
    unfold pair
    rw [← integral_sub hi₁ hi₂]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hi₁.sub' hi₂).norm
      (((hi i).sub' (hi j)).norm.const_mul K) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
        with x hx
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hT x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hij hK.le).trans_eq (by field_simp)
  change ‖pair (centered α G T) (d i)‖ < ε
  linarith [norm_sub_norm_le (pair (centered α G T) (d i)) (pair (centered α G T) (d j)),
    hsmall j hj]

#print axioms uniform_ac
end RiemannResearch.Analysis.FZInterval
