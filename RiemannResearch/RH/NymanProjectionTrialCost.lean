import RiemannResearch.RH.BurnolNymanHardyRange
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coefficient costs above the optimal continuous Nyman residual

Burnol's projection formula supplies a nonzero boundary value for the target
at each critical-line zero. Finite trials have a zeta factor, uniformly in
their parameters when their coefficient mass is bounded. A bounded interior
evaluation separates these trials from the projection.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman
universe u

private abbrev trialProjection : Hilbert := closedSpace.starProjection unitVector

theorem evaluationKernel_energy {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖evaluationKernel s hs‖ ^ 2 = 1 / (2*s.re-1) := by
  let k := evaluationKernel s hs
  have hk : ⇑k =ᵐ[intervalMeasure] fun t : ℝ => conj ((t : ℂ)^(s-1)) := by
    unfold k evaluationKernel
    exact MemLp.coeFn_toLp _
  have he : ‖k‖^2 = ∫ t, ‖k t‖^2 ∂intervalMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hp : 0 < 2*s.re-1 := by linarith
  rw [he]
  calc
    _ = ∫ t in Ioc (0 : ℝ) 1, t^(2*s.re-2) := by
      apply integral_congr_ae
      filter_upwards [hk, ae_restrict_mem measurableSet_Ioc] with t ht hcell
      rw [ht, Complex.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hcell.1,
        sq, ← Real.rpow_add hcell.1]
      congr 1
      simp
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by linarith))]
      rw [show 2*s.re-2+1 = 2*s.re-1 by ring, Real.one_rpow, Real.zero_rpow hp.ne', sub_zero]

/-- Cauchy--Schwarz with the exact norm of the evaluation functional. -/
theorem interior_error_lower (x : Hilbert) {s : ℂ} (hs : 1 / 2 < s.re) :
    (2*s.re-1) * ‖intervalMellin trialProjection s - intervalMellin x s‖^2 ≤ ‖trialProjection-x‖^2 := by
  rw [intervalMellin_eq_inner _ hs, intervalMellin_eq_inner _ hs, ← inner_sub_right]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm
    (𝕜 := ℂ) (evaluationKernel s hs) (trialProjection-x)) 2
  rw [mul_pow, evaluationKernel_energy hs] at hh
  have hp : 0 < 2*s.re-1 := by linarith
  field_simp at hh
  linarith

theorem trial_transform_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    ‖s * intervalMellin (∑ i ∈ S, c i • generator (a i)) s‖ ≤
      2 * (∑ i ∈ S, ‖c i‖) * ‖riemannZeta s‖ := by
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have he : s * intervalMellin (∑ i ∈ S, c i • generator (a i)) s =
      ∑ i ∈ S, c i * nymanNumerator (a i) s * riemannZeta s := by
    rw [intervalMellin_eq_inner _ hs, inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, inner_evaluationKernel_generator (ha i hi) hs hs1, nymanMellinSymbol]
    field_simp
  rw [he]
  calc
    _ ≤ ∑ i ∈ S, ‖c i * nymanNumerator (a i) s * riemannZeta s‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ‖c i‖ * 2 * ‖riemannZeta s‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := Real.rpow_le_one (ha i hi).1.le (ha i hi).2.le (by linarith : 0 ≤ s.re)
      have hb := norm_sub_le ((a i : ℝ) : ℂ) ((a i : ℂ)^s)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha i hi).1, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ha i hi).1] at hb
      simp only [norm_mul]
      gcongr
      exact hb.trans (by linarith [(ha i hi).2])
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

theorem trial_excess_identity {x : Hilbert} (hx : x ∈ closedSpace) :
    ‖unitVector - x‖^2 = (1-productSq) + ‖trialProjection - x‖^2 := by
  have hp := closedSpace.starProjection_apply_mem unitVector
  have h := closedSpace.starProjection_inner_eq_zero unitVector (trialProjection-x)
    (closedSpace.sub_mem hp hx)
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection unitVector closedSpace
  rw [Submodule.starProjection_orthogonal_val, unitVector_norm, nyman_projection_energy] at he
  rw [sub_add_sub_cancel] at hn
  linarith

/-- An interior sample gives an explicit lower bound for the excess at every finite trial. -/
theorem trial_sample_excess {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1)
    {d : ℝ} (hd : 0 ≤ d)
    (hgap : ‖s‖ * d ≤ product * ‖blaschke s‖ - 2 * (∑ i ∈ S, ‖c i‖) * ‖riemannZeta s‖) :
    1 - productSq + (2 * s.re - 1) * d ^ 2 ≤
      ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2 := by
  let x : Hilbert := ∑ i ∈ S, c i • generator (a i)
  have hx : x ∈ closedSpace := closedSpace.sum_mem fun i hi =>
    closedSpace.smul_mem _ (generator_mem_closedSpace (ha i hi))
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 := trial_transform_bound S c a ha hs hs1
  change ‖s * intervalMellin x s‖ ≤ _ at h1
  have h2 : s * intervalMellin trialProjection s = blaschke 1 * blaschke s := by
    rw [burnol_projection_mellin hs]
    field_simp
  have hh := norm_sub_norm_le (s * intervalMellin trialProjection s) (s * intervalMellin x s)
  rw [← mul_sub, norm_mul s (intervalMellin trialProjection s - intervalMellin x s), h2,
    norm_mul, blaschke_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos product_pos] at hh
  have hb : d ≤ ‖intervalMellin trialProjection s - intervalMellin x s‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn : 0 < ‖s‖)
    linarith
  rw [trial_excess_identity hx]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hb 2)
    (by linarith : 0 ≤ 2 * s.re - 1)).trans (interior_error_lower x hs)) _

/-- A fixed coefficient budget incurs a positive excess above the optimal
residual. The margin and evaluation point are uniform over all finite
dictionaries, including free numerators at distinct primes. -/
theorem bounded_mass_excess (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type u} (S : Finset ι) (c : ι → ℂ) (a : ι → ℝ),
      (∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) → (∑ i ∈ S, ‖c i‖) ≤ M →
      1-productSq+δ ≤ ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 := by
  obtain ⟨ρ, _, _, _, hr, hm⟩ :=
    RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate
  have hz : riemannZeta ρ = 0 := by
    by_contra hn
    rw [Zeta23.zeroMult, analyticOrderAt_eq_zero.mpr (.inr hn)] at hm
    simp at hm
  obtain ⟨H, hH, hnorm, hagree⟩ := blaschke_boundary_continuation ρ hr
  let σ := fun u : ℝ => ρ + (u : ℂ)
  have hσ : Tendsto σ (𝓝[>] 0) (𝓝 ρ) := by
    have hc : Continuous σ := continuous_const.add Complex.continuous_ofReal
    simpa [σ] using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hnear : ∀ᶠ u in 𝓝[>] (0:ℝ), 1 / 2 < (σ u).re ∧ (σ u).re < 1 := by
    have hi : Iio (1 / 2 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hi] with u hu hu'
    simp only [σ, Complex.add_re, Complex.ofReal_re, hr]
    constructor <;> linarith [show 0 < u from hu, show u < 1 / 2 from hu']
  have hc : ContinuousAt riemannZeta ρ :=
    (differentiableAt_riemannZeta (by rintro rfl; norm_num at hr)).continuousAt
  have hlim : Tendsto (fun u => product * ‖H (σ u)‖ - 2*M*‖riemannZeta (σ u)‖)
      (𝓝[>] 0) (𝓝 product) := by
    simpa [hnorm, hz] using ((hH.continuousAt.tendsto.comp hσ).norm.const_mul product).sub
      ((hc.tendsto.comp hσ).norm.const_mul (2*M))
  obtain ⟨u, hu, hag, hpos⟩ := (hnear.and ((hσ.eventually hagree).and
    (hlim.eventually_const_lt (show product/2 < product by linarith [product_pos])))).exists
  let s := σ u
  have hs : 1 / 2 < s.re := hu.1
  have hn : s ≠ 0 := by intro h; norm_num [h] at hs
  have hg : product/2 < product*‖blaschke s‖ - 2*M*‖riemannZeta s‖ := by
    rwa [hag hs]
  let d := product / (2*‖s‖)
  have hd : 0 < d := div_pos product_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hn))
  refine ⟨(2*s.re-1)*d^2, mul_pos (by linarith) (sq_pos_of_pos hd), ?_⟩
  intro ι S c a ha hmass
  apply trial_sample_excess S c a ha hs hu.2 hd.le
  have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg (riemannZeta s))
  have hcancel : ‖s‖ * d = product / 2 := by
    dsimp [d]
    field_simp
  linarith

/-- Every sequence attaining the optimal squared residual has divergent coefficient mass. -/
theorem coefficient_mass_tendsto_atTop {ι : ℕ → Type u}
    (S : (n : ℕ) → Finset (ι n)) (c : (n : ℕ) → ι n → ℂ) (a : (n : ℕ) → ι n → ℝ)
    (ha : ∀ n i, i ∈ S n → a n i ∈ Ioo (0 : ℝ) 1)
    (he : Tendsto (fun n => ‖unitVector - ∑ i ∈ S n, c n i • generator (a n i)‖ ^ 2)
      atTop (𝓝 (1 - productSq))) :
    Tendsto (fun n => ∑ i ∈ S n, ‖c n i‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨δ, hδ, hbound⟩ := bounded_mass_excess.{u} M
  filter_upwards [he.eventually_lt_const (show 1 - productSq < 1 - productSq + δ by linarith)] with n hn
  by_contra! h
  exact (not_lt_of_ge (hbound (S n) (c n) (a n) (ha n) h.le)) hn

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.evaluationKernel_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evaluationKernel_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.interior_error_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_error_lower

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.trial_transform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trial_transform_bound

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.trial_excess_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trial_excess_identity

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.trial_sample_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trial_sample_excess

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.bounded_mass_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bounded_mass_excess

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.coefficient_mass_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_mass_tendsto_atTop

end RiemannResearch.RH.Burnol.Volterra.NymanRange
