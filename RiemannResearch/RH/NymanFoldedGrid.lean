import RiemannResearch.RH.LegalTailNymanProjection
import RiemannResearch.RH.NymanRationalPeriod
import RiemannResearch.RH.NymanPeriodCertificates
import RiemannResearch.RH.NymanGeneratorModulus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import RiemannResearch.RH.NymanPeriodReflection
import RiemannResearch.RH.NymanPrimeTrialApproximation
import RiemannResearch.RH.NymanFiniteTrialResidual
import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FinCases
/-! # The head of the full rational Nyman grid

Source: folded Nyman loss argument, sections 2, 3 and 6. Work in the
original unit interval. The rescaled reciprocal window is (2/Q,1].
Only the existing one-period estimate is needed for bounded lifts.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

private def cutRaw (Q : ℕ) (x : Hilbert) : Hilbert :=
  ((Lp.memLp x).indicator (show MeasurableSet (Ioc (2 / (Q:ℝ)) 1) from measurableSet_Ioc)).toLp _

private theorem cutRaw_ae (Q : ℕ) (x : Hilbert) :
    ⇑(cutRaw Q x) =ᵐ[intervalMeasure] (Ioc (2 / (Q:ℝ)) 1).indicator (⇑x) :=
  MemLp.coeFn_toLp _

def clip (Q : ℕ) : Hilbert →ₗ[ℂ] Hilbert where
  toFun := cutRaw Q
  map_add' x y := by
    apply Lp.ext
    filter_upwards [cutRaw_ae Q (x+y), cutRaw_ae Q x, cutRaw_ae Q y, Lp.coeFn_add x y,
      Lp.coeFn_add (cutRaw Q x) (cutRaw Q y)] with t h hx hy he hf
    rw [hf, Pi.add_apply, h, hx, hy]
    by_cases ht : t ∈ Ioc (2 / (Q:ℝ)) 1
    · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, he, Pi.add_apply]
    · simp [ht]
  map_smul' c x := by
    change cutRaw Q (c • x) = c • cutRaw Q x
    apply Lp.ext
    filter_upwards [cutRaw_ae Q (c • x), cutRaw_ae Q x, Lp.coeFn_smul c x,
      Lp.coeFn_smul c (cutRaw Q x)] with t h hx he hf
    rw [hf, Pi.smul_apply, h, hx]
    by_cases ht : t ∈ Ioc (2 / (Q:ℝ)) 1 <;> simp [ht, he]

theorem clip_ae (Q : ℕ) (x : Hilbert) :
    ⇑(clip Q x) =ᵐ[intervalMeasure] (Ioc (2/(Q:ℝ)) 1).indicator (⇑x) :=
  cutRaw_ae Q x

theorem clip_contract (Q : ℕ) (x : Hilbert) : ‖clip Q x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [clip_ae Q x] with t ht
  rw [ht]
  by_cases hm : t ∈ Ioc (2/(Q:ℝ)) 1 <;> simp [hm]

theorem clip_symm (Q : ℕ) (x y : Hilbert) :
    ⟪clip Q x,y⟫_ℂ = ⟪x,clip Q y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [clip_ae Q x, clip_ae Q y] with t hx hy
  rw [hx, hy]
  by_cases ht : t ∈ Ioc (2 / (Q:ℝ)) 1 <;> simp [ht]

theorem halfLoss_eq_clip {ι : Type} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    {Q : ℕ} (hQ : 3 ≤ Q) :
    halfLoss S a c Q = ‖clip Q (unitVector - ∑ i ∈ S, c i • generator (a i))‖^2 := by
  let e := fun t => ‖trialResidualFunction S c a t‖ ^ 2
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : (0:ℝ) < Q := by linarith
  have hi : (0:ℝ) < 2/Q := by positivity
  have hsub : Ioc (2 / (Q:ℝ)) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left hi.le
  have hx : ‖clip Q (unitVector - ∑ i ∈ S, c i • generator (a i))‖^2 =
      ∫ t in Ioc (2 / (Q:ℝ)) 1, e t := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator (μ := intervalMeasure)
        (f := e) (show MeasurableSet (Ioc (2 / (Q:ℝ)) 1) from measurableSet_Ioc)]
    apply integral_congr_ae
    filter_upwards [clip_ae Q (unitVector - ∑ i ∈ S, c i • generator (a i)),
      finiteTrialResidual_ae S c a] with t h ht
    rw [real_inner_self_eq_norm_sq, h]
    by_cases hm : t ∈ Ioc (2 / (Q:ℝ)) 1
    · rw [indicator_of_mem hm, indicator_of_mem hm, ht]
    · simp [hm]
  have im : (fun u : ℝ => u⁻¹) '' Icc 1 ((Q:ℝ)/2) = Icc (2 / (Q:ℝ)) 1 := by
    have hv : ((Q:ℝ)/2)⁻¹ = 2/(Q:ℝ) := by rw [inv_div]
    rw [← hv]
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(inv_anti₀ (zero_lt_one.trans_le hu.1) hu.2), inv_le_one_of_one_le₀ hu.1⟩
    · intro ht
      have htp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      refine ⟨t⁻¹, ⟨(one_le_inv₀ htp).mpr ht.2, ?_⟩, inv_inv _⟩
      exact (inv_le_comm₀ htp (by positivity)).mpr ht.1
  have der (u : ℝ) (hu : u ∈ Icc 1 ((Q:ℝ)/2)) :
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(u ^ 2)⁻¹) (Icc 1 ((Q:ℝ)/2)) u :=
    (hasDerivAt_inv (zero_lt_one.trans_le hu.1).ne').hasDerivWithinAt
  rw [hx, ← integral_Icc_eq_integral_Ioc, ← im,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der inv_injective.injOn,
    halfLoss, intervalIntegral.integral_of_le (by linarith : (1:ℝ) ≤ Q/2),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  have hg (i : ι) : generatorFunction (a i) u⁻¹ = ((a i*⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ) := by
    simp [generatorFunction, realGenerator_eq_floor_difference, div_inv_eq_mul]
  simp [e, trialResidualFunction, reciprocalTrialLoss, hg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)), div_eq_mul_inv, mul_comm]


private theorem integral_norm_sq (f : Hilbert) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂intervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private theorem tendsto_of_ae_bound (u : ℕ → Hilbert) (f : Hilbert)
    (b : ℝ → ℝ) (hb : Integrable b intervalMeasure)
    (hbound : ∀ n, ∀ᵐ t ∂intervalMeasure, ‖(u n) t - f t‖ ^ 2 ≤ b t)
    (hlim : ∀ᵐ t ∂intervalMeasure, Tendsto (fun n => (u n) t) atTop (𝓝 (f t))) :
    Tendsto u atTop (𝓝 f) := by
  have h : Tendsto (fun n => ‖u n - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [integral_norm_sq]
    rw [← show (∫ _ : ℝ, (0:ℝ) ∂intervalMeasure) = 0 by simp]
    apply tendsto_integral_of_dominated_convergence b
    · exact fun n => ((Lp.stronglyMeasurable (u n - f)).norm.pow 2).aestronglyMeasurable
    · exact hb
    · intro n
      filter_upwards [Lp.coeFn_sub (u n) f, hbound n] with t ht ht'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ht, Pi.sub_apply]
      exact ht'
    · filter_upwards [ae_all_iff.mpr (fun n => Lp.coeFn_sub (u n) f), hlim] with t he ht
      simpa only [he, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        using (ht.sub_const (f t)).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

theorem tendsto_clip (x : Hilbert) : Tendsto (fun Q : ℕ => clip Q x) atTop (𝓝 x) := by
  refine tendsto_of_ae_bound _ _ (fun t => ‖x t‖^2)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)) ?_ ?_
  · intro Q
    filter_upwards [clip_ae Q x] with t ht
    by_cases hm : t ∈ Ioc (2/(Q:ℝ)) 1 <;> simp [ht, hm]
  · filter_upwards [(ae_restrict_mem (μ := volume)
      (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)),
      ae_all_iff.mpr (fun Q => clip_ae Q x)] with t ht he
    have hz : Tendsto (fun Q : ℕ => 2/(Q:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (tendsto_const_nhds (x := x t)).congr' ?_
    filter_upwards [hz.eventually (gt_mem_nhds ht.1)] with Q hQ
    rw [he Q, indicator_of_mem (show t ∈ Ioc (2/(Q:ℝ)) 1 from ⟨hQ, ht.2⟩)]



/-- Homogeneous moment constraints. Their two repair columns vanish in
floor coordinates on the clipped interval. -/
def grid (Q : ℕ) : Submodule ℂ Hilbert where
  carrier := {x | ∃ (ι : Type) (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ),
    (∀ i ∈ S, a i ∈ Ioo (0:ℝ) 1) ∧ (∀ i ∈ S, ∃ z : ℤ, a i * Q = z) ∧
    (∑ i ∈ S, c i) = 0 ∧ (∑ i ∈ S, c i * (a i : ℂ)) = 0 ∧
    (∑ i ∈ S, c i • generator (a i)) = x}
  zero_mem' := by
    exact ⟨Unit, ∅, fun _ => 0, fun _ => 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ι,S,a,c,ha,hp,hs,ht,rfl⟩ ⟨κ,T,b,d,hb,hq,hu,hv,rfl⟩
    refine ⟨ι ⊕ κ, S.disjSum T, Sum.elim a b, Sum.elim c d, ?_, ?_, ?_⟩
    · rintro (i | i) hi
      · exact ha i (by simpa using hi)
      · exact hb i (by simpa using hi)
    · rintro (i | i) hi
      · exact hp i (by simpa using hi)
      · exact hq i (by simpa using hi)
    · simp [Finset.sum_disjSum, hs, ht, hu, hv]
  smul_mem' := by
    rintro r _ ⟨ι,S,a,c,ha,hp,hs,ht,rfl⟩
    refine ⟨ι,S,a,fun i => r * c i,ha,hp,?_⟩
    simp only [mul_assoc, ← Finset.mul_sum, hs, ht, mul_zero, mul_smul, Finset.smul_sum,
      and_self]

def headSpace (Q : ℕ) : Submodule ℂ Hilbert := ((grid Q).map (clip Q)).topologicalClosure

instance (Q : ℕ) : CompleteSpace (headSpace Q) :=
  (Submodule.isClosed_topologicalClosure ((grid Q).map (clip Q))).completeSpace_coe


private theorem left_endpoint :
    Tendsto (fun Q : ℕ => generator (1 / (Q:ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_ae_bound _ _ (fun _ => 2^2) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [generator_ae (1/(n:ℝ)), Lp.coeFn_zero ℂ 2 intervalMeasure]
        with t ht hz
    rw [ht, hz, Pi.zero_apply, sub_zero]
    have he : 1/(n:ℝ) ≤ 1 := by
      rcases n.eq_zero_or_pos with h | h
      · simp [h]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by exact_mod_cast h : (1:ℝ) ≤ n) |>.trans (by norm_num)
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (generatorFunction_norm_le _ _).trans
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(n:ℝ))]
    linarith
  · filter_upwards [(ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioc (0 : ℝ) 1) from measurableSet_Ioc)),
        ae_all_iff.mpr (fun Q : ℕ => generator_ae (1 / (Q:ℝ))),
        Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht he hz
    rw [hz, Pi.zero_apply]
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (⌊1/t⌋ : ℝ)
    rw [zero_mul] at h
    have hc := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at hc
    refine hc.congr' ?_
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds ht.1)] with n hn
    have hf : ⌊(1/(n:ℝ))/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (by positivity) ht.1.le, (div_lt_one ht.1).mpr hn⟩
    simp only [he, generatorFunction, realGenerator_eq_floor_difference,
      hf, Int.cast_zero, sub_zero, Function.comp_apply]

private theorem right_endpoint :
    Tendsto (fun Q : ℕ => generator (1 - 1 / (Q:ℝ))) atTop (𝓝 0) := by
  have he : generator 1 = 0 := by
    apply Lp.ext
    filter_upwards [generator_ae 1, Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht hz
    rw [hz]
    simpa [generatorFunction, realGenerator] using ht
  have h := tendsto_generator (α := 1) one_ne_zero
    (a := fun Q : ℕ => 1 - 1 / (Q:ℝ))
    (by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rwa [he] at h

/-- A three-column interpolation with no divisions by the separation. -/
private theorem repair_mem {Q : ℕ} (hQ : 3 ≤ Q) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hp : ∃ z : ℤ, a * Q = z) :
    let l := 1 / (Q:ℝ)
    let r := 1 - l
    ((r - l : ℝ):ℂ) • generator a + ((a - r : ℝ):ℂ) • generator l +
      ((l - a : ℝ):ℂ) • generator r ∈ grid Q := by
  intro l r
  have hq : (3:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Q := by linarith
  have hl : l ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hq0, (div_lt_one hq0).mpr (by linarith)⟩
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hl.2, sub_lt_self _ hl.1⟩
  refine ⟨Fin 3, Finset.univ, ![a,l,r],
    ![((r - l:ℝ):ℂ), ((a - r:ℝ):ℂ), ((l - a:ℝ):ℂ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i
    · exact ha
    · exact hl
    · exact hr
  · intro i _
    fin_cases i
    · exact hp
    · exact ⟨1, by change 1 / (Q:ℝ)*Q = (↑(1:ℤ):ℝ); simp [hq0.ne']⟩
    · refine ⟨(Q:ℤ) - 1, ?_⟩
      change (1-1 / (Q:ℝ))*Q = _
      push_cast
      field_simp
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    ring
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]

private theorem approx_generator {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℕ → Hilbert, (∀ᶠ Q in atTop, u Q ∈ grid Q) ∧
      Tendsto u atTop (𝓝 (generator a)) := by
  let l : ℕ → ℝ := fun Q => 1 / (Q:ℝ)
  let r : ℕ → ℝ := fun Q => 1 - l Q
  let b := primeRoundedParameter a
  have hl : Tendsto l atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 1) := by simpa [r] using (tendsto_const_nhds (x := (1:ℝ))).sub hl
  have hb : Tendsto b atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.1.le).comp tendsto_natCast_atTop_atTop
  refine ⟨fun Q => ((r Q - l Q : ℝ):ℂ) • generator (b Q) +
    ((b Q-r Q : ℝ):ℂ) • generator (l Q) + ((l Q-b Q : ℝ):ℂ) • generator (r Q), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 3, hb.eventually (isOpen_Ioo.mem_nhds ha)] with Q hQ h
    apply repair_mem hQ h
    refine ⟨(⌊a * Q⌋₊ : ℤ), ?_⟩
    have hn : (Q:ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    simp [b, primeRoundedParameter, hn]
  · have h := (((Complex.continuous_ofReal.tendsto _).comp (hr.sub hl)).smul
      (tendsto_generator ha.1.ne' hb)).add
      (((Complex.continuous_ofReal.tendsto _).comp (hb.sub hr)).smul left_endpoint)
    simpa [Function.comp_def, l, r] using
      h.add (((Complex.continuous_ofReal.tendsto _).comp (hl.sub hb)).smul right_endpoint)


/-- Coercivity on the true homogeneous grid. A coarse absolute constant
suffices here. The two prescribed moments keep the reflection charge bounded. -/
theorem lift_bound {Q : ℕ} (hQ : 3 ≤ Q) {x : Hilbert} (hx : x ∈ grid Q) :
    ‖x‖ ≤ 10 * (1 + ‖clip Q x‖) := by
  obtain ⟨ι,S,a,c,ha,hp,hs,ht,rfl⟩ := hx
  let y := ∑ i ∈ S, c i • generator (a i)
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr : reflectionSum S a c = 2 := by
    simp [reflectionSum, mul_sub, Finset.sum_sub_distrib, hs, ht]
  have hn : ‖reflectionSum S a c‖ ^ 2 = 4 := by
    rw [hr, Complex.sq_norm]
    norm_num
  have hb : boundaryLoss S a c Q ≤ 1 := by
    have h : ‖reflectionSum S a c - 1‖ ^ 2 = 1 := by
      rw [hr, show (2:ℂ) - 1 = 1 by norm_num, norm_one, one_pow]
    rw [boundaryLoss, h, one_mul, sub_add_sub_cancel]
    exact (sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ (by linarith))
  have hch : ((Q:ℝ) / 2 - 1) * (‖reflectionSum S a c‖ ^ 2 / (Q:ℝ)^2) ≤ 2 := by
    rw [hn, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Q:ℝ)^2)).mpr
    nlinarith
  have hw : ‖unitVector - y‖ ^ 2 ≤ 2 * periodLoss S a c Q := by
    unfold y
    rw [finiteTrialResidual_norm_sq_eq_integral]
    exact rationalTrial_one_period_upper_two S a c Q hQ hp
  have hc := (periodLoss_half_bounds S a c Q hQ ha hp).2
  rw [halfLoss_eq_clip S a c hQ, map_sub] at hc
  have hcut : ‖clip Q unitVector - clip Q y‖ ≤ 1 + ‖clip Q y‖ := by
    apply (norm_sub_le _ _).trans
    exact add_le_add ((clip_contract Q unitVector).trans_eq unitVector_norm) le_rfl
  have hfull : ‖unitVector - y‖ ≤ 9 * (1 + ‖clip Q y‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcut 2
    change periodLoss S a c Q ≤ 3 * ‖clip Q unitVector - clip Q y‖ ^ 2 +
      8 * (((Q:ℝ) / 2 - 1) * (‖reflectionSum S a c‖ ^ 2 / (Q:ℝ)^2)) +
      boundaryLoss S a c Q at hc
    nlinarith only [hw, hc, hch, hb, hsq, norm_nonneg (clip Q y), sq_nonneg ‖clip Q y‖]
  have hy := norm_sub_le unitVector (unitVector - y)
  rw [sub_sub_cancel, unitVector_norm] at hy
  change ‖y‖ ≤ 10 * (1 + ‖clip Q y‖)
  linarith [norm_nonneg (clip Q y)]

theorem grid_le (Q : ℕ) : grid Q ≤ closedSpace := by
  rintro _ ⟨ι,S,a,c,ha,_,_,_,rfl⟩
  exact closedSpace.sum_mem fun i hi => closedSpace.smul_mem _ (generator_mem_closedSpace (ha i hi))

private theorem pair_bound {Q : ℕ} (hQ : 3 ≤ Q) {x : Hilbert} (hx : x ∈ closedSpaceᗮ)
    {v : Hilbert} (hv : v ∈ headSpace Q) :
    ‖⟪v,x⟫_ℂ‖ ≤ 10 * (1 + ‖v‖) * ‖clip Q x - x‖ := by
  let s := {y : Hilbert | ‖⟪y,x⟫_ℂ‖ ≤ 10 * (1 + ‖y‖) * ‖clip Q x - x‖}
  have hclosed : IsClosed s := by
    unfold s
    exact isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (↑((grid Q).map (clip Q)) : Set Hilbert)) ?_ hclosed hv
  rintro _ ⟨u,hu,rfl⟩
  have he := (Submodule.mem_orthogonal closedSpace x).mp hx u (grid_le Q hu)
  change ‖⟪clip Q u,x⟫_ℂ‖ ≤ _
  rw [clip_symm, ← sub_zero ⟪u,clip Q x⟫_ℂ, ← he, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (lift_bound hQ hu) (norm_nonneg _))

theorem head_tendsto_orthogonal {x : Hilbert} (hx : x ∈ closedSpaceᗮ) :
    Tendsto (fun Q => (headSpace Q).starProjection x) atTop (𝓝 0) := by
  let v := fun Q => (headSpace Q).starProjection x
  have hsq : Tendsto (fun Q => ‖v Q‖ ^ 2) atTop (𝓝 0) := by
    have hb : Tendsto (fun Q => 10 * (1 + ‖x‖) * ‖clip Q x - x‖) atTop (𝓝 0) := by
      simpa using ((tendsto_clip x).sub_const x).norm.const_mul (10 * (1 + ‖x‖))
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop 3] with Q hQ
    have hp : (⟪v Q,x⟫_ℂ).re = ‖v Q‖ ^ 2 :=
      (headSpace Q).re_inner_starProjection_eq_normSq x
    rw [← hp]
    refine (Complex.re_le_norm _).trans ((pair_bound hQ hx
      ((headSpace Q).starProjection_apply_mem x)).trans ?_)
    gcongr
    exact (headSpace Q).norm_starProjection_apply_le x
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [v, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt


/-- The vectors approximable by projections form a closed linear subspace. -/
private def recovered (A : ℕ → Submodule ℂ Hilbert) [∀ Q, (A Q).HasOrthogonalProjection] :
    Submodule ℂ Hilbert where
  carrier := {x | Tendsto (fun Q => (A Q).starProjection x) atTop (𝓝 x)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun Q => (A Q).starProjection x) atTop (𝓝 x) at hx
    change Tendsto (fun Q => (A Q).starProjection y) atTop (𝓝 y) at hy
    simpa only [Set.mem_ofPred_eq, map_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto (fun Q => (A Q).starProjection x) atTop (𝓝 x) at hx
    simpa only [Set.mem_ofPred_eq, map_smul] using hx.const_smul c

private theorem recovered_closed (A : ℕ → Submodule ℂ Hilbert)
    [∀ Q, (A Q).HasOrthogonalProjection] : IsClosed (recovered A : Set Hilbert) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun Q => (A Q).starProjection x) atTop (𝓝 x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  change Tendsto (fun Q => (A Q).starProjection y) atTop (𝓝 y) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with Q hQ
  have hp : dist ((A Q).starProjection x) ((A Q).starProjection y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A Q).norm_starProjection_apply_le _
  exact (dist_triangle _ ((A Q).starProjection y) _).trans_lt (by
    have := dist_triangle ((A Q).starProjection y) y x
    rw [dist_comm y x] at this
    linarith)

private theorem recovered_of_approx (A : ℕ → Submodule ℂ Hilbert)
    [∀ Q, (A Q).HasOrthogonalProjection] {x : Hilbert} {u : ℕ → Hilbert}
    (hu : ∀ᶠ Q in atTop, u Q ∈ A Q) (h : Tendsto u atTop (𝓝 x)) : x ∈ recovered A := by
  change Tendsto (fun Q => (A Q).starProjection x) atTop (𝓝 x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu, Metric.tendsto_nhds.mp h ε hε] with Q hQ hd
  rw [dist_comm, dist_eq_norm, Submodule.starProjection_minimal]
  rw [dist_comm, dist_eq_norm] at hd
  exact lt_of_le_of_lt (ciInf_le ⟨0, by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩
    (⟨u Q,hQ⟩ : A Q)) hd

private theorem head_recovers : closedSpace ≤ recovered headSpace := by
  apply Submodule.topologicalClosure_minimal _ _ (recovered_closed _)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨u,hu,h⟩ := approx_generator a.2
  apply recovered_of_approx headSpace (u := fun Q => clip Q (u Q))
  · filter_upwards [hu] with Q hQ
    exact Submodule.le_topologicalClosure _ ⟨u Q,hQ,rfl⟩
  · have hz : Tendsto (fun Q => clip Q (u Q - generator a)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun Q => clip_contract Q _)
        (by simpa using (h.sub_const (generator a)).norm)
    have hh := hz.add (tendsto_clip (generator a))
    simpa only [map_sub, sub_add_cancel, zero_add] using hh

theorem head_tendsto (x : Hilbert) :
    Tendsto (fun Q => (headSpace Q).starProjection x) atTop
      (𝓝 (closedSpace.starProjection x)) := by
  have hp : Tendsto (fun Q => (headSpace Q).starProjection (closedSpace.starProjection x))
      atTop (𝓝 (closedSpace.starProjection x)) :=
    head_recovers (closedSpace.starProjection_apply_mem x)
  have h := (head_tendsto_orthogonal (Submodule.sub_starProjection_mem_orthogonal
    (K := closedSpace) x)).add hp
  simpa only [map_sub, sub_add_cancel, zero_add] using h


/-- Cell j is the rescaled interval [j/Q,(j+1)/Q), with 2 ≤ j < Q - 1.
The restriction at the upper end removes the forced residual cell. -/
def cell (Q j : ℕ) : Hilbert :=
  indicatorConstLp 2 (show MeasurableSet {x : ℝ | ⌊x * Q⌋₊ = j} from
    (show Measurable (fun x : ℝ => x * Q) from measurable_id.mul measurable_const).nat_floor
        (measurableSet_singleton j))
    (measure_ne_top _ _) (1:ℂ)

theorem cell_ae (Q j : ℕ) :
    ∀ᵐ x ∂intervalMeasure, cell Q j x = if j = ⌊x * Q⌋₊ then 1 else 0 := by
  unfold cell
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := intervalMeasure)
    (hs := (show MeasurableSet {x : ℝ | ⌊x * Q⌋₊ = j} from
      (show Measurable (fun x : ℝ => x * Q) from measurable_id.mul measurable_const).nat_floor
        (measurableSet_singleton j)))
    (hμs := measure_ne_top _ _) (c := (1:ℂ))] with x hx
  rw [hx]
  by_cases h : j = ⌊x * Q⌋₊
  · rw [if_pos h, indicator_of_mem (show x ∈ {t : ℝ | ⌊t * Q⌋₊ = j} from h.symm)]
  · rw [if_neg h, indicator_of_notMem (show x ∉ {t : ℝ | ⌊t * Q⌋₊ = j} from Ne.symm h)]

def cells (Q : ℕ) : Submodule ℂ Hilbert :=
  Submodule.span ℂ (cell Q '' (↑(Finset.Ico 2 (Q - 1)) : Set ℕ))

instance (Q : ℕ) : FiniteDimensional ℂ (cells Q) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

def sampled (Q : ℕ) (f : BoundedContinuousFunction ℝ ℂ) : Hilbert :=
  ∑ j ∈ Finset.Ico 2 (Q - 1), f ((j:ℝ)/Q) • cell Q j

private theorem sampled_ae (Q : ℕ) (f : BoundedContinuousFunction ℝ ℂ) :
    ∀ᵐ x ∂intervalMeasure, sampled Q f x =
      if ⌊x * Q⌋₊ ∈ Finset.Ico 2 (Q - 1) then f (primeRoundedParameter x Q) else 0 := by
  filter_upwards [Lp.coeFn_finsetSum (Finset.Ico 2 (Q - 1))
      (fun j => f ((j:ℝ)/Q) • cell Q j),
    ae_all_iff.mpr (fun j : ℕ => Lp.coeFn_smul (f ((j:ℝ)/Q)) (cell Q j)),
    ae_all_iff.mpr (cell_ae Q)] with x hx he hc
  unfold sampled
  rw [hx, Finset.sum_apply]
  simp only [he, Pi.smul_apply, smul_eq_mul, hc, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', primeRoundedParameter]

private theorem sampled_tendsto (f : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun Q => sampled Q f) atTop
      (𝓝 (BoundedContinuousFunction.toLp 2 intervalMeasure ℂ f)) := by
  have he := BoundedContinuousFunction.coeFn_toLp 2 intervalMeasure ℂ f
  refine tendsto_of_ae_bound _ _ (fun _ => (‖f‖ + ‖f‖)^2) (integrable_const _) ?_ ?_
  · intro Q
    filter_upwards [he, sampled_ae Q f] with x hf hx
    rw [hf,hx]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (f.norm_coe_le_norm _)
    split
    · exact f.norm_coe_le_norm _
    · simp
  · filter_upwards [he, ae_all_iff.mpr (fun Q => sampled_ae Q f),
      (ae_restrict_mem (μ := volume) (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)),
      Measure.ae_ne intervalMeasure 1] with x hf hx hm hn
    rw [hf]
    have hlt : x < 1 := lt_of_le_of_ne hm.2 hn
    have ht : Tendsto (primeRoundedParameter x) atTop (𝓝 x) :=
      (tendsto_nat_floor_mul_div_atTop hm.1.le).comp tendsto_natCast_atTop_atTop
    refine (f.continuous.continuousAt.tendsto.comp ht).congr' ?_
    have hd : Tendsto (fun Q : ℕ => 2 / (Q:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hd.eventually (gt_mem_nhds hm.1), hd.eventually
      (gt_mem_nhds (sub_pos.mpr hlt)), eventually_ge_atTop 1] with Q h₁ h₂ hQ
    have hp : (0:ℝ) < Q := by exact_mod_cast hQ
    have ha : 2 ≤ ⌊x * Q⌋₊ := Nat.le_floor (by
      push_cast
      exact ((div_lt_iff₀ hp).mp h₁).le)
    have hb : (⌊x * Q⌋₊:ℝ) + 1 < Q := by
      linarith [(div_lt_iff₀ hp).mp h₂, Nat.floor_le (mul_nonneg hm.1.le hp.le)]
    have hb' : ⌊x * Q⌋₊ + 1 < Q := by exact_mod_cast hb
    rw [hx Q, if_pos (Finset.mem_Ico.mpr ⟨ha,by omega⟩)]
    rfl

/-- The mesh averages converge to the identity even though three cells
are omitted. -/
theorem cells_tendsto (x : Hilbert) :
    Tendsto (fun Q => (cells Q).starProjection x) atTop (𝓝 x) := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℂ intervalMeasure ℂ
    (p := 2) (by norm_num)
  change x ∈ recovered cells
  refine closure_minimal ?_ (recovered_closed cells) (hd x)
  rintro _ ⟨f,rfl⟩
  refine recovered_of_approx cells ?_ (sampled_tendsto f)
  filter_upwards with Q
  exact (cells Q).sum_mem fun j hj => (cells Q).smul_mem _
    (Submodule.subset_span ⟨j,hj,rfl⟩)

end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
