import RiemannResearch.Analysis.ActualDyadicJointLaws

/-!
Signed height and angular tests on the full actual dyadic zero multiset.
See *Two joint laws for zeta zeros in a dyadic height interval* and
Ford–Zaharescu (https://arxiv.org/abs/math/0405459).
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 ProbabilityTheory
open scoped BigOperators Topology ENNReal ComplexConjugate Pointwise
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein ActualZeroOrdinate MontgomeryLocalMass

private theorem change_height_variable {U : ℝ} (hU : 0 < U) (q : ℝ → ℝ) :
    (∫ t in U..2*U, q (height U t)) = U * ∫ r in (0:ℝ)..1, q r := by
  have ha := intervalIntegral.integral_comp_add_right
    (a:=U) (b:=2*U) (fun v : ℝ => q (U⁻¹*v)) (-U)
  have hb := intervalIntegral.integral_comp_mul_left (a:=0) (b:=U) q (inv_ne_zero hU.ne')
  simp only [inv_inv, smul_eq_mul, mul_zero, inv_mul_cancel₀ hU.ne'] at hb
  rw [show (fun t : ℝ => q (height U t)) = (fun t => q (U⁻¹*(t + -U))) by
    funext t; congr 1; simp [height,div_eq_mul_inv,sub_eq_add_neg,mul_comm]]
  rw [ha, show U + -U = 0 by ring, show 2*U + -U = U by ring,hb]

private theorem centered_smooth_height {U : ℝ} (hu : 0 < U) (b : ℝ → ℝ)
    (hc : Continuous b) :
    (∫ t in U..2*U, b (height U t) * slope t) -
    smoothPrefix U 1 * (∫ s in (0:ℝ)..1, b s) =
      U * (∫ s in (0:ℝ)..1, b s * (Real.log (1+s) - (2*Real.log 2-1)) / (2*Real.pi)) := by
  let ℓ := Real.log (U/(2*Real.pi))
  let m := 2*Real.log 2-1
  have hp : 0 < 2*Real.pi := by positivity
  have hlog : ContinuousOn (fun s : ℝ => Real.log (1+s)) (Icc 0 1) := by
    apply ContinuousOn.log (by fun_prop)
    intro s hs
    linarith [hs.1]
  have hi : IntervalIntegrable b volume 0 1 := hc.intervalIntegrable _ _
  have hij : IntervalIntegrable (fun s : ℝ => b s * Real.log (1+s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hc.continuousOn.mul hlog
  have he (t : ℝ) (ht : t ∈ uIcc U (2*U)) :
      b (height U t)*slope t =
        (fun s => b s * (ℓ + Real.log (1+s)) / (2*Real.pi)) (height U t) := by
    rw [uIcc_of_le (by linarith : U ≤ 2*U)] at ht
    have ht' := hu.trans_le ht.1
    have he : 1 + height U t = t/U := by unfold height; field_simp; ring
    have hv : t/(2*Real.pi) = U/(2*Real.pi)*(t/U) := by field_simp
    unfold DyadicZeroWasserstein.slope
    dsimp only [ℓ]
    rw [he,hv,Real.log_mul (div_pos hu hp).ne' (div_pos ht' hu).ne']
    ring
  rw [intervalIntegral.integral_congr he, change_height_variable hu
    (fun s => b s * (ℓ + Real.log (1+s)) / (2*Real.pi))]
  have hs : smoothPrefix U 1 = U/(2*Real.pi)*(ℓ+m) := by
    dsimp only [smoothPrefix, ℓ, m]
    rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  rw [hs]
  change _ = U * (∫ s in (0:ℝ)..1, b s * (Real.log (1+s) - m) / (2*Real.pi))
  simp_rw [mul_add, mul_sub]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi.mul_const ℓ) hij,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hij (hi.mul_const m), intervalIntegral.integral_mul_const]
  dsimp [m]
  ring

/-- All continuously differentiable height weights. This is the whole zero
angular mode, including its normalization by the actual window count. -/
theorem signed_height_test (b b' : ℝ → ℝ) (hd : ∀ r, HasDerivAt b (b' r) r)
    (hc' : Continuous b') :
    Tendsto (fun U : ℝ => (massSum U (fun ρ => b (height U ρ.im)) -
        mass U * (∫ s in (0:ℝ)..1, b s))/U) atTop
      (𝓝 (∫ s in (0:ℝ)..1, b s*(Real.log (1+s)-(2*Real.log 2-1))/(2*Real.pi))) := by
  have hc : Continuous b := continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
    (hc.abs.continuousOn : ContinuousOn (fun r => |b r|) (Icc (0:ℝ) 1))
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
    (hc'.abs.continuousOn : ContinuousOn (fun r => |b' r|) (Icc (0:ℝ) 1))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0,by norm_num,rfl⟩)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0,by norm_num,rfl⟩)
  obtain ⟨K,hK,hE⟩ := eventually_uniform_countError
  have hE' := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hE
  obtain ⟨J,hJ,hN⟩ := uniform_height_prefix
  let B := ∫ s in (0:ℝ)..1, b s
  let A := ∫ s in (0:ℝ)..1, b s*(Real.log (1+s)-(2*Real.log 2-1))/(2*Real.pi)
  let C := 4*M*K+2*D*K+J*|B|
  suffices z : Tendsto (fun U : ℝ => (massSum U (fun ρ => b (height U ρ.im))-mass U*B)/U - A)
      atTop (𝓝 0) by simpa [A,B] using z.add_const A
  apply squeeze_zero_norm' (a:=fun U : ℝ => C*Real.log U/U) _ (by
    simpa [id_eq,mul_div_assoc] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C)
  filter_upwards [hE',hN,eventually_ge_atTop (2:ℝ)] with U herr hmass hu
  have hp : 0 < U := by linarith
  have h12 : U ≤ 2*U := by linarith
  have he (t : ℝ) (ht : t ∈ Icc U (2*U)) : |countError t| ≤ 2*K*Real.log U := by
    have h := herr t ⟨hp.le.trans ht.1,ht.2⟩
    change |countError t| ≤ K * Real.log (2*U) at h
    rw [Real.log_mul (by norm_num) hp.ne'] at h
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<2) hu) hK]
  have hh (t : ℝ) (ht : t ∈ Icc U (2*U)) : height U t ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,(div_le_iff₀ hp).2 (by linarith [ht.2])⟩
  have hab := abel_estimate (H:=fun t => b (height U t)) (H':=fun t => b' (height U t)/U)
    (B:=countMain) (d:=slope) (K:=M) (L:=D/U) hp
    (fun t => by
      have h := (hd (height U t)).comp t (((hasDerivAt_id t).sub_const U).div_const U)
      simpa [height,Function.comp_def,div_eq_mul_inv] using h)
    (by unfold height; fun_prop) (slope_continuous hp)
    (fun t ht => countMain_deriv (hp.trans_le ht.1))
    (fun t ht => hM ⟨_,hh t ht,rfl⟩) (by
      intro t ht
      rw [abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hD ⟨_,hh t ht,rfl⟩) hp.le)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=U) (b:=2*U) (C:=2*K*Real.log U) (f:=fun t => |countError t|) (by
      intro t ht; rw [uIoc_of_le h12] at ht
      simpa [Real.norm_eq_abs] using he t ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,show 2*U-U = U by ring,abs_of_pos hp] at hI
  have hI' := (le_abs_self _).trans hI
  change _ ≤ M*(|countError U|+|countError (2*U)|) + D/U*(∫ t in U..2*U, |countError t|) at hab
  have hab' : |massSum U (fun ρ => b (height U ρ.im)) - ∫ t in U..2*U, b (height U t)*slope t| ≤
      (4*M*K+2*D*K)*Real.log U := by
    apply hab.trans
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (he U ⟨le_rfl,h12⟩) (he (2*U) ⟨h12,le_rfl⟩)) hM0
    have h2 := mul_le_mul_of_nonneg_left hI' (div_nonneg hD0 hp.le)
    rw [show D/U*(2*K*Real.log U*U) = 2*D*K*Real.log U by field_simp] at h2
    linarith
  have hN1 := hmass 1 (by norm_num)
  have hNl : |mass U-smoothPrefix U 1| ≤ J*Real.log U := by simpa only [mass, show (1:ℝ)+1 = 2 by norm_num, mul_comm U (2:ℝ)] using hN1
  have hsm := centered_smooth_height hp b hc
  change (∫ t in U..2*U, b (height U t)*slope t)-smoothPrefix U 1*B = U*A at hsm
  have hsplit : massSum U (fun ρ => b (height U ρ.im))-mass U*B-U*A =
      (massSum U (fun ρ => b (height U ρ.im)) - ∫ t in U..2*U, b (height U t)*slope t) -
      (mass U-smoothPrefix U 1)*B := by rw [←hsm]; ring
  rw [Real.norm_eq_abs,show (massSum U (fun ρ => b (height U ρ.im))-mass U*B)/U-A =
    (massSum U (fun ρ => b (height U ρ.im))-mass U*B-U*A)/U by field_simp,abs_div,abs_of_pos hp,hsplit]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (abs_sub _ _).trans
  rw [abs_mul]
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_right hNl (abs_nonneg B)]

/-- Uniform in the relative-height endpoint. This is the fixed-mode input
for partial summation against a height-dependent Fourier coefficient. -/
theorem uniform_mode_prefix {u : ℝ} (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      ‖ordinateSum (U*(1+s)) u - ordinateSum U u -
        ((U*s : ℝ) : ℂ) * (modeBias u : ℂ)‖ ≤ ε*U := by
  have h := cumulative_mode_limit hu
  have hdist := (Metric.tendsto_nhds.mp h) (ε/3) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hdist
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with U ht hU s hs
  have h0 : U ≤ U*(1+s) := by nlinarith [mul_nonneg hU.le hs.1]
  have h1 : U*(1+s) ≤ 2*U := by nlinarith [mul_le_mul_of_nonneg_left hs.2 hU.le]
  have hb (t : ℝ) (htt : U ≤ t) :
      ‖ordinateSum t u - (t : ℂ)*(modeBias u : ℂ)‖ ≤ (ε/3)*t := by
    have hp := hU.trans_le htt
    have hv := hT t (ht.trans htt)
    rw [dist_eq_norm] at hv
    have eq : ordinateSum t u - (t:ℂ)*(modeBias u : ℂ) =
        (ordinateSum t u/(t:ℂ) - modeBias u)*(t:ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hv.le hp.le
  have eq : ordinateSum (U*(1+s)) u - ordinateSum U u - ((U*s:ℝ):ℂ)*(modeBias u : ℂ) =
      (ordinateSum (U*(1+s)) u - ((U*(1+s):ℝ):ℂ)*(modeBias u : ℂ)) -
      (ordinateSum U u - (U:ℂ)*(modeBias u : ℂ)) := by push_cast; ring
  rw [eq]
  apply (norm_sub_le _ _).trans
  linarith [hb (U*(1+s)) h0, hb U le_rfl, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε/3)]

private theorem integral_suffix {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (b g : ℝ → ℂ)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (g r) r) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ r in (0:ℝ)..1, (Ici y).indicator g r) = b 1 - b y := by
  have he : Ici y ∩ Ioc 0 1 = Icc y 1 := by
    ext r
    simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.trans_le h.1,h.2⟩⟩
  have hsub : uIcc y 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hy1]; exact Icc_subset_Icc hy.le le_rfl
  rw [intervalIntegral.integral_of_le (by norm_num),integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy1,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hd r (hsub hr)) ((hg.mono hsub).intervalIntegrable)]

private theorem suffix_integrable (y : ℝ) (g : ℝ → ℂ) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    IntervalIntegrable ((Ici y).indicator g) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).2
  exact (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici

/-- Actual dyadic prefix for an arbitrary physical frequency, expressed in
the occurrence type of the *same* window. -/
theorem prefix_eq_copies {U r : ℝ} (hU : 0 < U) (hr : r ∈ Icc (0:ℝ) 1) (u : ℝ) :
    (∑ i : Occ U, if height U i.1.val.im ≤ r then ZeroOrdinate.phase u i.1.val.im else 0) =
      ordinateSum (U*(1+r)) u - ordinateSum U u := by
  classical
  have hlo : U ≤ U*(1+r) := by nlinarith [mul_nonneg hU.le hr.1]
  have hhi : U*(1+r) ≤ 2*U := by nlinarith [mul_le_mul_of_nonneg_left hr.2 hU.le]
  rw [ordinateSum,ordinateSum,sum_sub_eq_window_sum _ _ hU.le hlo]
  let S := (zerosIn_finite U (2*U)).toFinset
  have eq : (zerosIn_finite U (U*(1+r))).toFinset =
      S.filter (fun z : ℂ => height U z.im ≤ r) := by
    ext z
    simp only [S,Set.Finite.mem_toFinset,Finset.mem_filter,zerosIn,Set.mem_setOf_eq]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ (z.im-U)/U ≤ r
    rw [div_le_iff₀ hU]
    constructor
    · rintro ⟨hz,hl,hr'⟩
      exact ⟨⟨hz,hl,hr'.trans hhi⟩,by nlinarith⟩
    · rintro ⟨⟨hz,hl,_⟩,hr'⟩
      exact ⟨hz,hl,by nlinarith⟩
  rw [eq,Finset.sum_filter]
  simp only [Occ,WindowCopies,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.sum_attach S (fun z : ℂ => if height U z.im ≤ r then
    (zeroMult z : ℂ)*ZeroOrdinate.phase u z.im else 0)]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Exact partial summation on the unit height interval, with arbitrary
complex weights on the actual occurrences. -/
theorem weighted_window_abel {U : ℝ} (hU : 0 < U) (u : ℝ) (b g : ℝ → ℂ)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (g r) r) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∑ i : Occ U, ZeroOrdinate.phase u i.1.val.im * b (height U i.1.val.im)) =
      (ordinateSum (2*U) u - ordinateSum U u)*b 1 -
      ∫ r in (0:ℝ)..1, (ordinateSum (U*(1+r)) u - ordinateSum U u)*g r := by
  classical
  let s := fun i : Occ U => height U i.1.val.im
  let w := fun i : Occ U => ZeroOrdinate.phase u i.1.val.im
  have hb (i : Occ U) : 0 < s i ∧ s i ≤ 1 :=
    ⟨div_pos (sub_pos.mpr (occ_bounds i).1) hU,(div_le_iff₀ hU).2 (by linarith [(occ_bounds i).2])⟩
  have hsum : ∑ i, w i = ordinateSum (2*U) u - ordinateSum U u := by
    have h := prefix_eq_copies hU (r:=1) (by norm_num) u
    have hsi (i : Occ U) : height U i.1.val.im ≤ 1 := (hb i).2
    simpa only [hsi,if_true,show U*(1+1) = 2*U by ring,w] using h
  have he : (∫ r in (0:ℝ)..1, (ordinateSum (U*(1+r)) u - ordinateSum U u)*g r) =
      ∑ i : Occ U, w i * (b 1-b (s i)) := by
    calc
      _ = ∫ r in (0:ℝ)..1, ∑ i : Occ U, w i * (Ici (s i)).indicator g r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
        change (ordinateSum (U*(1+r)) u - ordinateSum U u)*g r = _
        rw [← prefix_eq_copies hU hr u,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : s i ≤ r <;> simp [s,w,Set.indicator,Set.mem_Ici] at h ⊢ <;> simp [h]
      _ = ∑ i : Occ U, ∫ r in (0:ℝ)..1, w i * (Ici (s i)).indicator g r :=
        intervalIntegral.integral_finsetSum (fun i _ => (suffix_integrable _ _ hg).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_const_mul,integral_suffix (hb i).1 (hb i).2 b g hd hg]
  rw [he,←hsum,Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  dsimp only [w,s]
  abel
theorem weighted_dyadic_mode {u : ℝ} (hu : 0 < u) (b g : ℝ → ℂ)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (g r) r) (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    Tendsto (fun U : ℝ => (∑ i : Occ U, ZeroOrdinate.phase u i.1.val.im *
      b (height U i.1.val.im))/(U:ℂ)) atTop
      (𝓝 ((modeBias u : ℂ) * (∫ r in (0:ℝ)..1, b r))) := by
  let c : ℂ := modeBias u
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hgi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le h01] using hg
  have hi : IntervalIntegrable (fun r : ℝ => (r:ℂ)*g r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h01]
    exact Complex.continuous_ofReal.continuousOn.mul hg
  have hind : (∫ r in (0:ℝ)..1, (r:ℂ)*g r) = b 1 - ∫ r in (0:ℝ)..1, b r := by
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=(0:ℝ)) (b:=1) (u:=fun r : ℝ => (r:ℂ)) (u':=fun _ => (1:ℂ)) (v:=b) (v':=g)
      (fun r _ => Complex.ofRealCLM.hasDerivAt) (fun r hr => hd r ((uIcc_of_le h01) ▸ hr))
      intervalIntegrable_const hgi
    simpa using hp
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hg.norm
  have M₀ : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0,by norm_num,rfl⟩)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ/(M+‖b 1‖+1)
  have he : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [uniform_mode_prefix hu he,eventually_gt_atTop (0:ℝ)] with U hp hU
  let A := fun r : ℝ => ordinateSum (U*(1+r)) u - ordinateSum U u
  have hpre (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖A r - (U:ℂ)*(r:ℂ)*c‖ ≤ ε*U := by
    simpa [A,c] using hp r hr
  have hAn : IntervalIntegrable (fun r => A r*g r) volume 0 1 := by
    have hj := IntervalIntegrable.sum (Finset.univ : Finset (Occ U)) (fun i _ =>
      (suffix_integrable (height U i.1.val.im) g hg).const_mul (ZeroOrdinate.phase u i.1.val.im))
    apply hj.congr
    intro r hr
    rw [uIoc_of_le h01] at hr
    change _ = (ordinateSum (U*(1+r)) u - ordinateSum U u)*g r
    rw [← prefix_eq_copies hU ⟨hr.1.le,hr.2⟩, Finset.sum_mul]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : height U i.1.val.im ≤ r <;> simp [Set.indicator,Set.mem_Ici,h]
  let J := ∫ r in (0:ℝ)..1, (A r - (U:ℂ)*(r:ℂ)*c)*g r
  have heJ : J = (∫ r in (0:ℝ)..1, A r*g r) - ((U:ℂ)*c) * (b 1 - ∫ r in (0:ℝ)..1, b r) := by
    have heq (r : ℝ) : (A r - (U:ℂ)*(r:ℂ)*c)*g r =
      A r*g r-((U:ℂ)*c)*((r:ℂ)*g r) := by ring
    simp only [J,heq,intervalIntegral.integral_sub hAn (hi.const_mul _),
      intervalIntegral.integral_const_mul,hind]
  have hJ : ‖J‖ ≤ ε*U*M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=ε*U*M) (f:=fun r => (A r - (U:ℂ)*(r:ℂ)*c)*g r) (by
        intro r hr
        rw [uIoc_of_le h01] at hr
        rw [norm_mul]
        exact mul_le_mul (hpre _ ⟨hr.1.le,hr.2⟩) (hM ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩)
          (norm_nonneg _) (by positivity))
    simpa [J] using h
  have hp1 : ‖A 1 - (U:ℂ)*c‖ ≤ ε*U := by simpa using hpre 1 (by norm_num)
  have h2 : A 1 = ordinateSum (2*U) u - ordinateSum U u := by
    dsimp [A]; rw [show U*(1+1) = 2*U by ring]
  rw [dist_eq_norm,weighted_window_abel hU u b g hd hg,←h2]
  change ‖(A 1*b 1 - ∫ r in (0:ℝ)..1,A r*g r)/(U:ℂ) - c*(∫ r in (0:ℝ)..1,b r)‖ < δ
  rw [show (A 1*b 1 - ∫ r in (0:ℝ)..1,A r*g r)/(U:ℂ)-c*(∫ r in (0:ℝ)..1,b r) =
    ((A 1-(U:ℂ)*c)*b 1-J)/(U:ℂ) by rw [heJ]; field_simp [Complex.ofReal_ne_zero.mpr hU.ne']; ring,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU,div_lt_iff₀ hU]
  apply (norm_sub_le _ _).trans_lt
  rw [norm_mul]
  have hb1 := mul_le_mul_of_nonneg_right hp1 (norm_nonneg (b 1))
  have heq : ε*(M+‖b 1‖+1) = δ := by dsimp [ε]; field_simp
  nlinarith [mul_pos he hU, congrArg (fun x : ℝ => x*U) heq]
/-- The squared Taylor remainder has sublinear total mass, unconditionally. -/
theorem dyadic_square_displacement :
    Tendsto (fun U : ℝ => massSum U (fun ρ => (ρ.re-1/2)^2)/U) atTop (𝓝 0) := by
  have h := horizontalEnergy_div_height_isBigO_loglog_sq_div_log.trans_tendsto
    horizontalLogRate_tendsto_zero
  have htwo := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hd := (htwo.const_mul 2).sub h
  simp only [mul_zero, sub_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hU
  rw [massSum_eq_difference hU.le]
  change 2*(horizontalEnergy (2*U)/(2*U))-horizontalEnergy U/U =
    (horizontalEnergy (2*U)-horizontalEnergy U)/U
  field_simp

/-- A uniform first-order Taylor estimate on the compact cube, using a
linear modulus plus a quadratic bound for the part away from the slice. -/
def TaylorEstimate (F : Test) (b : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ β ∈ Icc (0:ℝ) 1,
    ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    |F (β,s,x)-F (1/2,s,x)-b s x*(β-1/2)| ≤ ε*|β-1/2|+K*(β-1/2)^2

def sliceTest (F : Test) : Test := fun t => F (1/2,t.2)

theorem horizontal_taylor_transfer_of_firstMoment (α : ℝ) (F : Test) (b : ℝ → ℝ → ℝ)
    (htay : TaylorEstimate F b)
    (hfirst : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ U : ℝ in atTop,
      massSum U (fun ρ => |ρ.re-1/2|) ≤ D*U) :
    Tendsto (fun U : ℝ => centeredTest α F U - centeredTest α (sliceTest F) U)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,hfirst⟩ := hfirst
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ/(2*(D+1))
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK,hb⟩ := htay ε he
  have hsmall := (dyadic_square_displacement.const_mul K).eventually_lt_const
    (show K*0 < δ/2 by linarith)
  filter_upwards [hfirst,hsmall,eventually_gt_atTop (0:ℝ)] with U hF hS hU
  let s := fun ρ : ℂ => height U ρ.im
  let x := fun ρ : ℂ => Int.fract (α*ρ.im)
  let v := fun ρ : ℂ => ρ.re-1/2
  let R := fun ρ : ℂ => F (ρ.re,s ρ,x ρ)-F (1/2,s ρ,x ρ)-b (s ρ) (x ρ)*v ρ
  have hlin := horizontal_linear_cancel hU.le (fun t => b (height U t) (Int.fract (α*t)))
  have hEq : centeredTest α F U - centeredTest α (sliceTest F) U = massSum U R / U := by
    unfold centeredTest sliceTest
    have hlin' : (∑ i : Occ U, b (s i.1.val) (x i.1.val) * v i.1.val) = 0 := hlin
    dsimp only [massSum,R]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hlin']
    dsimp only [s,x,v]
    ring
  have hpoint (i : Occ U) :
      |R i.1.val| ≤ ε*|v i.1.val|+K*(v i.1.val)^2 := by
    have him := occ_bounds i
    have hz := (zerosIn_finite U (2*U)).mem_toFinset.mp i.1.property
    have hs0 : 0 ≤ s i.1.val := div_nonneg (sub_nonneg.mpr him.1.le) hU.le
    have hs1 : s i.1.val ≤ 1 := (div_le_iff₀ hU).2 (by linarith [him.2])
    exact hb _ ⟨hz.1.2.1.le,hz.1.2.2.le⟩ _ ⟨hs0,hs1⟩ _
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hsum : |massSum U R| ≤ ε*massSum U (fun ρ => |v ρ|)+K*massSum U (fun ρ => v ρ^2) := by
    unfold massSum
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hpoint i)
  rw [dist_eq_norm,sub_zero,Real.norm_eq_abs,hEq,abs_div,abs_of_pos hU]
  apply (div_le_div_of_nonneg_right hsum hU.le).trans_lt
  rw [add_div,mul_div_assoc,mul_div_assoc]
  have hhead : ε * (massSum U (fun ρ => |v ρ|)/U) ≤ δ/2 := by
    have h' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hU).2 hF) he.le
    apply h'.trans
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  change K * (massSum U (fun ρ => (v ρ)^2)/U) < δ/2 at hS
  linarith

theorem horizontal_taylor_transfer (α : ℝ) (F : Test) (b : ℝ → ℝ → ℝ)
    (htay : TaylorEstimate F b) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) :
    Tendsto (fun U : ℝ => centeredTest α F U - centeredTest α (sliceTest F) U)
      atTop (𝓝 0) :=
  horizontal_taylor_transfer_of_firstMoment α F b htay (horizontal_sum hslope hs)

/-- With the horizontal estimate supplied, the fixed-scale theorem for the
marked observations is equivalent to the same critical-slice test. -/
theorem prescribed_signed_iff_slice (α : ℝ) (F : Test) (b : ℝ → ℝ → ℝ)
    (ht : TaylorEstimate F b) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) :
    Tendsto (centeredTest α F) atTop (𝓝 (signedBias α F)) ↔
    Tendsto (centeredTest α (sliceTest F)) atTop (𝓝 (signedBias α F)) := by
  have h := horizontal_taylor_transfer α F b ht hslope hs
  constructor
  · intro hF
    simpa [sub_sub_cancel, sub_zero] using hF.sub h
  · intro hF
    simpa [sub_add_cancel, zero_add] using h.add hF

/-- Continuous differentiation on the closed height cylinder supplies the
uniform horizontal Taylor estimate, even at either endpoint in height. -/
theorem exists_horizontal_taylor {F : Test} (hF : smoothPeriodic F) :
    ∃ b : ℝ → ℝ → ℝ, TaylorEstimate F b := by
  let D : Set (ℝ × ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ univ)
  let Q : Set (ℝ × ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  let e : ℝ × ℝ × ℝ := (1,0,0)
  let G := fun p => fderivWithin ℝ F D p e
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_Icc_zero_one.prod
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1,hp.2.1,mem_univ _⟩
  have hc : ContinuousOn G Q := ((hF.1.continuousOn_fderivWithin hD (by norm_num)).clm_apply
    (continuousOn_const (c:=e))).mono hsub
  obtain ⟨M,hM⟩ := hQ.bddAbove_image hc.norm
  have hmid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨(1/2,1/2,1/2),⟨hmid,hmid,hmid⟩,rfl⟩)
  refine ⟨fun s x => G (1/2,s,x),?_⟩
  intro ε hε
  obtain ⟨η,hη,hclose⟩ := (Metric.uniformContinuousOn_iff.mp (hQ.uniformContinuousOn_of_continuous hc)) ε hε
  let K := 2*M/η
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro β hβ s hs x hx
  let S := uIcc (1/2:ℝ) β
  have hS : S ⊆ Icc (0:ℝ) 1 := by
    rcases le_total (1/2:ℝ) β with hl | hl
    · rw [show S = Icc (1/2:ℝ) β from uIcc_of_le hl]
      exact Icc_subset_Icc hmid.1 hβ.2
    · rw [show S = Icc β (1/2:ℝ) from uIcc_of_ge hl]
      exact Icc_subset_Icc hβ.1 hmid.2
  have hb (r : ℝ) (hr : r ∈ S) : |r-1/2| ≤ |β-1/2| := by
    rcases le_total (1/2:ℝ) β with hl | hl
    · rw [show S = Icc (1/2:ℝ) β from uIcc_of_le hl] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1),abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith [hr.2]
    · rw [show S = Icc β (1/2:ℝ) from uIcc_of_ge hl] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [hr.1]
  have hp (r : ℝ) (hr : r ∈ S) : (r,s,x) ∈ Q := ⟨hS hr,hs,hx⟩
  have hp0 : (1/2,s,x) ∈ Q := ⟨hmid,hs,hx⟩
  have bound (r : ℝ) (hr : r ∈ S) : ‖G (r,s,x) - G (1/2,s,x)‖ ≤ ε+K*|β-1/2| := by
    have hdist : dist (r,s,x) ((1/2:ℝ),s,x) = |r-1/2| := by
      simp [Prod.dist_eq,Real.dist_eq]
    by_cases hsmall : |r-1/2| < η
    · have h := hclose _ (hp r hr) _ hp0 (hdist ▸ hsmall)
      rw [dist_eq_norm] at h
      linarith [mul_nonneg hK (abs_nonneg (β-1/2))]
    · have hbig : η ≤ |β-1/2| := (le_of_not_gt hsmall).trans (hb r hr)
      have hKm := mul_le_mul_of_nonneg_left hbig hK
      have heq : K*η = 2*M := by dsimp [K]; field_simp
      apply (norm_sub_le _ _).trans
      linarith [hM ⟨(r,s,x),hp r hr,rfl⟩,hM ⟨(1/2,s,x),hp0,rfl⟩]
  let f := fun r : ℝ => F (r,s,x) - G (1/2,s,x)*(r-1/2)
  have hd (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt f (G (r,s,x)-G (1/2,s,x)) S r := by
    have hline : HasDerivAt (fun t : ℝ => (t,s,x)) e r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (s,x))
    have hdiff := ((hF.1.differentiableOn (by norm_num)) _ (hsub (hp r hr))).hasFDerivWithinAt
    have hc' := hdiff.comp_hasDerivWithinAt r hline.hasDerivWithinAt (fun t ht => hsub (hp t ht))
    have hfirst : HasDerivWithinAt (fun t : ℝ => F (t,s,x)) (G (r,s,x)) S r := hc'
    have hlinear : HasDerivAt (fun t : ℝ => t - (1/2 : ℝ)) 1 r :=
      (hasDerivAt_id r).sub_const (1/2 : ℝ)
    have hsecond : HasDerivWithinAt (fun t : ℝ => G (1/2,s,x) * (t - (1/2 : ℝ)))
        (G (1/2,s,x)) S r := by
      simpa only [mul_one] using ((hlinear.const_mul (G (1/2,s,x))).hasDerivWithinAt (s:=S))
    exact hfirst.sub hsecond
  have hmv := (convex_uIcc (1/2:ℝ) β).norm_image_sub_le_of_norm_hasDerivWithin_le hd bound
    left_mem_uIcc right_mem_uIcc
  dsimp [f] at hmv
  simp only [sub_self,mul_zero,sub_zero,Real.norm_eq_abs] at hmv
  change |F (β,s,x)-F (1/2,s,x)-G (1/2,s,x)*(β-1/2)| ≤ _
  rw [show F (β,s,x)-F (1/2,s,x)-G (1/2,s,x)*(β-1/2) =
    F (β,s,x)-G (1/2,s,x)*(β-1/2)-F (1/2,s,x) by ring]
  apply hmv.trans_eq
  rw [add_mul, mul_assoc, ← sq, sq_abs]

/-- The signed coefficient has the classical exponentially decaying envelope,
including frequencies arbitrarily close to an integral prime power. -/
theorem modeBias_envelope {u : ℝ} (hu : 0 < u) :
    |modeBias u| ≤ u * Real.exp (-(u/2)) := by
  classical
  by_cases hr : ∃ n : ℕ, u = Real.log n
  · have he := hr.choose_spec
    have hk : 1 < hr.choose := by
      by_contra! hn
      have hcases : hr.choose = 0 ∨ hr.choose = 1 := by omega
      rcases hcases with h | h <;> simp [h] at he <;> linarith
    have hn : 0 < (hr.choose : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    have hroot : Real.sqrt (hr.choose : ℝ) = Real.exp (u/2) := by
      calc
        _ = Real.exp (Real.log (Real.sqrt (hr.choose : ℝ))) :=
          (Real.exp_log (Real.sqrt_pos.mpr hn)).symm
        _ = _ := by rw [Real.log_sqrt hn.le,←he]
    simp only [modeBias,dif_pos hr,abs_neg,abs_of_nonneg (rationalLandauMain_nonneg _ _)]
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide : 1 ≤ 1) hk]
    simp only [one_dvd,if_true,Nat.div_one,Nat.cast_one,div_one,hroot]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    have hMangoldt : ArithmeticFunction.vonMangoldt hr.choose ≤ u :=
      ArithmeticFunction.vonMangoldt_le_log.trans_eq he.symm
    have hh : ArithmeticFunction.vonMangoldt hr.choose ≤ u * (2*Real.pi) := by
      nlinarith [Real.pi_gt_three, mul_nonneg hu.le (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three])]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
  · simp [modeBias, hr, mul_nonneg hu.le (Real.exp_pos _).le]

/-- The specified angular density is a uniformly convergent Fourier series
and in particular gives a continuous signed density at every nonzero scale. -/
theorem angularBias_continuous {α : ℝ} (hα : α ≠ 0) : Continuous (angularBias α) := by
  let c := 2 * Real.pi * |α|
  let r := Real.exp (-(c/2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs := ((summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r) hr)).mul_left (2*c)
  unfold angularBias
  apply continuous_tsum (fun _ => by fun_prop) hs
  intro k x
  have hk : 0 < c*((k:ℝ)+1) := by positivity
  have h := modeBias_envelope hk
  have he : Real.exp (-(c*((k:ℝ)+1)/2)) = r^(k+1) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  rw [he] at h
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
  simp only [mul_one,Nat.cast_add,Nat.cast_one,pow_one]
  change 2*|modeBias (c*((k:ℝ)+1))| ≤ 2*c*(((k:ℝ)+1)*r^(k+1))
  linarith

/-- For a smooth marked test the only zero-density input to horizontal
transfer is the dyadic first absolute moment. -/
theorem smooth_horizontal_transfer (α : ℝ) {F : Test} (hF : smoothPeriodic F)
    (hfirst : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ U : ℝ in atTop,
      massSum U (fun ρ => |ρ.re-1/2|) ≤ D*U) :
    Tendsto (fun U : ℝ => centeredTest α F U - centeredTest α (sliceTest F) U)
      atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := exists_horizontal_taylor hF
  exact horizontal_taylor_transfer_of_firstMoment α F b hb hfirst

/-- At every integral logarithm the coefficient is exactly the centered
von Mangoldt coefficient, including integers with vanishing von Mangoldt value. -/
theorem modeBias_log {n : ℕ} (hn : 1 < n) :
    modeBias (Real.log n) =
      -(ArithmeticFunction.vonMangoldt n / (2*Real.pi*Real.sqrt n)) := by
  classical
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hu := Real.log_pos hn1
  let hr : ∃ m : ℕ, Real.log (n:ℝ) = Real.log m := ⟨n,rfl⟩
  have he := hr.choose_spec
  have hk : 1 < hr.choose := by
    by_contra! hb
    have hcases : hr.choose = 0 ∨ hr.choose = 1 := by omega
    have hz : Real.log (hr.choose : ℝ) = 0 := by rcases hcases with h | h <;> simp [h]
    exact hu.ne' (he.trans hz)
  have hm : 0 < (hr.choose : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hval := congrArg Real.exp he
  rw [Real.exp_log (zero_lt_one.trans hn1),Real.exp_log hm] at hval
  have hc : hr.choose = n := by exact_mod_cast hval.symm
  unfold modeBias
  rw [dif_pos hr,hc,rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide : 1 ≤ 1) hn]
  simp

/-- A finite family of height-weighted positive Fourier modes is summed
before the limit. Real and imaginary parts give cosine and sine tests. -/
theorem finite_weighted_dyadic_modes {ι : Type*} (modes : Finset ι) (u : ι → ℝ)
    (b g : ι → ℝ → ℂ) (hu : ∀ j ∈ modes, 0 < u j)
    (hd : ∀ j ∈ modes, ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt (b j) (g j r) r)
    (hg : ∀ j ∈ modes, ContinuousOn (g j) (Icc (0:ℝ) 1)) :
    Tendsto (fun U : ℝ => (∑ i : Occ U, ∑ j ∈ modes,
        ZeroOrdinate.phase (u j) i.1.val.im * b j (height U i.1.val.im))/(U:ℂ))
      atTop (𝓝 (∑ j ∈ modes,(modeBias (u j) : ℂ)*(∫ r in (0:ℝ)..1, b j r))) := by
  have h := tendsto_finsetSum modes (fun j hj =>
    weighted_dyadic_mode (hu j hj) (b j) (g j) (hd j hj) (hg j hj))
  apply h.congr'
  filter_upwards with U
  rw [Finset.sum_comm (s:=Finset.univ) (t:=modes),Finset.sum_div]

end RiemannResearch.Analysis.ActualDyadicJointLaws
