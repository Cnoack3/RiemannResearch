import RiemannResearch.RH.NymanRationalPeriod
import RiemannResearch.RH.BurnolVolterraRange
import RiemannResearch.RH.NymanMellinMultiplicity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Analytic multiplicities for half-line Volterra ranges

Each causal factor increases Laplace vanishing order by one at its parameter.
Stripping factors gives a sufficient condition including all repetitions.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace RiemannResearch.RH.Burnol.Volterra
set_option backward.isDefEq.respectTransparency false

def laplaceTransform (x : HalfLine) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp (-(z * t)) * x t ∂halfLineMeasure

private theorem eval_rep (x : HalfLine) (z : RightParameter) :
    (fun t => inner ℂ ((laplace_mem z).toLp _ t) (x t)) =ᵐ[halfLineMeasure]
      fun t : ℝ => Complex.exp (-(z.val * t)) * x t := by
  filter_upwards [(laplace_mem z).coeFn_toLp] with t ht
  rw [ht]
  simp [RCLike.inner_apply, mul_comm]

theorem laplaceTransform_eq_eval (x : HalfLine) (z : RightParameter) :
    laplaceTransform x z = laplaceEval z x := by
  change _ = inner ℂ ((laplace_mem z).toLp _) x
  rw [L2.inner_def, integral_congr_ae (eval_rep x z)]
  rfl

theorem laplaceTransform_integrable (x : HalfLine) (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun t : ℝ => Complex.exp (-(z * t)) * x t) halfLineMeasure :=
  (L2.integrable_inner (𝕜 := ℂ) ((laplace_mem ⟨z,hz⟩).toLp _) x).congr (eval_rep x ⟨z,hz⟩)

private theorem laplace_diff (x : HalfLine) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (laplaceTransform x) z := by
  let b := z.re / 3
  have hb : 0 < b := by dsimp [b]; positivity
  let U := {w : ℂ | 2*b < w.re}
  have hU : U ∈ 𝓝 z := Complex.continuous_re.continuousAt
    (Ioi_mem_nhds (by dsimp [b]; linarith))
  let F := fun (w : ℂ) (t : ℝ) => Complex.exp (-(w*t)) * x t
  let G := fun (w : ℂ) (t : ℝ) => -(t : ℂ) * F w t
  have hi (w : ℂ) (h : 0 < w.re) : Integrable (F w) halfLineMeasure := laplaceTransform_integrable x w h
  have hd (t : ℝ) (w : ℂ) : HasDerivAt (fun y => F y t) (G w t) w := by
    convert ((((hasDerivAt_id' w).mul_const (t : ℂ)).neg.cexp).mul_const (x t)) using 1 <;>
      first | rfl | (dsimp [G, F]; ring)
  have hm : AEStronglyMeasurable (G z) halfLineMeasure :=
    (by fun_prop : Continuous (fun t : ℝ => -(t : ℂ))).aestronglyMeasurable.mul (hi z hz).1
  have hbound : ∀ᵐ t ∂halfLineMeasure, ∀ w ∈ U, ‖G w t‖ ≤ b⁻¹ * ‖F (b : ℂ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    change 0 < t at ht
    change 2*b < w.re at hw
    have h1 : t ≤ b⁻¹ * Real.exp (b*t) := by
      rw [inv_mul_eq_div, le_div_iff₀ hb]
      linarith [Real.add_one_le_exp (b*t)]
    have h2 : t * Real.exp (-(w.re*t)) ≤ b⁻¹ * Real.exp (-(b*t)) := calc
      _ ≤ (b⁻¹ * Real.exp (b*t)) * Real.exp (-(w.re*t)) := by gcongr
      _ = b⁻¹ * Real.exp (b*t - w.re*t) := by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) ht.le])) (by positivity)
    simpa [G, F, norm_mul, Complex.norm_exp, Complex.mul_re, abs_of_pos ht, mul_assoc]
      using mul_le_mul_of_nonneg_right h2 (norm_nonneg (x t))
  have he : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) halfLineMeasure := by
    filter_upwards [hU] with w hw
    exact (hi w ((by positivity : 0 < 2*b).trans hw)).1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU he (hi z hz) hm hbound
    ((hi (b : ℂ) hb).norm.const_mul b⁻¹) (.of_forall fun t w _ => hd t w)).2.differentiableAt

theorem laplace_analytic (x : HalfLine) (z : RightParameter) :
    AnalyticAt ℂ (laplaceTransform x) z.val := by
  have h : DifferentiableOn ℂ (laplaceTransform x) {w : ℂ | 0 < w.re} :=
    fun w hw => (laplace_diff x w hw).differentiableWithinAt
  exact h.analyticAt (Complex.continuous_re.continuousAt (Ioi_mem_nhds z.property))

theorem factor_order (a z : RightParameter) (x : HalfLine) :
    analyticOrderAt (laplaceTransform (halfLineFactor a.val a.property x)) z.val =
      (if a = z then 1 else 0) + analyticOrderAt (laplaceTransform x) z.val := by
  let q := fun w : ℂ => (w + conj a.val)⁻¹
  have hn : z.val + conj a.val ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
    linarith [a.property, z.property]
  have hq : AnalyticAt ℂ q z.val := (analyticAt_id.add analyticAt_const).inv hn
  let p := fun w : ℂ => w - a.val
  have hp : AnalyticAt ℂ p z.val := analyticAt_id.sub analyticAt_const
  have he : laplaceTransform (halfLineFactor a.val a.property x) =ᶠ[𝓝 z.val]
      (p * q) * laplaceTransform x := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds z.property)]
      with w hw
    have h := laplaceEval_factor a ⟨w, hw⟩ x
    simp only [← laplaceTransform_eq_eval] at h
    exact h
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (hp.mul hq) (laplace_analytic x z),
    analyticOrderAt_mul hp hq, hq.analyticOrderAt_eq_zero.mpr (inv_ne_zero hn), add_zero]
  by_cases h : a = z
  · subst z
    have hp1 : analyticOrderAt p a.val = (1 : ℕ) := by
      apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hp).mpr
      constructor
      · intro i hi
        have : i = 0 := Nat.lt_one_iff.mp hi
        simp [this, p]
      · rw [iteratedDeriv_one]
        have hd := ((hasDerivAt_id' a.val).sub_const a.val).deriv
        rw [hd]
        exact one_ne_zero
    simp [hp1]
  · have hn' : p z.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e.symm))
    rw [if_neg h, hp.analyticOrderAt_eq_zero.mpr hn']

theorem mem_productRange_iff_order (l : List RightParameter) (x : HalfLine) :
    x ∈ productRange l ↔ ∀ z : RightParameter,
      (l.count z : ℕ∞) ≤ analyticOrderAt (laplaceTransform x) z.val := by
  classical
  induction l generalizing x with
  | nil =>
    constructor
    · simp
    · exact fun _ => ⟨x, rfl⟩
  | cons a l ih =>
    have he (y : HalfLine) (z : RightParameter) :
        ((a :: l).count z : ℕ∞) ≤ analyticOrderAt
          (laplaceTransform (halfLineFactor a.val a.property y)) z.val ↔
          (l.count z : ℕ∞) ≤ analyticOrderAt (laplaceTransform y) z.val := by
      rw [factor_order]
      by_cases h : a = z
      · subst z
        simp [add_comm]
      · simp [h]
    constructor
    · rintro ⟨y, rfl⟩ z
      exact (he (productOperator l y) z).mpr ((ih _).mp ⟨y,rfl⟩ z)
    · intro h
      have hx : x ∈ productRange [a] := by
        rw [productRange_singleton]
        change laplaceEval a x = 0
        rw [← laplaceTransform_eq_eval]
        by_contra hn
        have h' := h a
        rw [(laplace_analytic x a).analyticOrderAt_eq_zero.mpr hn] at h'
        simp at h'
      obtain ⟨y, hy⟩ := hx
      change halfLineFactor a.val a.property y = x at hy
      have hm := (ih y).mpr (fun z => (he y z).mp (by rw [hy]; exact h z))
      obtain ⟨v, rfl⟩ := hm
      exact ⟨v, hy⟩

open ContinuousNyman

private def coord (t : ℝ) := Real.exp (-t)

private theorem coord_image : coord '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  · intro hx
    exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), by simp [coord, Real.exp_log hx.1]⟩

private theorem coord_deriv (t : ℝ) (_ : t ∈ Ioi 0) :
    HasDerivWithinAt coord (-coord t) (Ioi 0) t := by
  unfold coord
  simpa using ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s := Ioi 0))

private theorem coord_inj : InjOn coord (Ioi 0) := fun _ _ _ _ h =>
  neg_injective (Real.exp_injective h)

private theorem coord_integral (g : ℝ → ℂ) :
    (∫ t, g t ∂intervalMeasure) = ∫ u, (coord u : ℂ) * g (coord u) ∂halfLineMeasure := by
  change (∫ t in Ioc (0 : ℝ) 1, g t) = _
  rw [integral_Ioc_eq_integral_Ioo, ← coord_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi coord_deriv coord_inj]
  apply integral_congr_ae
  exact .of_forall fun t => by simp [coord, abs_of_pos (Real.exp_pos _), Complex.real_smul]

private def transport (x : Hilbert) (t : ℝ) := (Real.exp (-t/2) : ℂ) * x (coord t)

private theorem weight (t : ℝ) : Real.exp (-t/2)^2 = coord t := by
  rw [sq, ← Real.exp_add, coord]
  congr 1
  ring

private theorem transport_mem (x : Hilbert) : MemLp (transport x) 2 halfLineMeasure := by
  have hm : Measurable (transport x) :=
    (by fun_prop : Measurable (fun t : ℝ => (Real.exp (-t/2) : ℂ))).mul
      ((Lp.stronglyMeasurable x).measurable.comp (by unfold coord; fun_prop))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    coord_deriv coord_inj (fun t => ‖x t‖ ^ 2)).mp (by
      rw [coord_image]
      exact IntegrableOn.mono_set hi Ioo_subset_Ioc_self)
  apply hh.congr
  exact .of_forall fun t => by
    simp only [transport, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, weight, abs_neg, smul_eq_mul]
    rw [abs_of_pos (show 0 < coord t from Real.exp_pos _)]

def logImage (x : Hilbert) : HalfLine := (transport_mem x).toLp _

theorem logImage_inner (x y : Hilbert) : inner ℂ (logImage x) (logImage y) = inner ℂ x y := by
  rw [L2.inner_def, L2.inner_def, coord_integral]
  apply integral_congr_ae
  filter_upwards [(transport_mem x).coeFn_toLp, (transport_mem y).coeFn_toLp] with t hx hy
  rw [show logImage x t = _ from hx, show logImage y t = _ from hy]
  simp only [transport, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← weight,
    Complex.ofReal_pow]
  ring

theorem logImage_laplace (x : Hilbert) (z : ℂ) :
    laplaceTransform (logImage x) z = intervalMellin x (z + 1/2) := by
  rw [intervalMellin, coord_integral, laplaceTransform]
  apply integral_congr_ae
  filter_upwards [(transport_mem x).coeFn_toLp] with t ht
  rw [show logImage x t = _ from ht]
  unfold transport coord
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp only [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem parameter_inj : Function.Injective zeroParameter := by
  intro x y h
  apply Subtype.ext
  exact sub_left_injective (congrArg Subtype.val h)

private theorem count_list (l : List RightZero) (z : RightParameter) :
    (zeroList l).count z =
      (l.map fun ρ => if zeroParameter ρ = z then Zeta23.zeroMult ρ else 0).sum := by
  classical
  induction l with
  | nil => simp [zeroList]
  | cons ρ l ih =>
    change (List.replicate _ _ ++ zeroList l).count z = _
    have eqv : (zeroParameter ρ).val = z.val ↔ zeroParameter ρ = z :=
      ⟨Subtype.ext, fun e => congrArg Subtype.val e⟩
    simp [List.count_append, List.count_replicate, ih, eqv]

private theorem count_prefix {F : ℕ → Finset RightZero} (hF : Monotone F) (n : ℕ)
    (z : RightParameter) : (zeroPrefix F n).count z =
      ∑ ρ ∈ F n, if zeroParameter ρ = z then Zeta23.zeroMult ρ else 0 := by
  classical
  induction n with
  | zero => simp [zeroPrefix, count_list]
  | succ n ih =>
    rw [zeroPrefix, List.count_append, ih, count_list]
    simp only [Finset.sum_map_toList]
    rw [add_comm, Finset.sum_sdiff (hF (Nat.le_succ n))]

theorem logImage_mem_intersection {F : ℕ → Finset RightZero} (hF : Monotone F)
    {x : Hilbert} (hx : x ∈ closedSpace) : logImage x ∈ intersectionRange F := by
  classical
  simp only [intersectionRange, prefixRange, Submodule.mem_iInf, mem_productRange_iff_order]
  intro n z
  rw [count_prefix hF]
  by_cases he : ∃ ρ ∈ F n, zeroParameter ρ = z
  · obtain ⟨ρ, hρ, rfl⟩ := he
    simp only [parameter_inj.eq_iff, Finset.sum_ite_eq', hρ, if_true]
    let g := fun z : ℂ => z + 1/2
    have hg : g (zeroParameter ρ).val = ρ.val := by simp [g, zeroParameter]
    have ha : AnalyticAt ℂ g (zeroParameter ρ).val := analyticAt_id.add analyticAt_const
    have hd := ((hasDerivAt_id' (zeroParameter ρ).val).add_const (1/2)).deriv
    have hn : deriv g (zeroParameter ρ).val ≠ 0 := by rw [hd]; exact one_ne_zero
    rw [show laplaceTransform (logImage x) = intervalMellin x ∘ g from funext (logImage_laplace x),
      analyticOrderAt_comp_of_deriv_ne_zero ha hn, hg]
    have hle (m : ℕ∞) : (m.toNat : ℕ∞) ≤ m := by
      cases m using ENat.recTopCoe <;> simp
    exact (hle _).trans
      (zeta_order_le_closedSpace_mellin_order hx ρ.property.2 ρ.property.1.2.2)
  · have hzero : (∑ ρ ∈ F n, if zeroParameter ρ = z then Zeta23.zeroMult ρ else 0) = 0 :=
      Finset.sum_eq_zero fun ρ hρ => if_neg (fun e => he ⟨ρ,hρ,e⟩)
    rw [hzero]; simp

private theorem kernel_inner (x : Hilbert) :
    inner ℂ kernel (logImage x) = inner ℂ unitVector x := by
  have hi : inner ℂ unitVector x = ∫ t, x t ∂intervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [unitVector_ae] with t ht
    simp [ht, RCLike.inner_apply]
  rw [hi, coord_integral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelCore.property.2.coeFn_toLp, (transport_mem x).coeFn_toLp] with t hk hx
  rw [show kernel t = unitInput t from hk, show logImage x t = _ from hx]
  simp only [transport, unitInput, RCLike.inner_apply, ← Complex.ofReal_exp,
    Complex.conj_ofReal, ← weight, Complex.ofReal_pow, neg_div]
  ring

open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- Exact difference between the zero product and the actual legal capacity. -/
theorem product_capacity_gap {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    productSq - (⨆ K, normalizedLegalTailMeanCapacity K) =
      ‖(intersectionRange F).starProjection kernel -
        logImage (closedSpace.starProjection unitVector)‖ ^ 2 := by
  let W := intersectionRange F
  let p := closedSpace.starProjection unitVector
  let v := logImage p
  let w := W.starProjection kernel
  have hp : p ∈ closedSpace := closedSpace.starProjection_apply_mem _
  have hv : v ∈ W := logImage_mem_intersection hF hp
  have h1 := W.starProjection_inner_eq_zero kernel v hv
  have h2 := closedSpace.starProjection_inner_eq_zero unitVector p hp
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  have he : inner ℂ w v = inner ℂ p p := h1.symm.trans ((kernel_inner p).trans h2)
  have hh : inner ℂ v w = inner ℂ p p := by
    rw [← inner_conj_symm, he, inner_conj_symm]
  have hid : inner ℂ (w-v) (w-v) = inner ℂ w w - inner ℂ p p := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, he, hh, logImage_inner]
    ring
  rw [normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection,
    ← intersectionRange_projection_energy hF hex]
  simp only [inner_self_eq_norm_sq_to_K] at hid
  exact_mod_cast hid.symm

theorem capacity_le_zero_product : (⨆ K, normalizedLegalTailMeanCapacity K) ≤ productSq := by
  obtain ⟨F,hF,hex⟩ := exists_exhaustive_zero_tower
  apply sub_nonneg.mp
  rw [product_capacity_gap hF hex]
  positivity

/-- A single projection membership suffices for the scalar identity. -/
theorem capacity_eq_product_iff {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    (⨆ K, normalizedLegalTailMeanCapacity K) = productSq ↔
      ∃ x ∈ closedSpace, logImage x = (intersectionRange F).starProjection kernel := by
  have h := product_capacity_gap hF hex
  constructor
  · intro e
    rw [e, sub_self] at h
    have he := norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
    exact ⟨_, closedSpace.starProjection_apply_mem _, (sub_eq_zero.mp he).symm⟩
  · rintro ⟨x,hx,he⟩
    have hp : closedSpace.starProjection unitVector = x := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hx
      intro y hy
      have h0 := (intersectionRange F).starProjection_inner_eq_zero kernel (logImage y)
        (logImage_mem_intersection hF hy)
      rw [← he, inner_sub_left, kernel_inner, logImage_inner] at h0
      rwa [inner_sub_left]
    rw [hp, he, sub_self, norm_zero, zero_pow (by norm_num)] at h
    exact (sub_eq_zero.mp h).symm

/-- Every rational period pays at least one quarter of the full zero-product deficit. -/
theorem product_deficit_le_one_period {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (Q : ℕ) (hQ : 0 < Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hQa : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - productSq ≤
      4 * ∫ u in Ioc (1 : ℝ) (1 + Q), reciprocalTrialLoss S a c u / u^2 :=
  (sub_le_sub_left capacity_le_zero_product 1).trans
    (capacity_deficit_le_one_period S a c Q hQ ha hQa)

/--
info: 'RiemannResearch.RH.Burnol.Volterra.laplaceTransform_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplaceTransform_eq_eval

/--
info: 'RiemannResearch.RH.Burnol.Volterra.laplace_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplace_analytic

/--
info: 'RiemannResearch.RH.Burnol.Volterra.factor_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factor_order

/--
info: 'RiemannResearch.RH.Burnol.Volterra.mem_productRange_iff_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_productRange_iff_order

/--
info: 'RiemannResearch.RH.Burnol.Volterra.logImage_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logImage_inner

/--
info: 'RiemannResearch.RH.Burnol.Volterra.logImage_laplace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logImage_laplace

/--
info: 'RiemannResearch.RH.Burnol.Volterra.logImage_mem_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logImage_mem_intersection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.product_capacity_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_capacity_gap

/--
info: 'RiemannResearch.RH.Burnol.Volterra.capacity_le_zero_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_le_zero_product

/--
info: 'RiemannResearch.RH.Burnol.Volterra.capacity_eq_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_eq_product_iff

/--
info: 'RiemannResearch.RH.Burnol.Volterra.product_deficit_le_one_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_deficit_le_one_period

end RiemannResearch.RH.Burnol.Volterra
