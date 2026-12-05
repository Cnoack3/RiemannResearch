import RiemannResearch.RH.BurnolVolterraProjection

/-!
# Range of a single half-line Blaschke factor

On continuous inputs the causal inverse has parameter -conj a. On inputs
that vanish eventually, the growing tail of this inverse disappears when
the Laplace evaluation at a vanishes. Correcting dense approximants by one
fixed input extends this inversion to the closed evaluation kernel.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal
namespace RiemannResearch.RH.Burnol.Volterra
set_option backward.isDefEq.respectTransparency false

private theorem laplace_mem (z : RightParameter) :
    MemLp (fun t : ℝ => conj (Complex.exp (-(z.val * t)))) 2 halfLineMeasure := by
  have hc : Continuous (fun t : ℝ => conj (Complex.exp (-(z.val * t)))) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have he (t : ℝ) : ‖conj (Complex.exp (-(z.val * t)))‖ ^ 2 =
      Real.exp ((-2 * z.val.re) * t) := by
    rw [Complex.norm_conj, Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp [Complex.mul_re]
    ring
  simp_rw [he]
  exact integrableOn_exp_mul_Ioi (by linarith [z.property]) 0

/-- Bounded physical Laplace evaluation. -/
def laplaceEval (z : RightParameter) : HalfLine →L[ℂ] ℂ :=
  innerSL ℂ ((laplace_mem z).toLp _)

private theorem laplace_core (z : RightParameter) (f : core) :
    Tendsto (fun R => ∫ t in 0..R, Complex.exp (-(z.val * t)) * f.val t) atTop
      (𝓝 (laplaceEval z (coreMap f))) := by
  let k := (laplace_mem z).toLp _
  have he : (fun t => inner ℂ (k t) (coreMap f t)) =ᵐ[halfLineMeasure]
      fun t => Complex.exp (-(z.val * t)) * f.val t := by
    filter_upwards [(laplace_mem z).coeFn_toLp, f.property.2.coeFn_toLp] with t ht hf
    rw [show k t = _ from ht, show coreMap f t = _ from hf]
    simp [RCLike.inner_apply, mul_comm]
  change Tendsto _ _ (𝓝 (inner ℂ k (coreMap f)))
  rw [L2.inner_def, integral_congr_ae he]
  exact intervalIntegral_tendsto_integral_Ioi 0
    ((L2.integrable_inner (𝕜 := ℂ) k (coreMap f)).congr he) tendsto_id

private abbrev shortCore := {f : core // ∀ᶠ t in atTop, f.val t = 0}

private theorem short_dense : DenseRange (fun f : shortCore => coreMap f.val) := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨g, hs, hg, hc, hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε.ne'
  obtain ⟨B, hB⟩ := hs.bddAbove
  have he : ∀ᶠ t : ℝ in atTop, g t = 0 := by
    filter_upwards [eventually_gt_atTop B] with t ht
    by_contra hn
    exact ht.not_ge (hB (subset_closure hn))
  let x : shortCore := ⟨⟨g, hc, hm⟩, he⟩
  refine ⟨coreMap x.val, ⟨x, rfl⟩, ?_⟩
  change hm.toLp _ ∈ Metric.closedEBall f ε
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

theorem laplaceEval_factor (a z : RightParameter) (x : HalfLine) :
    laplaceEval z (halfLineFactor a.val a.property x) =
      ((z.val - a.val) / (z.val + conj a.val)) * laplaceEval z x := by
  refine short_dense.induction_on (p := fun y => laplaceEval z (halfLineFactor a.val a.property y) =
    ((z.val - a.val) / (z.val + conj a.val)) * laplaceEval z y)
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  let f := g.val
  rw [halfLineFactor_core]
  have hi := (memLp_two_iff_integrable_sq_norm f.property.2.1).mp f.property.2
  exact tendsto_nhds_unique (laplace_core z (coreFactor a.val a.property f))
    (factor_laplace_tendsto _ _ a.property z.property.le f.property.1
      (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) (laplace_core z f))

private theorem factor_inverse (a : RightParameter) {f : ℝ → ℂ} (hf : Continuous f) :
    factor a.val (factor (-conj a.val) f) = f := by
  funext t
  let b := -conj a.val
  have hb : b.re = -a.val.re := by simp [b]
  have hc : b + conj b = 2 * (b.re : ℂ) := by simpa using Complex.add_conj b
  have hn : 2 * (b.re : ℂ) ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr a.property.ne'))
  have h := factor_finite_laplace b b hf t
  rw [hc, sub_self, zero_mul, zero_add] at h
  have hi := mul_left_cancel₀ hn h
  have hs : state a.val (factor b f) t = state b f t := by
    simp only [b, neg_mul, neg_neg] at hi
    rw [state, hi, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  change factor a.val (factor b f) t = _
  rw [factor, hs, factor, hb, Complex.ofReal_neg]
  ring

private theorem short_inverse (a : RightParameter) (g : shortCore)
    (hz : laplaceEval a (coreMap g.val) = 0) : coreMap g.val ∈ productRange [a] := by
  let f := g.val.val
  let b := -conj a.val
  obtain ⟨B, hB⟩ := eventually_atTop.1 g.property
  let U := max B 0
  let F := fun t : ℝ => Complex.exp (-(a.val * t)) * f t
  have hc : Continuous F := by
    exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-(a.val * t)))).mul g.val.property.1
  have he (R : ℝ) (hR : U ≤ R) : (∫ t in 0..R, F t) = ∫ t in 0..U, F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 U) (hc.intervalIntegrable U R), intervalIntegral.integral_of_le hR]
    have hh : (∫ t in Ioc U R, F t) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      simp [F, f, hB t ((le_max_left _ _).trans ht.1.le)]
    rw [hh, add_zero]
  have hu : (∫ t in 0..U, F t) = 0 := by
    have hl := laplace_core a g.val
    rw [hz] at hl
    exact tendsto_nhds_unique tendsto_const_nhds
      (hl.congr' ((eventually_ge_atTop U).mono fun t ht => he t ht))
  have htail (t : ℝ) (ht : U ≤ t) : factor b f t = 0 := by
    have hs : state b f t = 0 := by
      unfold state
      simp only [b, map_neg, Complex.conj_conj, neg_mul]
      change _ * (∫ u in 0..t, F u) = 0
      rw [he t ht, hu, mul_zero]
    rw [factor, hs, mul_zero, sub_zero]
    exact hB t ((le_max_left _ _).trans ht)
  have hg := factor_continuous b g.val.property.1
  have hm : MemLp (factor b f) 2 halfLineMeasure := by
    apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    change IntegrableOn _ (Ioi 0) volume
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right B 0)]
    apply IntegrableOn.union (((hg.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 = ‖factor b f t‖ ^ 2
    rw [htail t ht.le]; simp
  let y : core := ⟨factor b f, hg, hm⟩
  refine ⟨coreMap y, ?_⟩
  change halfLineFactor a.val a.property (coreMap y) = _
  rw [halfLineFactor_core]
  apply congrArg coreMap
  exact Subtype.ext (factor_inverse a g.val.property.1)

theorem productRange_singleton (a : RightParameter) :
    productRange [a] = (laplaceEval a).ker := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change laplaceEval a (halfLineFactor a.val a.property y) = 0
    simp [laplaceEval_factor]
  intro x hx
  change laplaceEval a x = 0 at hx
  have hc : IsClosed (productRange [a] : Set HalfLine) :=
    (productOperator [a]).isometry.isClosedEmbedding.isClosed_range
  by_cases he : ∃ v : shortCore, laplaceEval a (coreMap v.val) ≠ 0
  · obtain ⟨v, hv⟩ := he
    let c := fun y : HalfLine => laplaceEval a y / laplaceEval a (coreMap v.val)
    have h : x - c x • coreMap v.val ∈ productRange [a] := by
      refine short_dense.induction_on (p := fun y => y - c y • coreMap v.val ∈ productRange [a])
        x (hc.preimage (by dsimp [c]; fun_prop)) ?_
      intro g
      let d := c (coreMap g.val)
      have ht : ∀ᶠ t : ℝ in atTop, (g.val - d • v.val).val t = 0 := by
        filter_upwards [g.property, v.property] with t hg hv'
        change g.val.val t - d • v.val.val t = 0
        simp [hg, hv']
      rw [← map_smul, ← map_sub]
      apply short_inverse a ⟨g.val - d • v.val, ht⟩
      simp [d, c, hv]
    simpa [c, hx] using h
  · push Not at he
    exact short_dense.induction_on x hc (fun g => short_inverse a g (he g))

/-- Each occurrence contributes its evaluation vector transported through
all preceding factors. The list retains repeated parameters. -/
def obstructionVectors : List RightParameter → List HalfLine
  | [] => []
  | a :: l => (laplace_mem a).toLp _ ::
      (obstructionVectors l).map (halfLineFactor a.val a.property)

/-- The vectors testing successive occurrences are mutually orthogonal. -/
theorem obstructionVectors_pairwise (l : List RightParameter) :
    (obstructionVectors l).Pairwise (fun v w => inner ℂ v w = 0) := by
  induction l with
  | nil => simp [obstructionVectors]
  | cons a l ih =>
    rw [obstructionVectors, List.pairwise_cons]
    constructor
    · intro v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      change laplaceEval a (halfLineFactor a.val a.property w) = 0
      simp [laplaceEval_factor]
    · rw [List.pairwise_map]
      simpa only [LinearIsometry.inner_map_map] using ih

theorem mem_productRange_iff (l : List RightParameter) (x : HalfLine) :
    x ∈ productRange l ↔ ∀ v ∈ obstructionVectors l, inner ℂ v x = 0 := by
  induction l generalizing x with
  | nil =>
    constructor
    · simp [obstructionVectors]
    · exact fun _ => ⟨x, rfl⟩
  | cons a l ih =>
    let T := halfLineFactor a.val a.property
    constructor
    · rintro ⟨y, rfl⟩ v hv
      change inner ℂ v (T (productOperator l y)) = 0
      rcases List.mem_cons.mp hv with h | h
      · subst v
        change laplaceEval a (halfLineFactor a.val a.property _) = 0
        simp [laplaceEval_factor]
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
        rw [T.inner_map_map]
        exact (ih _).mp ⟨y, rfl⟩ w hw
    · intro h
      have hx : x ∈ productRange [a] := by
        rw [productRange_singleton]
        exact h _ List.mem_cons_self
      obtain ⟨y, hy⟩ := hx
      change T y = x at hy
      have hm : y ∈ productRange l := by
        apply (ih y).mpr
        intro w hw
        rw [← T.inner_map_map w y, hy]
        apply h
        exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨w, hw, rfl⟩))
      obtain ⟨z, rfl⟩ := hm
      exact ⟨z, hy⟩

theorem mem_intersectionRange_iff (F : ℕ → Finset RightZero) (x : HalfLine) :
    x ∈ intersectionRange F ↔
      ∀ n v, v ∈ obstructionVectors (zeroPrefix F n) → inner ℂ v x = 0 := by
  simp only [intersectionRange, prefixRange, Submodule.mem_iInf, mem_productRange_iff]

/-- Ordinary evaluations suffice for pairwise distinct parameters. -/
theorem mem_productRange_iff_distinct (l : List RightParameter) (hl : l.Nodup) (x : HalfLine) :
    x ∈ productRange l ↔ ∀ z ∈ l, laplaceEval z x = 0 := by
  induction l generalizing x with
  | nil =>
    constructor
    · simp
    · exact fun _ => ⟨x, rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    constructor
    · rintro ⟨y, rfl⟩ z hz
      change laplaceEval z (halfLineFactor a.val a.property (productOperator l y)) = 0
      rw [laplaceEval_factor]
      rcases List.mem_cons.mp hz with e | h
      · subst z; simp
      · have hh := (ih hl (productOperator l y)).mp ⟨y, rfl⟩ z h
        rw [hh, mul_zero]
    · intro h
      have hx : x ∈ productRange [a] := by
        rw [productRange_singleton]
        exact h _ List.mem_cons_self
      obtain ⟨y, hy⟩ := hx
      change halfLineFactor a.val a.property y = x at hy
      have hm : y ∈ productRange l := by
        apply (ih hl y).mpr
        intro z hz
        have he := h z (List.mem_cons.mpr (.inr hz))
        rw [← hy, laplaceEval_factor] at he
        have hn : z.val - a.val ≠ 0 := sub_ne_zero.mpr fun eq =>
          ha ((Subtype.ext eq : z = a) ▸ hz)
        have hd : z.val + conj a.val ≠ 0 := by
          intro e
          have hr := congrArg Complex.re e
          simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
          linarith [a.property, z.property]
        exact (mul_eq_zero.mp he).resolve_left (div_ne_zero hn hd)
      obtain ⟨z, rfl⟩ := hm
      exact ⟨z, hy⟩

/--
info: 'RiemannResearch.RH.Burnol.Volterra.laplaceEval_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplaceEval_factor

/--
info: 'RiemannResearch.RH.Burnol.Volterra.productRange_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms productRange_singleton

/--
info: 'RiemannResearch.RH.Burnol.Volterra.obstructionVectors_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms obstructionVectors_pairwise

/--
info: 'RiemannResearch.RH.Burnol.Volterra.mem_productRange_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_productRange_iff

/--
info: 'RiemannResearch.RH.Burnol.Volterra.mem_intersectionRange_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_intersectionRange_iff

/--
info: 'RiemannResearch.RH.Burnol.Volterra.mem_productRange_iff_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_productRange_iff_distinct

end RiemannResearch.RH.Burnol.Volterra
