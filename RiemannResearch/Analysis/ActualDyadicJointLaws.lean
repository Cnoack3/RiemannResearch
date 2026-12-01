import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.ActualZeroLoglogRate

/-!
# Dyadic joint laws of the actual zeta-zero multiset

The source is *Two joint laws for zeta zeros in a dyadic height interval*.
The fixed-frequency coefficient uses Landau's formula in Ford–Zaharescu
(https://arxiv.org/abs/math/0405459). The Gaussian second moment uses the
actual unit-window bound, with multiplicities. The two full target
propositions below distinguish the analytic statements from their proved parts.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 ProbabilityTheory
open scoped BigOperators Topology ENNReal ComplexConjugate Pointwise
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein ActualZeroOrdinate MontgomeryLocalMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The real Fourier coefficient at a positive physical log frequency. -/
def modeBias (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, u = Real.log n then -rationalLandauMain h.choose 1 else 0

/-- Real density given by the two conjugate coefficients at each nonzero mode. -/
def angularBias (α x : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * modeBias (2 * Real.pi * |α| * (k + 1)) *
    Real.cos (2 * Real.pi * (k + 1) * x)

abbrev Test := ℝ × ℝ × ℝ → ℝ

def smoothPeriodic (F : Test) : Prop :=
  ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
  ∀ β s : ℝ, Function.Periodic (fun x => F (β,s,x)) 1

def centeredTest (α : ℝ) (F : Test) (U : ℝ) : ℝ :=
  (massSum U (fun ρ => F (ρ.re, height U ρ.im, Int.fract (α * ρ.im))) -
    mass U * (∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F (1/2,s,x))) / U

def signedBias (α : ℝ) (F : Test) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F (1/2,s,x) *
    (angularBias α x + (Real.log (1+s) - (2*Real.log 2-1))/(2*Real.pi))

def PrescribedSignedLaw : Prop :=
  ∀ α : ℝ, α ≠ 0 → ∀ F : Test, smoothPeriodic F →
    Tendsto (centeredTest α F) atTop (𝓝 (signedBias α F))

/-- A position law on the existing sum-cost space. The index set merely names
coordinates and the scales can be arbitrary reals. -/
def scaleLaw (P : Finset ℕ) (a : P → ℝ) (U : ℝ) : Measure (Space P) :=
  (Ncount U (2*U) : ℝ≥0∞)⁻¹ • ∑ i : Occ U,
    Measure.dirac (i.1.val.re, height U i.1.val.im,
      fun j : P => ((a j * i.1.val.im : ℝ) : AddCircle (1 : ℝ)))

def horizontalMean (U : ℝ) : ℝ := massSum U (fun ρ => |ρ.re-1/2|) / mass U

/-- Primal W₁, defined by all couplings, for Lebesgue-a.e. scale vector. -/
def MetricJointLaw (d : ℕ) : Prop :=
  ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume,
    Tendsto (fun U : ℝ => Real.log U *
      (transportOne (Finset.range d) (scaleLaw _ a U) (nu _) - horizontalMean U))
      atTop (𝓝 (3/4 - Real.log 2))

theorem scaleLaw_probability (P : Finset ℕ) (a : P → ℝ) {U : ℝ}
    (hn : 0 < Ncount U (2*U)) : IsProbabilityMeasure (scaleLaw P a U) := by
  constructor
  simp only [scaleLaw, Measure.smul_apply, Measure.finsetSum_apply, MeasurableSet.univ,
    measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [show Fintype.card (Occ U) = Ncount U (2*U) from card_windowCopies _ _]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

theorem massSum_eq_difference {U : ℝ} (hu : 0 ≤ U) (g : ℂ → ℝ) :
    massSum U g = realSum (2*U) g - realSum U g := by
  have h := congrArg Complex.re (sum_sub_eq_window_sum U (2*U) hu (by linarith)
    (fun ρ => (g ρ : ℂ)))
  rw [massSum_weighted]
  simpa [sum, realSum, Complex.mul_re] using h.symm

/-- Reflection preserves the height, so the linear term vanishes even with
an arbitrary height-dependent coefficient, separately in each dyadic window. -/
theorem horizontal_linear_cancel {U : ℝ} (hu : 0 ≤ U) (b : ℝ → ℝ) :
    massSum U (fun ρ => b ρ.im * (ρ.re-1/2)) = 0 := by
  rw [massSum_eq_difference hu]
  have h (T : ℝ) : realSum T (fun ρ => b ρ.im * (ρ.re-1/2)) = 0 := by
    simpa using ordinate_weighted_odd_displacement_sum T b 0
  simp only [h, sub_self]

theorem cumulative_mode_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun T : ℝ => ordinateSum T u / (T : ℂ)) atTop (𝓝 (modeBias u : ℂ)) := by
  classical
  have hl : Tendsto (fun T : ℝ => landauSum T u / (T : ℂ)) atTop (𝓝 (modeBias u : ℂ)) := by
    by_cases hr : ∃ n : ℕ, u = Real.log n
    · have he := hr.choose_spec
      have hk : 1 < hr.choose := by
        by_contra! hb
        have hcases : hr.choose = 0 ∨ hr.choose = 1 := by omega
        rcases hcases with h | h <;> simp [h] at he <;> linarith
      simpa [modeBias, dif_pos hr, ← he] using
        (tendsto_rational_landau_div (n := hr.choose) (m := 1) (by decide) hk)
    · simpa [modeBias, hr] using tendsto_landau_div_of_nonresonance hu (fun n h => hr ⟨n,h⟩)
  have herr := tendsto_ordinate_landau_of_moving_loglog (fun _ => u)
    (by simpa using horizontalLogRate_tendsto_zero.const_mul (u^2))
  simpa only [sub_div, sub_add_cancel, zero_add] using herr.add hl

/-- Window subtraction, with the original U normalization and signed coefficient. -/
theorem dyadic_mode_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun U : ℝ => (ordinateSum (2*U) u - ordinateSum U u) / (U : ℂ))
      atTop (𝓝 (modeBias u : ℂ)) := by
  have h := cumulative_mode_limit hu
  have htwo := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hlim := (htwo.const_mul (2:ℂ)).sub h
  rw [show 2*(modeBias u : ℂ)-modeBias u = modeBias u by ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hU
  dsimp [Function.comp]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hU.ne']

/-- The primitive of the smooth relative-height profile in the window. -/
def smoothPrefix (U r : ℝ) : ℝ := U / (2 * Real.pi) *
  (r * Real.log (U/(2*Real.pi)) + (1+r)*Real.log (1+r) - r)

theorem smoothPrefix_eq {U r : ℝ} (hU : 0 < U) (hr : 0 ≤ r) :
    smoothPrefix U r = countMain (U*(1+r)) - countMain U := by
  have hv : 0 < 1+r := by linarith
  have hp : 0 < 2*Real.pi := by positivity
  unfold smoothPrefix countMain
  rw [show U*(1+r)/(2*Real.pi) = U/(2*Real.pi)*(1+r) by ring,
    Real.log_mul (div_pos hU hp).ne' hv.ne']
  ring

/-- Full RvM relative-height profile, uniform in the endpoint. -/
theorem uniform_height_prefix :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in atTop, ∀ r ∈ Icc (0:ℝ) 1,
      |(Ncount U (U*(1+r)) : ℝ) - smoothPrefix U r| ≤ C * Real.log U := by
  obtain ⟨C,hC,h⟩ := eventually_uniform_countError
  have hev : ∀ᶠ U : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) (2*U),
      |countError t| ≤ C * Real.log (2*U) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually h
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hev,eventually_ge_atTop (2:ℝ)] with U hb hu r hr
  have up : 0 < U := by linarith
  have h0 : U ≤ U*(1+r) := by nlinarith [mul_nonneg up.le hr.1]
  have h1 : U*(1+r) ≤ 2*U := by nlinarith [mul_le_mul_of_nonneg_left hr.2 up.le]
  have hn : (Ncount 0 (U*(1+r)) : ℝ) = (Ncount 0 U : ℝ) + (Ncount U (U*(1+r)) : ℝ) := by
    exact_mod_cast Ncount_add up.le h0
  have eqn : (Ncount U (U*(1+r)) : ℝ) - smoothPrefix U r =
      countError (U*(1+r)) - countError U := by
    rw [smoothPrefix_eq up hr.1]; unfold countError; linarith
  rw [eqn]
  apply (abs_sub _ _).trans
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hu
  have ha := hb _ (show U*(1+r) ∈ Icc (0:ℝ) (2*U) from ⟨up.le.trans h0,h1⟩)
  have hb' := hb U (show U ∈ Icc (0:ℝ) (2*U) from ⟨up.le,by linarith⟩)
  rw [Real.log_mul (by norm_num) up.ne'] at ha hb'
  nlinarith [mul_le_mul_of_nonneg_left hlog hC]

theorem scaleLaw_integral (P : Finset ℕ) (a : P → ℝ) (U : ℝ) (f : C(Space P,ℝ)) :
    (∫ x, f x ∂scaleLaw P a U) = massSum U (fun ρ =>
      f (ρ.re,height U ρ.im,fun j : P => ((a j * ρ.im : ℝ) : AddCircle (1:ℝ)))) / mass U := by
  rw [scaleLaw, integral_smul_measure, integral_finsetSum_measure]
  · simp [massSum,mass,integral_dirac,div_eq_mul_inv,mul_comm]
  · intro i _
    apply integrable_dirac
    simp

theorem scaleLaw_compact (P : Finset ℕ) (a : P → ℝ) {U : ℝ}
    (hn : 0 < Ncount U (2*U)) : CompactProbabilitySupport (scaleLaw P a U) := by
  let z (i : Occ U) : Space P :=
    (i.1.val.re,height U i.1.val.im,fun j : P => ((a j * i.1.val.im : ℝ) : AddCircle (1:ℝ)))
  let K := Set.range z
  have hf : K.Finite := Set.finite_range _
  refine ⟨K,hf.isCompact,?_⟩
  calc
    scaleLaw P a U K = scaleLaw P a U univ := by
      simp only [scaleLaw, Measure.smul_apply, Measure.finsetSum_apply, hf.measurableSet,
        MeasurableSet.univ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change Measure.dirac (z i) K = Measure.dirac (z i) univ
      simp [Measure.dirac_apply', hf.measurableSet, show z i ∈ K from ⟨i,rfl⟩]
    _ = 1 := (scaleLaw_probability P a hn).measure_univ

def upwardAngular (P : Finset ℕ) (x y : Space P) : ℝ :=
  2 * max (y.2.1-x.2.1) 0 + ∑ j : P, dist (x.2.2 j) (y.2.2 j)

theorem cost_split (P : Finset ℕ) (x y : Space P) :
    cost P x y = |x.1-y.1| + (x.2.1-y.2.1) + upwardAngular P x y := by
  unfold cost upwardAngular
  rcases le_total x.2.1 y.2.1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

def heightMean (U : ℝ) : ℝ := massSum U (fun ρ => height U ρ.im) / mass U

theorem heightMean_limit :
    Tendsto (fun U : ℝ => Real.log U * (heightMean U - 1/2))
      atTop (𝓝 (3/4 - Real.log 2)) := by
  have h := height_mean_limit (∅ : Finset ℕ)
  let g : C(Space (∅ : Finset ℕ),ℝ) := ⟨fun x => x.2.1, by fun_prop⟩
  have he (U : ℝ) : (∫ x, g x ∂mu ∅ U) = heightMean U := integral_mu ∅ U g
  simpa only [show (fun x : Space (∅ : Finset ℕ) => x.2.1) = g from rfl, he] using h

private theorem integrable_on_compact_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Set X} (hK : IsCompact K)
    (hfull : ∀ᵐ x ∂μ, x ∈ K) (f : X → ℝ) (hf : Continuous f) (hm : Measurable f) :
    Integrable f μ := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image hf.norm.continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (hfull.mono (fun x hx => hM ⟨x,hx,rfl⟩))

/-- Each admissible coupling contributes its complete nonnegative excess
above the two marginal first moments. -/
theorem coupling_cost_exact (P : Finset ℕ) (a : P → ℝ) {U : ℝ} (hn : 0 < Ncount U (2*U))
    (π : Measure (Space P × Space P))
    (h₁ : π.map Prod.fst = scaleLaw P a U) (h₂ : π.map Prod.snd = nu P) :
    (∫ xy, cost P xy.1 xy.2 ∂π) = horizontalMean U + (heightMean U - 1/2) +
      ∫ xy, upwardAngular P xy.1 xy.2 ∂π := by
  letI := scaleLaw_probability P a hn
  haveI : IsProbabilityMeasure π := by
    constructor
    have hm := congrArg (fun m : Measure (Space P) => m univ) h₁
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hm
  obtain ⟨K,hK,hmK⟩ := scaleLaw_compact P a hn
  obtain ⟨J,hJ,hmJ⟩ := nu_compact P
  have pull {f : Space P × Space P → Space P} (hf : Measurable f)
      {A : Set (Space P)} (hA : MeasurableSet A) (hm : π.map f A = 1) :
      ∀ᵐ z ∂π, f z ∈ A := by
    apply ae_iff.mpr
    rw [show {z | ¬ f z ∈ A} = (f ⁻¹' A)ᶜ from rfl]
    apply (prob_compl_eq_zero_iff (hf hA)).2
    simpa only [Measure.map_apply hf hA] using hm
  have hk := pull measurable_fst hK.measurableSet (by rwa [h₁])
  have hj := pull measurable_snd hJ.measurableSet (by rwa [h₂])
  have hfull : ∀ᵐ z ∂π, z ∈ K ×ˢ J := hk.and hj
  have intg (f : Space P × Space P → ℝ) (hf : Continuous f) (hm : Measurable f) :
      Integrable f π := integrable_on_compact_ae π (hK.prod hJ) hfull f hf hm
  let A : Set (Space P) := {y | y.1 = 1/2}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_fst measurable_const
  have hmA : nu P A = 1 := by
    have hh : A = (({(1/2 : ℝ)} : Set ℝ) ×ˢ (univ : Set (ℝ × PrimeTorusHaar.Torus P))) := by
      ext x
      simp [A]
    rw [hh]
    simp [nu, Measure.prod_prod]
  have hhalf := pull measurable_snd hA (by rwa [h₂])
  have he : (fun xy : Space P × Space P => cost P xy.1 xy.2) =ᵐ[π]
      fun xy => (|xy.1.1-1/2| + xy.1.2.1) - xy.2.2.1 + upwardAngular P xy.1 xy.2 := by
    filter_upwards [hhalf] with xy hy
    change xy.2.1 = 1/2 at hy
    rw [cost_split, hy]
    ring
  rw [integral_congr_ae he, integral_add (intg _ (by fun_prop) (by fun_prop))
      (intg _ (by unfold upwardAngular; fun_prop) (by unfold upwardAngular; fun_prop)),
    integral_sub (intg _ (by fun_prop) (by fun_prop)) (intg _ (by fun_prop) (by fun_prop)),
    integral_add (intg _ (by fun_prop) (by fun_prop)) (intg _ (by fun_prop) (by fun_prop))]
  have marg₁ (f : C(Space P,ℝ)) : (∫ z, f z.1 ∂π) = ∫ y, f y ∂scaleLaw P a U := by
    rw [← h₁, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have marg₂ (f : C(Space P,ℝ)) : (∫ z, f z.2 ∂π) = ∫ y, f y ∂nu P := by
    rw [← h₂, integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  let f : C(Space P,ℝ) := ⟨fun x => |x.1-1/2|,by fun_prop⟩
  let s : C(Space P,ℝ) := ⟨fun x => x.2.1,by fun_prop⟩
  change ((∫ z, f z.1 ∂π) + (∫ z, s z.1 ∂π) - (∫ z, s z.2 ∂π)) + _ = _
  rw [marg₁, marg₁, marg₂, scaleLaw_integral, scaleLaw_integral]
  change (horizontalMean U + heightMean U - (∫ x : Space P, x.2.1 ∂nu P)) + _ = _
  rw [integral_nu_height]
  ring

/-- Feasible excess costs for exactly the couplings in the primal distance. -/
def excessCosts (P : Finset ℕ) (a : P → ℝ) (U : ℝ) : Set ℝ :=
  {v | ∃ π : Measure (Space P × Space P), π.map Prod.fst = scaleLaw P a U ∧
    π.map Prod.snd = nu P ∧ v = ∫ xy, upwardAngular P xy.1 xy.2 ∂π}

theorem transport_exact (P : Finset ℕ) (a : P → ℝ) {U : ℝ} (hn : 0 < Ncount U (2*U)) :
    transportOne P (scaleLaw P a U) (nu P) =
      horizontalMean U + (heightMean U - 1/2) + sInf (excessCosts P a U) := by
  letI := scaleLaw_probability P a hn
  let c := horizontalMean U + (heightMean U - 1/2)
  have hn' : (excessCosts P a U).Nonempty := by
    let π := (scaleLaw P a U).prod (nu P)
    exact ⟨_,π,by simp [π],by simp [π],rfl⟩
  have hb : BddBelow (excessCosts P a U) := by
    refine ⟨0,?_⟩
    rintro r ⟨π,h₁,h₂,rfl⟩
    apply integral_nonneg
    intro xy
    unfold upwardAngular
    positivity
  have he : {v | ∃ π : Measure (Space P × Space P), π.map Prod.fst = scaleLaw P a U ∧
      π.map Prod.snd = nu P ∧ v = ∫ xy, cost P xy.1 xy.2 ∂π} =
      ({c} : Set ℝ) + excessCosts P a U := by
    ext v
    constructor
    · rintro ⟨π,h₁,h₂,rfl⟩
      refine ⟨c,rfl,_,⟨π,h₁,h₂,rfl⟩,?_⟩
      exact (coupling_cost_exact P a hn π h₁ h₂).symm
    · rintro ⟨x,hx,y,⟨π,h₁,h₂,rfl⟩,rfl⟩
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨π,h₁,h₂,(coupling_cost_exact P a hn π h₁ h₂).symm⟩
  unfold transportOne
  rw [he, csInf_add (Set.singleton_nonempty c) (bddBelow_singleton) hn' hb, csInf_singleton]

/-- The missing upper estimate now concerns only angular travel and relative
height travelled upwards. Horizontal displacement cancels before any limit. -/
theorem metricJointLaw_iff_excess (d : ℕ) :
    MetricJointLaw d ↔ ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume,
      Tendsto (fun U : ℝ => Real.log U * sInf (excessCosts (Finset.range d) a U))
        atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,hm⟩ := dyadic_mass_bounds
  have hn : ∀ᶠ U : ℝ in atTop, 0 < Ncount U (2*U) := by
    filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with U h hU
    have hpos : 0 < mass U := lt_of_lt_of_le (by have := Real.log_pos hU; positivity) h.1
    unfold mass at hpos
    exact_mod_cast hpos
  have he (a : ↥(Finset.range d) → ℝ) : ∀ᶠ U : ℝ in atTop,
      Real.log U*(transportOne _ (scaleLaw _ a U) (nu _)-horizontalMean U) =
      Real.log U*(heightMean U-1/2) + Real.log U*sInf (excessCosts _ a U) := by
    filter_upwards [hn] with U hU
    rw [transport_exact _ _ hU]
    ring
  constructor
  · intro ha
    filter_upwards [ha] with a h
    have z := h.sub heightMean_limit
    simp only [sub_self] at z
    apply z.congr'
    filter_upwards [he a] with U hU
    change Real.log U * _ - Real.log U * _ = _
    rw [hU]; ring
  · intro ha
    filter_upwards [ha] with a h
    have z := heightMean_limit.add h
    simpa only [add_zero] using z.congr' ((he a).mono (fun _ hU => hU.symm))

/-- The smooth CDF lies below the uniform height CDF after its own
normalization. The inequality comes from convexity of x log x on [1,2]. -/
theorem smoothPrefix_le_chord {U r : ℝ} (hu : 0 ≤ U) (hr : r ∈ Icc (0:ℝ) 1) :
    smoothPrefix U r ≤ r*smoothPrefix U 1 := by
  have h := Real.convexOn_mul_log.2 (show (1:ℝ) ∈ Ici 0 by norm_num)
    (show (2:ℝ) ∈ Ici 0 by norm_num) (sub_nonneg.mpr hr.2) hr.1 (show 1-r+r=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at h
  rw [show (1-r)*1+r*2 = 1+r by ring] at h
  have hp : 0 ≤ U/(2*Real.pi) := div_nonneg hu (by positivity)
  unfold smoothPrefix
  rw [show (1:ℝ)+1=2 by norm_num]
  nlinarith [mul_le_mul_of_nonneg_left h hp]

/-- A source observation at relative height r has cumulative rank at most
r + O(1/U), including all ties at that ordinate. -/
theorem eventually_height_rank_upper :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℝ in atTop, ∀ r ∈ Icc (0:ℝ) 1,
      (Ncount U (U*(1+r)) : ℝ)/mass U ≤ r + A/U := by
  obtain ⟨J,hJ,hpref⟩ := uniform_height_prefix
  obtain ⟨c,C,hc,hC,hm⟩ := dyadic_mass_bounds
  refine ⟨2*J/c,by positivity,?_⟩
  filter_upwards [hpref,hm,eventually_gt_atTop (1:ℝ)] with U hP hM hU r hr
  have hpos : 0 < U := by linarith
  have hlog := Real.log_pos hU
  have hmass : 0 < mass U := lt_of_lt_of_le (by positivity) hM.1
  have h1 := hP 1 (by norm_num)
  have h1' : |mass U-smoothPrefix U 1| ≤ J*Real.log U := by
    simpa only [mass,show (1:ℝ)+1=2 by norm_num,mul_comm U (2:ℝ)] using h1
  have hch := smoothPrefix_le_chord hpos.le hr
  have hsum : (Ncount U (U*(1+r)):ℝ) ≤ r*mass U + 2*J*Real.log U := by
    have hleft := (abs_le.mp (hP r hr)).2
    have hright := (abs_le.mp h1').1
    nlinarith [mul_le_mul_of_nonneg_left (show smoothPrefix U 1 ≤ mass U+J*Real.log U by linarith)
      hr.1,mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hJ hlog.le)]
  apply (div_le_iff₀ hmass).2
  apply hsum.trans
  rw [add_mul]
  have he : (2*J/c/U)*(c*U*Real.log U) = 2*J*Real.log U := by field_simp
  linarith [mul_le_mul_of_nonneg_left hM.1 (show 0 ≤ 2*J/c/U by positivity)]

/-- Suffices to construct actual couplings at all large real heights.
Only upward height displacement and angular distance enter the bound. -/
theorem metricJointLaw_of_small_couplings (d : ℕ)
    (h : ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
      ∃ π : Measure (Space (Finset.range d) × Space (Finset.range d)),
        π.map Prod.fst = scaleLaw _ a U ∧ π.map Prod.snd = nu _ ∧
        Real.log U * (∫ xy, upwardAngular (Finset.range d) xy.1 xy.2 ∂π) < ε) :
    MetricJointLaw d := by
  apply (metricJointLaw_iff_excess d).2
  filter_upwards [h] with a ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha ε hε,eventually_gt_atTop (1:ℝ)] with U hU hu
  obtain ⟨π,h₁,h₂,hcost⟩ := hU
  have hm : (∫ xy, upwardAngular (Finset.range d) xy.1 xy.2 ∂π) ∈
      excessCosts (Finset.range d) a U := ⟨π,h₁,h₂,rfl⟩
  have hlb : 0 ∈ lowerBounds (excessCosts (Finset.range d) a U) := by
    rintro _ ⟨τ,_,_,rfl⟩
    exact integral_nonneg (fun xy => by unfold upwardAngular; positivity)
  have hpos := le_csInf ⟨_,hm⟩ hlb
  have hlog := Real.log_pos hu
  rw [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hlog.le hpos)]
  exact (mul_le_mul_of_nonneg_left (csInf_le ⟨0,hlb⟩ hm) hlog.le).trans_lt hcost

/-- Both signs of the character have the same real coefficient. -/
theorem dyadic_mode_limit_of_ne {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun U : ℝ => (ordinateSum (2*U) u - ordinateSum U u) / (U : ℂ))
      atTop (𝓝 (modeBias |u| : ℂ)) := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hp : 0 < -u := neg_pos.mpr hneg
    have h := (dyadic_mode_limit hp).star
    rw [abs_of_neg hneg]
    simpa [ordinateSum_neg] using h
  · simpa [abs_of_pos hpos] using dyadic_mode_limit hpos

/-- The sharp height coefficient is a lower bound uniformly over all finite
sets of coordinates and all real scale vectors. -/
theorem eventually_transport_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ (P : Finset ℕ) (a : P → ℝ),
      3/4 - Real.log 2 - ε < Real.log U *
        (transportOne P (scaleLaw P a U) (nu P) - horizontalMean U) := by
  obtain ⟨c,C,hc,hC,hm⟩ := dyadic_mass_bounds
  have hl := heightMean_limit.eventually (Ioi_mem_nhds
    (show 3/4 - Real.log 2 - ε < 3/4 - Real.log 2 by linarith))
  filter_upwards [hm,hl,eventually_gt_atTop (1 : ℝ)] with U hM hH hu P a
  have hlog := Real.log_pos hu
  have hn : 0 < Ncount U (2*U) := by
    have hpos : 0 < mass U := lt_of_lt_of_le (by positivity) hM.1
    unfold mass at hpos
    exact_mod_cast hpos
  letI := scaleLaw_probability P a hn
  have hn' : (excessCosts P a U).Nonempty := by
    let π := (scaleLaw P a U).prod (nu P)
    exact ⟨_,π,by simp [π],by simp [π],rfl⟩
  have hz : 0 ≤ sInf (excessCosts P a U) := by
    apply le_csInf hn'
    rintro _ ⟨π,_,_,rfl⟩
    exact integral_nonneg (fun xy => by unfold upwardAngular; positivity)
  rw [transport_exact P a hn]
  change 3/4 - Real.log 2 - ε < Real.log U * (heightMean U-1/2) at hH
  linarith [mul_nonneg hlog.le hz]

end RiemannResearch.Analysis.ActualDyadicJointLaws
