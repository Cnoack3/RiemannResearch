import RiemannResearch.RH.BurnolVolterra
import RiemannResearch.RH.BurnolZeroProductConvergence
import RiemannResearch.Analysis.DecreasingProjectionLimit
import RiemannResearch.Analysis.NestedProjectionEnergy
import RiemannResearch.Analysis.InnerMultiplierProjection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Volterra factors on the completed half-line Hilbert space

The projection of the unit Laplace kernel onto a nested intersection of Volterra ranges
has squared norm equal to the full multiplicity-weighted zero product. Identifying this
intersection with the logarithmic image of the Nyman space remains open.

Source: J.-F. Burnol, Theorem 1.2 and Lemma 2.4
(https://arxiv.org/abs/math/9910055).
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal
namespace RiemannResearch.RH.Burnol.Volterra
set_option backward.isDefEq.respectTransparency false

abbrev halfLineMeasure : Measure ℝ := volume.restrict (Ioi 0)
abbrev HalfLine := Lp ℂ 2 halfLineMeasure

def core : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Continuous f ∧ MemLp f 2 halfLineMeasure}
  zero_mem' := ⟨continuous_zero, MemLp.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf => ⟨continuous_const.smul hf.1, hf.2.const_smul c⟩

def coreMap : core →ₗ[ℂ] HalfLine where
  toFun f := f.property.2.toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem core_dense : DenseRange coreMap := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨g, hg, hmem⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε.ne'
  let x : core := ⟨g, g.continuous, hmem⟩
  refine ⟨coreMap x, ⟨x, rfl⟩, ?_⟩
  change hmem.toLp _ ∈ Metric.closedEBall f ε
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

private theorem core_energy (f : core) :
    Tendsto (fun R => ∫ t in 0..R, ‖f.val t‖ ^ 2) atTop (𝓝 (‖coreMap f‖ ^ 2)) := by
  have hi := (memLp_two_iff_integrable_sq_norm f.property.2.1).mp f.property.2
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hn : ‖coreMap f‖ ^ 2 = ∫ t, ‖coreMap f t‖ ^ 2 ∂halfLineMeasure := by
    have hp := L2.inner_def (𝕜 := ℂ) (coreMap f) (coreMap f)
    simp only [inner_self_eq_norm_sq_to_K] at hp
    norm_cast at hp
  rw [hn]
  have eq := f.property.2.coeFn_toLp
  have hi' : (∫ t, ‖coreMap f t‖ ^ 2 ∂halfLineMeasure) =
      ∫ t, ‖f.val t‖ ^ 2 ∂halfLineMeasure := by
    apply integral_congr_ae
    filter_upwards [eq] with t ht using congrArg (fun z : ℂ => ‖z‖ ^ 2) ht
  rw [hi']
  exact h

private theorem continuous_memLp_of_energy {f : ℝ → ℂ} (hf : Continuous f) {E : ℝ}
    (h : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E)) : MemLp f 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto E 0
    (fun R : ℝ => ((hf.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id
  simpa only [id_eq, Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using h

private theorem factor_add_fun (a : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    factor a (f+g) = factor a f + factor a g := by
  funext t
  have h (y : ℝ → ℂ) (hy : Continuous y) :
      IntervalIntegrable (fun u : ℝ => Complex.exp (conj a * u) * y u) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [factor, state, Pi.add_apply, mul_add, intervalIntegral.integral_add (h f hf) (h g hg)]
  ring

private theorem factor_smul_fun (a c : ℂ) (f : ℝ → ℂ) :
    factor a (c • f) = c • factor a f := by
  funext t
  simp only [factor, state, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (Complex.exp (conj a * _)) c]
  rw [intervalIntegral.integral_const_mul]
  ring

def coreFactor (a : ℂ) (ha : 0 < a.re) : core →ₗ[ℂ] core where
  toFun f := ⟨factor a f.val, factor_continuous a f.property.1,
    continuous_memLp_of_energy (factor_continuous a f.property.1)
      (factor_energy_tendsto a ha f.property.1 (core_energy f))⟩
  map_add' f g := Subtype.ext (factor_add_fun a f.property.1 g.property.1)
  map_smul' c f := Subtype.ext (factor_smul_fun a c f.val)

private theorem coreFactor_norm (a : ℂ) (ha : 0 < a.re) (f : core) :
    ‖coreMap (coreFactor a ha f)‖ = ‖coreMap f‖ := by
  have h := tendsto_nhds_unique (core_energy (coreFactor a ha f))
    (factor_energy_tendsto a ha f.property.1 (core_energy f))
  nlinarith [norm_nonneg (coreMap (coreFactor a ha f)), norm_nonneg (coreMap f)]

private def extendedFactor (a : ℂ) (ha : 0 < a.re) : HalfLine →L[ℂ] HalfLine :=
  (coreMap.comp (coreFactor a ha)).extendOfNorm coreMap

private theorem extendedFactor_core (a : ℂ) (ha : 0 < a.re) (f : core) :
    extendedFactor a ha (coreMap f) = coreMap (coreFactor a ha f) := by
  apply LinearMap.extendOfNorm_eq core_dense
  refine ⟨1, fun x => ?_⟩
  simp [coreFactor_norm]

/-- The causal factor as an isometry on the entire half-line L² space. -/
def halfLineFactor (a : ℂ) (ha : 0 < a.re) : HalfLine →ₗᵢ[ℂ] HalfLine :=
  { (extendedFactor a ha).toLinearMap with
    norm_map' := fun x => by
      refine core_dense.induction_on (p := fun y => ‖extendedFactor a ha y‖ = ‖y‖) x
        (isClosed_eq (extendedFactor a ha).continuous.norm continuous_norm) ?_
      intro f
      rw [extendedFactor_core, coreFactor_norm] }

@[simp] theorem halfLineFactor_core (a : ℂ) (ha : 0 < a.re) (f : core) :
    halfLineFactor a ha (coreMap f) = coreMap (coreFactor a ha f) :=
  extendedFactor_core a ha f

private theorem unitInput_cont : Continuous unitInput := by unfold unitInput; fun_prop

def kernelCore : core :=
  ⟨unitInput, unitInput_cont, continuous_memLp_of_energy unitInput_cont
    ((unitInput_cascade [] (by simp)).1)⟩

def kernel : HalfLine := coreMap kernelCore

theorem kernel_norm : ‖kernel‖ = 1 := by
  have h := tendsto_nhds_unique (core_energy kernelCore) ((unitInput_cascade [] (by simp)).1)
  change ‖kernel‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg kernel]

private theorem kernel_eval_core (f : core) :
    Tendsto (fun R => ∫ t in 0..R, unitInput t * f.val t) atTop
      (𝓝 (inner ℂ kernel (coreMap f))) := by
  have he : ∀ᵐ t ∂halfLineMeasure, kernel t = unitInput t := kernelCore.property.2.coeFn_toLp
  have hfg : (fun t => inner ℂ (kernel t) (coreMap f t)) =ᵐ[halfLineMeasure]
      fun t => unitInput t * f.val t := by
    filter_upwards [he, f.property.2.coeFn_toLp] with t ht hg
    rw [ht, show coreMap f t = f.val t from hg]
    change f.val t * conj (Complex.exp ((-(t / 2) : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_exp, Complex.conj_ofReal, mul_comm, Complex.ofReal_exp]
    rfl
  rw [L2.inner_def, integral_congr_ae hfg]
  exact intervalIntegral_tendsto_integral_Ioi 0
    ((L2.integrable_inner (𝕜 := ℂ) kernel (coreMap f)).congr hfg) tendsto_id

def evalFactor (a : ℂ) := ((1/2 : ℂ)-a)/((1/2 : ℂ)+conj a)

private theorem halfLineFactor_eval (a : ℂ) (ha : 0 < a.re) (x : HalfLine) :
    inner ℂ kernel (halfLineFactor a ha x) = evalFactor a * inner ℂ kernel x := by
  refine core_dense.induction_on (p := fun y => inner ℂ kernel (halfLineFactor a ha y) =
    evalFactor a * inner ℂ kernel y) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [halfLineFactor_core]
  have hk (t : ℝ) : Complex.exp (-((1/2 : ℂ)*t)) = unitInput t := by
    unfold unitInput
    congr 1
    push_cast
    ring
  have h := factor_laplace_tendsto a (1/2) ha (by norm_num) f.property.1 (core_energy f)
    (by simpa only [hk] using kernel_eval_core f)
  apply tendsto_nhds_unique (kernel_eval_core (coreFactor a ha f))
  change Tendsto (fun R => ∫ t in 0..R, unitInput t * factor a f.val t) atTop
    (𝓝 ((((1/2 : ℂ)-a)/((1/2 : ℂ)+conj a)) * inner ℂ kernel (coreMap f)))
  simpa only [hk] using h

/-- Right half-plane factors, allowing arbitrary finite lists including repetitions. -/
abbrev RightParameter := {a : ℂ // 0 < a.re}

def productOperator : List RightParameter → HalfLine →ₗᵢ[ℂ] HalfLine
  | [] => LinearIsometry.id
  | a :: l => (halfLineFactor a.val a.property).comp (productOperator l)

def productValue (l : List RightParameter) := (l.map (fun a => evalFactor a.val)).prod

theorem productOperator_eval (l : List RightParameter) (x : HalfLine) :
    inner ℂ kernel (productOperator l x) = productValue l * inner ℂ kernel x := by
  induction l with
  | nil => simp [productOperator, productValue]
  | cons a l ih =>
    change inner ℂ kernel (halfLineFactor a.val a.property (productOperator l x)) = _
    rw [halfLineFactor_eval, ih]
    simp [productValue, mul_assoc]

def productRange (l : List RightParameter) := (productOperator l).toLinearMap.range

instance (l : List RightParameter) : CompleteSpace (productRange l) :=
  (productOperator l).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe

/-- Concrete finite-range projection, including the conjugation of the evaluation phase. -/
theorem productRange_projection (l : List RightParameter) :
    (productRange l).starProjection kernel =
      productOperator l (conj (productValue l) • kernel) := by
  let : CompleteSpace (productOperator l).toLinearMap.range :=
    inferInstanceAs (CompleteSpace (productRange l))
  apply RiemannResearch.Analysis.InnerMultiplierProjection.projection_eq_of_reproducing
  intro x
  rw [productOperator_eval, inner_smul_left]
  simp

theorem productRange_projection_energy (l : List RightParameter) :
    ‖(productRange l).starProjection kernel‖ ^ 2 = ‖productValue l‖ ^ 2 := by
  rw [productRange_projection, (productOperator l).norm_map, norm_smul, kernel_norm]
  simp

/-- The actual zero multiset is used with its analytic multiplicities. -/
def zeroParameter (ρ : RightZero) : RightParameter :=
  ⟨(ρ : ℂ) - 1/2, by
    have h := ρ.property.2
    simp [Complex.sub_re]; linarith⟩

private theorem zeroParameter_norm (ρ : RightZero) :
    ‖evalFactor (zeroParameter ρ).val‖ ^ 2 = factorSq ρ := by
  rw [← factor_sq]
  congr 1
  unfold evalFactor zeroParameter RiemannResearch.RH.Burnol.factor
  simp only [map_sub, map_div₀, map_one, map_ofNat]
  rw [show (1/2 : ℂ) - ((ρ : ℂ)-1/2) = 1-ρ by ring,
    show (1/2 : ℂ) + (conj (ρ : ℂ)-1/2) = conj (ρ : ℂ) by ring]
  simp

private theorem norm_value_replicate (a : RightParameter) (n : ℕ) :
    ‖productValue (List.replicate n a)‖ ^ 2 = (‖evalFactor a.val‖ ^ 2)^n := by
  simp [productValue, norm_pow, ← pow_mul, Nat.mul_comm]

def zeroList (l : List RightZero) : List RightParameter :=
  l.flatMap fun (ρ : RightZero) => List.replicate (Zeta23.zeroMult ρ) (zeroParameter ρ)

private theorem zeroList_energy (l : List RightZero) :
    ‖productValue (zeroList l)‖ ^ 2 = (l.map weightedFactorSq).prod := by
  induction l with
  | nil => simp [zeroList, productValue]
  | cons ρ l ih =>
    change ‖productValue
      (List.replicate (Zeta23.zeroMult ρ) (zeroParameter ρ) ++ zeroList l)‖ ^ 2 =
      weightedFactorSq ρ * (l.map weightedFactorSq).prod
    have hp (u v : List RightParameter) :
        productValue (u++v) = productValue u * productValue v := by
      simp [productValue]
    rw [hp, norm_mul, mul_pow, ih, norm_value_replicate, zeroParameter_norm]
    rfl

/-- Closed ranges for the finite subsets used in the actual Burnol product. -/
def finiteZeroRange (F : Finset RightZero) := productRange (zeroList F.toList)

instance (F : Finset RightZero) : CompleteSpace (finiteZeroRange F) :=
  inferInstanceAs (CompleteSpace (productRange (zeroList F.toList)))

theorem finiteZeroRange_projection_energy (F : Finset RightZero) :
    ‖(finiteZeroRange F).starProjection kernel‖ ^ 2 = finiteProductSq F := by
  change ‖(productRange _).starProjection kernel‖ ^ 2 = _
  rw [productRange_projection_energy, zeroList_energy]
  classical
  simp [finiteProductSq]

theorem finiteZeroRange_projection_energy_tendsto :
    Tendsto (fun F : Finset RightZero => ‖(finiteZeroRange F).starProjection kernel‖ ^ 2)
      atTop (𝓝 productSq) := by
  simpa only [finiteZeroRange_projection_energy] using tendsto_finiteProductSq

/-- Appending a factor on the input side gives a subrange of the old range. -/
theorem productOperator_append_apply (l r : List RightParameter) (x : HalfLine) :
    productOperator (l ++ r) x = productOperator l (productOperator r x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change halfLineFactor a.val a.property (productOperator (l ++ r) x) =
      halfLineFactor a.val a.property (productOperator l (productOperator r x))
    rw [ih]

open scoped Classical in
def zeroPrefix (F : ℕ → Finset RightZero) : ℕ → List RightParameter
  | 0 => zeroList (F 0).toList
  | n+1 => zeroPrefix F n ++ zeroList ((F (n+1) \ F n).toList)

def prefixRange (F : ℕ → Finset RightZero) (n : ℕ) := productRange (zeroPrefix F n)

instance (F : ℕ → Finset RightZero) (n : ℕ) : CompleteSpace (prefixRange F n) :=
  inferInstanceAs (CompleteSpace (productRange (zeroPrefix F n)))

private theorem prefixRange_antitone (F : ℕ → Finset RightZero) : Antitone (prefixRange F) := by
  apply antitone_nat_of_succ_le
  intro n y hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨_, (productOperator_append_apply _ _ x).symm⟩

private theorem zeroPrefix_energy {F : ℕ → Finset RightZero} (hF : Monotone F) (n : ℕ) :
    ‖productValue (zeroPrefix F n)‖ ^ 2 = finiteProductSq (F n) := by
  classical
  have h (G : Finset RightZero) : ‖productValue (zeroList G.toList)‖ ^ 2 = finiteProductSq G := by
    rw [zeroList_energy]
    simp [finiteProductSq]
  induction n with
  | zero => exact h _
  | succ n ih =>
    have hp (u v : List RightParameter) :
        productValue (u ++ v) = productValue u * productValue v := by
      simp [productValue]
    rw [zeroPrefix, hp, norm_mul, mul_pow, ih, h, mul_comm]
    exact Finset.prod_sdiff (f := weightedFactorSq) (hF (Nat.le_succ n))

/-- The range cut out by a nested sequence of finite zero-factor cascades. -/
def intersectionRange (F : ℕ → Finset RightZero) := ⨅ n, prefixRange F n

instance (F : ℕ → Finset RightZero) : CompleteSpace (intersectionRange F) := by
  have hc : IsClosed ((intersectionRange F : Submodule ℂ HalfLine) : Set HalfLine) := by
    change IsClosed (↑(⨅ n, prefixRange F n) : Set HalfLine)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n =>
      (productOperator (zeroPrefix F n)).isometry.isClosedEmbedding.isClosed_range
  exact hc.completeSpace_coe

theorem prefixProjection_tendsto (F : ℕ → Finset RightZero) :
    Tendsto (fun n => (prefixRange F n).starProjection kernel) atTop
      (𝓝 ((intersectionRange F).starProjection kernel)) := by
  let : CompleteSpace ↥(⨅ n, prefixRange F n : Submodule ℂ HalfLine) :=
    inferInstanceAs (CompleteSpace (intersectionRange F))
  exact RiemannResearch.Analysis.DecreasingProjectionLimit.starProjection_tendsto_iInf
    (prefixRange F) (prefixRange_antitone F) kernel

/-- The genuine projection on the intersection of an exhaustive tower of Volterra ranges. -/
theorem intersectionRange_projection_energy {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    ‖(intersectionRange F).starProjection kernel‖ ^ 2 = productSq := by
  have h (n : ℕ) : ‖(prefixRange F n).starProjection kernel‖ ^ 2 = finiteProductSq (F n) :=
    (productRange_projection_energy _).trans (zeroPrefix_energy hF n)
  apply tendsto_nhds_unique ((prefixProjection_tendsto F).norm.pow 2)
  simpa only [h, Function.comp_def] using tendsto_finiteProductSq.comp hex

/-- Exact squared Hilbert error after the zeros in the nth cutoff. -/
theorem prefixProjection_error {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) (n : ℕ) :
    ‖(prefixRange F n).starProjection kernel - (intersectionRange F).starProjection kernel‖ ^ 2 =
      finiteProductSq (F n) - productSq := by
  have hle : intersectionRange F ≤ prefixRange F n := iInf_le _ n
  have h := RiemannResearch.Analysis.NestedProjectionEnergy.captured_energy_eq_add_gap hle kernel
  have hp : ‖(prefixRange F n).starProjection kernel‖ ^ 2 = finiteProductSq (F n) :=
    (productRange_projection_energy _).trans (zeroPrefix_energy hF n)
  rw [hp, intersectionRange_projection_energy hF hex] at h
  linarith

theorem exists_exhaustive_zero_tower :
    ∃ F : ℕ → Finset RightZero, Monotone F ∧ Tendsto F atTop atTop := by
  let : Countable RightZero := by
    have hs : Function.support (fun ρ : RightZero => 1 - weightedFactorSq ρ) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ρ
      exact (sub_pos.mpr (weightedFactorSq_lt_one ρ)).ne'
    exact Set.countable_univ_iff.mp (hs ▸ summable_weightedFactorSq_defect.countable_support)
  exact exists_seq_monotone_tendsto_atTop_atTop _

/--
info: 'RiemannResearch.RH.Burnol.Volterra.halfLineFactor_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms halfLineFactor_core

/--
info: 'RiemannResearch.RH.Burnol.Volterra.productRange_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms productRange_projection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.finiteZeroRange_projection_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteZeroRange_projection_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.prefixProjection_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prefixProjection_tendsto

/--
info: 'RiemannResearch.RH.Burnol.Volterra.intersectionRange_projection_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intersectionRange_projection_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.prefixProjection_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prefixProjection_error

/--
info: 'RiemannResearch.RH.Burnol.Volterra.exists_exhaustive_zero_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exhaustive_zero_tower

end RiemannResearch.RH.Burnol.Volterra
