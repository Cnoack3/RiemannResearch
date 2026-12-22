import RiemannResearch.Analysis.PrimePalmTwoRanks
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SignedCoveragePalmLaw
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.SinePalmDilationModel
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.MontgomeryCauchyGram
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the first gap from calibrated prime minors

The width can run through any set of squared widths 1+t accumulating from
above at 1. The resolvent identity recovers all moments on a compact
interval. This is an inversion theorem, not a prime comparison hypothesis.
Source: the user's scale question and PRIME_PALM_DEFICIT.md, sections 12–13.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimePareto

def transform (a x : ℝ) : ℝ := x^2 / (a^2 + x^2)

def reading (μ : ProbabilityMeasure ℝ) (a : ℝ) : ℝ :=
  ∫ x, transform a x ∂μ

/-- b is the nonzero log ratio of the two selected primes. -/
def phaseLoss (b a d : ℝ) : ℝ :=
  (∫ x : ℝ, (Real.exp (-2*|x|) : ℂ) *
    (1 - ZeroOrdinate.phase (2*x/(a*b)) (d*b))).re

theorem phaseLoss_eq {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) (d : ℝ) :
    phaseLoss b a d = transform a d := by
  rw [phaseLoss, DyadicVoid.TwoRanks.calibrated_minor hb ha, Complex.ofReal_re]
  rfl

/-- Both the log ratio and the conversion from physical to unfolded units
cancel identically, before taking a mean. -/
theorem rescale {b a L : ℝ} (hb : b ≠ 0) (ha : 0 < a) (hL : 0 < L) (d : ℝ) :
    phaseLoss b (a/L) d = transform a (L*d) := by
  rw [phaseLoss_eq hb (div_pos ha hL), transform, transform]
  have hz : 0 < a^2 + (L*d)^2 := by positivity
  have hw : 0 < (a/L)^2 + d^2 := by positivity
  rw [div_eq_div_iff hw.ne' hz.ne']
  field_simp

theorem reading_limit {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : Tendsto P atTop (𝓝 Q)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => reading (P T) a) atTop (𝓝 (reading Q a)) := by
  have h₀ (x : ℝ) : 0 ≤ transform a x := by unfold transform; positivity
  have h₁ (x : ℝ) : transform a x ≤ 1 :=
    (div_le_one (by positivity : 0 < a^2 + x^2)).mpr (by nlinarith)
  have hc : Continuous (transform a) := by
    unfold transform
    fun_prop (disch := intros; positivity)
  let f := BoundedContinuousFunction.mkOfBound (⟨_,hc⟩ : C(ℝ,ℝ)) 1 (by
    intro x y
    change |transform a x - transform a y| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [h₀ x, h₀ y, h₁ x, h₁ y])
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

def resolvent (t x : ℝ) : ℝ := 1 / (1 + x^2 + t)

def coord (x : ℝ) := resolvent 0 x

private theorem res_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 < resolvent t x ∧ resolvent t x ≤ 1 := by
  unfold resolvent
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

@[fun_prop] theorem coord_cont : Continuous coord := by
  unfold coord resolvent
  fun_prop (disch := intros; positivity)

def mixed (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :=
  ∫ x, coord x ^ n * resolvent t x ∂μ

private theorem mixed_int (μ : ProbabilityMeasure ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ => coord x ^ n * resolvent t x) (μ : Measure ℝ) := by
  have hr : Continuous (resolvent t) := by
    unfold resolvent
    fun_prop (disch := intros; positivity)
  refine (integrable_const (1 : ℝ)).mono'
    ((coord_cont.pow n).mul hr).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hc : 0 < coord x ∧ coord x ≤ 1 := res_bounds le_rfl x
  have hd := res_bounds ht x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hc.1.le _) hd.1.le)]
  exact mul_le_one₀ (pow_le_one₀ hc.1.le hc.2) hd.1.le hd.2

theorem read_mixed (μ : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reading μ (Real.sqrt (1+t)) = 1 - (1+t) * mixed μ 0 t := by
  have hr : Integrable (resolvent t) (μ : Measure ℝ) := by
    simpa using mixed_int μ 0 ht
  have he (x : ℝ) : transform (Real.sqrt (1+t)) x = 1 - (1+t)*resolvent t x := by
    unfold transform resolvent
    rw [Real.sq_sqrt (by positivity), show 1+t+x^2 = 1+x^2+t by ring]
    field_simp
    ring
  unfold reading mixed
  simp only [he, pow_zero, one_mul, integral_sub (integrable_const (1:ℝ)) (hr.const_mul (1+t)),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- A divided difference, including its exact scale factor. -/
theorem mixed_step (μ : ProbabilityMeasure ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mixed μ n 0 - mixed μ n t = t * mixed μ (n+1) t := by
  unfold mixed
  rw [← integral_sub (mixed_int μ n le_rfl) (mixed_int μ n ht), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pow_succ, ← mul_sub]
  have hh : resolvent 0 x - resolvent t x = t * coord x * resolvent t x := by
    unfold coord resolvent
    field_simp
    ring
  rw [hh]
  ring

theorem mixed_bound (μ : ProbabilityMeasure ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |mixed μ n 0 - mixed μ n t| ≤ t := by
  have hm : |mixed μ (n+1) t| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    unfold mixed
    have hb : ∀ᵐ x ∂(μ : Measure ℝ), ‖coord x ^ (n+1) * resolvent t x‖ ≤ 1 := by
      filter_upwards with x
      have hu : 0 < coord x ∧ coord x ≤ 1 := res_bounds le_rfl x
      have hv := res_bounds ht x
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) hv.1.le)]
      exact mul_le_one₀ (pow_le_one₀ hu.1.le hu.2) hv.1.le hv.2
    simpa using norm_integral_le_of_norm_le_const hb
  rw [mixed_step μ n ht, abs_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht hm

variable {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ} {S : Set ℝ}

def Accumulates (S : Set ℝ) := ∀ ε : ℝ, 0 < ε → ∃ t ∈ S, 0 < t ∧ t < ε

def Matches (P : ℝ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ) (S : Set ℝ) :=
  ∀ t ∈ S, 0 < t → Tendsto (fun T => reading (P T) (Real.sqrt (1+t)))
    atTop (𝓝 (reading Q (Real.sqrt (1+t))))

private theorem limit_zero (hS : Accumulates S) (n : ℕ)
    (h : ∀ t ∈ S, 0 < t → Tendsto (fun T => mixed (P T) n t) atTop (𝓝 (mixed Q n t))) :
    Tendsto (fun T => mixed (P T) n 0) atTop (𝓝 (mixed Q n 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨t,hs,ht,hε⟩ := hS (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h t hs ht) (ε/3) (by positivity)] with T hT
  rw [Real.dist_eq] at hT ⊢
  have h₁ := abs_le.mp (mixed_bound (P T) n ht.le)
  have h₂ := abs_le.mp (mixed_bound Q n ht.le)
  rw [abs_lt] at hT ⊢
  constructor <;> linarith

theorem moments (hS : Accumulates S) (h : Matches P Q S) (n : ℕ) :
    Tendsto (fun T => ∫ x, coord x ^ n ∂(P T)) atTop (𝓝 (∫ x, coord x ^ n ∂Q)) := by
  have hm (k : ℕ) : ∀ t ∈ S, 0 < t →
      Tendsto (fun T => mixed (P T) k t) atTop (𝓝 (mixed Q k t)) := by
    induction k with
    | zero =>
      intro t hs ht
      have he (μ : ProbabilityMeasure ℝ) :
          (1 - reading μ (Real.sqrt (1+t))) / (1+t) = mixed μ 0 t := by
        rw [read_mixed μ ht.le, sub_sub_cancel]
        field_simp
      simpa only [he] using ((h t hs ht).const_sub 1).div_const (1+t)
    | succ k ih =>
      intro t hs ht
      have he (μ : ProbabilityMeasure ℝ) :
          (mixed μ k 0 - mixed μ k t) / t = mixed μ (k+1) t := by
        rw [mixed_step μ k ht.le]
        field_simp
      simpa only [he, Pi.sub_apply] using
        ((limit_zero hS k ih).sub (ih t hs ht)).div_const t
  cases n with
  | zero => simp
  | succ n =>
    simpa only [mixed, pow_succ, coord] using limit_zero hS n (hm n)

def packed (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  μ.map coord_cont.measurable.aemeasurable

private theorem poly_int (μ : ProbabilityMeasure ℝ) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval (coord x)) (μ : Measure ℝ) := by
  have hc : Continuous (fun y => p.eval y) := p.continuous
  obtain ⟨C,hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' (hc.comp coord_cont).aestronglyMeasurable
    (ae_of_all _ fun x => hC _ ⟨(res_bounds le_rfl x).1.le, (res_bounds le_rfl x).2⟩)

theorem packed_limit (hS : Accumulates S) (h : Matches P Q S) :
    Tendsto (fun T => packed (P T)) atTop (𝓝 (packed Q)) := by
  have hp (p : Polynomial ℝ) :
      Tendsto (fun T => ∫ x, p.eval (coord x) ∂(P T)) atTop (𝓝 (∫ x, p.eval (coord x) ∂Q)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, integral_add (poly_int _ p) (poly_int _ q)]
      exact hp.add hq
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul]
      exact (moments hS h n).const_mul a
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε/3) (by positivity)
  have hb (μ : ProbabilityMeasure ℝ) :
      |(∫ x, p.eval (coord x) ∂μ) - ∫ x, f x ∂(packed μ)| ≤ ε/3 := by
    rw [packed, ProbabilityMeasure.toMeasure_map,
      integral_map coord_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have hf : Integrable (fun x => f (coord x)) (μ : Measure ℝ) :=
      (integrable_const ‖f‖).mono' (f.continuous.comp coord_cont).aestronglyMeasurable
        (ae_of_all _ fun x => f.norm_coe_le_norm (coord x))
    rw [← integral_sub (poly_int μ p) hf, ← Real.norm_eq_abs]
    have hn : ∀ᵐ x ∂(μ : Measure ℝ), ‖p.eval (coord x) - f (coord x)‖ ≤ ε/3 :=
      ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (hp' _ ⟨(res_bounds le_rfl x).1.le,(res_bounds le_rfl x).2⟩).le
    simpa using norm_integral_le_of_norm_le_const hn
  filter_upwards [Metric.tendsto_nhds.mp (hp p) (ε/3) (by positivity)] with T ht
  rw [Real.dist_eq, abs_lt] at ht ⊢
  constructor <;> linarith only [ht, abs_le.mp (hb (P T)), abs_le.mp (hb Q)]

theorem law (hS : Accumulates S) (h : Matches P Q S)
    (hp : ∀ᶠ T in atTop, ∀ᵐ x ∂(P T : Measure ℝ), 0 ≤ x)
    (hq : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x) :
    Tendsto P atTop (𝓝 Q) := by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let V := {z : ℝ | 0 < z ∧ Real.sqrt (1/z - 1) ∈ G}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change 0 < z ∧ Real.sqrt (1/z - 1) ∈ G at hz
    have hc : ContinuousAt (fun u : ℝ => Real.sqrt (1/u - 1)) z :=
      ((continuousAt_const.div continuousAt_id hz.1.ne').sub continuousAt_const).sqrt
    exact inter_mem (Ioi_mem_nhds hz.1) (hc.preimage_mem_nhds (hG.mem_nhds hz.2))
  have he (μ : ProbabilityMeasure ℝ) (hm : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
      (packed μ : Measure ℝ) V = (μ : Measure ℝ) G := by
    rw [packed, ProbabilityMeasure.toMeasure_map, Measure.map_apply coord_cont.measurable ho.measurableSet]
    apply measure_congr
    filter_upwards [hm] with x hx
    have hy : 1 / coord x - 1 = x^2 := by
      simp [coord, resolvent]
    apply propext
    change (0 < coord x ∧ Real.sqrt (1 / coord x - 1) ∈ G) ↔ x ∈ G
    rw [hy, Real.sqrt_sq hx, and_iff_right (show 0 < coord x from (res_bounds le_rfl x).1)]
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (packed_limit hS h) ho
  rw [he Q hq] at hl
  exact hl.trans_eq (Filter.liminf_congr (hp.mono fun T ht => he (P T) ht))

open DyadicFirstGapContour SinePalmGapBlockSieve SignedCoverageRanks Zeta23

/-- At physical log frequency ratio b and conversion factor L, the
physical width is a/L. The gaps in dyadicLaw are already unfolded. -/
def primeMean (b L a : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x, phaseLoss b (a/L) (x/L) ∂μ

theorem primeMean_eq {b a L : ℝ} (hb : b ≠ 0) (ha : 0 < a) (hL : 0 < L)
    (μ : ProbabilityMeasure ℝ) : primeMean b L a μ = reading μ a := by
  unfold primeMean reading
  simp_rw [rescale hb ha hL, show ∀ x : ℝ, L * (x/L) = x from fun x => by field_simp]

theorem dyadic_iff (hS : Accumulates S) :
    Matches dyadicLaw sineFirstGapLaw S ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  constructor
  · intro h
    apply law hS h
    · filter_upwards [eventually_gt_atTop (1:ℝ), DyadicVoid.eventually_pos] with T ht hn
      rw [dyadic_uniform]
      refine ParetoGap.uniform_support (P := fun y : ℝ => 0 ≤ y) hn _ (fun j => ?_) measurableSet_Ici
      exact (le_max_right _ _).trans_eq (gap_pos_part ht (Ncount 0 T + j))
    · apply ae_iff.mpr
      exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) sineFirstGapLaw_Iic_zero
  · intro h t _ ht
    exact reading_limit h (by positivity)

theorem calibrated_iff (hS : Accumulates S) (b L : ℝ → ℝ)
    (hb : ∀ᶠ T in atTop, b T ≠ 0) (hL : ∀ᶠ T in atTop, 0 < L T) :
    (∀ t ∈ S, 0 < t → Tendsto (fun T =>
      primeMean (b T) (L T) (Real.sqrt (1+t)) (dyadicLaw T))
      atTop (𝓝 (reading sineFirstGapLaw (Real.sqrt (1+t))))) ↔
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [← dyadic_iff hS]
  have he (t : ℝ) (ht : 0 < t) :
      (fun T => primeMean (b T) (L T) (Real.sqrt (1+t)) (dyadicLaw T)) =ᶠ[atTop]
      (fun T => reading (dyadicLaw T) (Real.sqrt (1+t))) := by
    filter_upwards [hb,hL] with T ht' hT
    exact primeMean_eq ht' (by positivity) hT _
  exact ⟨fun h t hs ht => (h t hs ht).congr' (he t ht),
    fun h t hs ht => (h t hs ht).congr' (he t ht).symm⟩

theorem all_widths_iff :
    (∀ a : ℝ, 0 < a → Tendsto (fun T => reading (dyadicLaw T) a)
      atTop (𝓝 (reading sineFirstGapLaw a))) ↔
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  have hs : Accumulates Set.univ :=
    fun ε he => ⟨ε/2, trivial, half_pos he, half_lt_self he⟩
  exact ⟨fun h => (dyadic_iff hs).mp fun t _ ht => h _ (by positivity),
    fun h _ ha => reading_limit h ha⟩

open Lean in
run_cmd do
  for decl in [``rescale, ``moments, ``packed_limit, ``law, ``calibrated_iff, ``all_widths_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimePareto
