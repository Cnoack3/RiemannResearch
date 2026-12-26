import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# From a one-sided curvature bound to Laplace convergence

Source: user-provided argument, *Zeta ordinates and Pareto Fredholm determinants*,
equations (7), (15), (17)--(18), (20)--(22). The lower bound is a separate arithmetic
obligation. Here all limiting mass and comparison conditions are explicit.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace RiemannResearch.Analysis.TwoScaleCurvature

variable {ι Ω : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [MeasurableSpace Ω] {μ : Measure Ω}

theorem mass_comparison {F : ι → Ω → ℝ} {G : Ω → ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hg : Integrable G μ)
    (hp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x) (hq : ∀ᵐ x ∂μ, 0 ≤ G x)
    (hm : Tendsto (fun n => ∫ x, F n x ∂μ) l (𝓝 (∫ x, G x ∂μ)))
    (hl : ∀ᵐ x ∂μ, ∀ c : ℝ, c < G x → ∀ᶠ n in l, c ≤ F n x) :
    Tendsto (fun n => ∫ x, |F n x - G x| ∂μ) l (𝓝 0) := by
  let d (n : ι) (x : Ω) := max (G x - F n x) 0
  have hd (n : ι) : Integrable (d n) μ :=
    (hg.sub (hi n)).pos_part
  have hlim : Tendsto (fun n => ∫ x, d n x ∂μ) l (𝓝 0) := by
    have h0 : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) l (𝓝 0) := by
      filter_upwards [hl] with x hx
      refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
        hb.trans_le (le_max_right _ _), fun b hb => ?_⟩
      filter_upwards [hx (G x - b/2) (by linarith)] with n hn
      exact max_lt (by linarith) hb
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun n => (hd n).aestronglyMeasurable) ?_ hg h0
    refine Eventually.of_forall fun n => ?_
    filter_upwards [hp n, hq] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d n x from le_max_right _ _)]
    exact max_le (sub_le_self _ hx) hy
  have eq (n : ι) :
      (∫ x, |F n x - G x| ∂μ) = (∫ x, F n x ∂μ) - (∫ x, G x ∂μ) + 2 * ∫ x, d n x ∂μ := by
    rw [← integral_sub (hi n) hg, ← integral_const_mul,
      ← integral_add (f := fun x => F n x - G x) ((hi n).sub hg) ((hd n).const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [d]
    rcases le_total (F n x) (G x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  simp_rw [eq]
  simpa using (hm.sub (tendsto_const_nhds (x := ∫ x, G x ∂μ))).add
    (hlim.const_mul 2)

/-- Curvature at a fixed, nonnegative value. -/
def kernel (v s : ℝ) : ℝ := v ^ 2 * Real.exp (-v * s)

theorem kernel_nonneg (v s : ℝ) : 0 ≤ kernel v s :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem kernel_integrable {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    IntegrableOn (kernel v) (Ioi c) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    unfold IntegrableOn kernel
    simp
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) c).const_mul (v ^ 2)

theorem kernel_tail {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    (∫ s in Ioi c, kernel v s) = v * Real.exp (-v * c) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    simp [kernel]
  · unfold kernel
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos h)]
    field_simp

theorem kernel_payoff {v : ℝ} (hv : 0 ≤ v) :
    (∫ s in Ioi (0 : ℝ), min 1 s * kernel v s) = 1 - Real.exp (-v) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => -(1 + v * t) * Real.exp (-v * t))
      (s * kernel v s) s := by
    unfold kernel
    convert! (((((hasDerivAt_id' s).const_mul v).const_add 1).neg).mul
      (((hasDerivAt_id' s).const_mul (-v)).exp)) using 1
    simp only [Pi.neg_apply]
    ring
  have hleft : (∫ s in Ioc (0 : ℝ) 1, s * kernel v s) =
      -(1 + v * 1) * Real.exp (-v * 1) - -(1 + v * 0) * Real.exp (-v * 0) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (by unfold kernel; exact Continuous.intervalIntegrable (by fun_prop) _ _)
  have heq : (∫ s in Ioi (0 : ℝ), min 1 s * kernel v s) =
      (∫ s in Ioc (0 : ℝ) 1, s * kernel v s) + ∫ s in Ioi 1, kernel v s := by
    have hc : Continuous (fun s : ℝ => min 1 s * kernel v s) := by unfold kernel; fun_prop
    have ht : IntegrableOn (fun s : ℝ => min 1 s * kernel v s) (Ioi 1) := by
      refine (kernel_integrable hv 1).congr_fun ?_ measurableSet_Ioi
      intro s hs
      simp only [min_eq_left (le_of_lt (mem_Ioi.mp hs)), one_mul]
    have dis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union dis measurableSet_Ioi
        (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ht]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [min_eq_right hs.2]
    · exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
        rw [min_eq_left (le_of_lt (mem_Ioi.mp hs)), one_mul]
  rw [heq, hleft, kernel_tail hv]
  simp only [mul_zero, mul_one, Real.exp_zero]
  ring

/-- The law can vary with height. All variables are clipped before integration. -/
def curve (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, kernel (max x 0) s ∂μ

def moment (μ : Measure ℝ) : ℝ := ∫ x, max x 0 ∂μ

def laplace (μ : Measure ℝ) : ℝ := ∫ x, Real.exp (-(max x 0)) ∂μ

local notation "σ" => (volume.restrict (Ioi (0 : ℝ)))

theorem joint {ν : Measure ℝ} (hν : Integrable (fun x : ℝ => max x 0) ν) :
    Integrable (fun p : ℝ × ℝ => kernel (max p.1 0) p.2) (ν.prod σ) := by
  have hc : Continuous (fun p : ℝ × ℝ => kernel (max p.1 0) p.2) := by
    unfold kernel; fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => kernel_integrable (le_max_right x 0) 0, ?_⟩
  refine hν.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _)]
  rw [kernel_tail (le_max_right x 0)]
  simp

theorem curve_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => max x 0) ν) :
    Integrable (curve ν) σ :=
  (joint hν).integral_prod_right

theorem curve_mass {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => max x 0) ν) :
    (∫ s, curve ν s ∂σ) = moment ν := by
  unfold curve moment
  rw [← integral_integral_swap (f := fun x s => kernel (max x 0) s) (joint hν)]
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_tail (le_max_right x 0)]
  simp

def weight (s : ℝ) : ℝ := min 1 s

lemma weight_bound : ∀ᵐ s ∂σ, ‖weight s‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ weight s from le_min zero_le_one (mem_Ioi.mp hs).le)]
  exact min_le_left _ _

lemma weighted {F : ℝ → ℝ} (hi : Integrable F σ) :
    Integrable (fun s => weight s * F s) σ :=
  hi.bdd_mul (show AEStronglyMeasurable weight σ from
    (show Continuous weight by unfold weight; fun_prop).aestronglyMeasurable) weight_bound

theorem curve_laplace {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => max x 0) ν) :
    (∫ s, weight s * curve ν s ∂σ) = 1 - laplace ν := by
  have hj : Integrable (fun p : ℝ × ℝ => weight p.2 * kernel (max p.1 0) p.2) (ν.prod σ) := by
    have hw : ∀ᵐ p : ℝ × ℝ ∂(ν.prod σ), ‖weight p.2‖ ≤ 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := σ)).ae weight_bound
    exact (joint hν).bdd_mul (show AEStronglyMeasurable (fun p : ℝ × ℝ => weight p.2)
      (ν.prod σ) from (show Continuous (fun p : ℝ × ℝ => weight p.2) by
        unfold weight; fun_prop).aestronglyMeasurable) hw
  have hi : Integrable (fun x : ℝ => Real.exp (-(max x 0))) ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  unfold curve laplace
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (f := fun x s => weight s * kernel (max x 0) s) hj]
  simp_rw [weight, kernel_payoff (le_max_right _ _)]
  rw [integral_sub (integrable_const _) hi]
  simp

theorem laplace_gap {ν ρ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Integrable (fun x : ℝ => max x 0) ν) (hρ : Integrable (fun x : ℝ => max x 0) ρ) :
    |laplace ν - laplace ρ| ≤ ∫ s, |curve ν s - curve ρ s| ∂σ := by
  have h := (curve_integrable hν).sub (curve_integrable hρ)
  have e : laplace ρ - laplace ν = ∫ s, weight s * (curve ν s - curve ρ s) ∂σ := by
    simp_rw [mul_sub]
    rw [integral_sub (weighted (curve_integrable hν)) (weighted (curve_integrable hρ)),
      curve_laplace hν, curve_laplace hρ]
    ring
  rw [abs_sub_comm, e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h.abs ?_
  filter_upwards [weight_bound] with s hs
  rw [norm_mul, Real.norm_eq_abs (curve ν s - curve ρ s)]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

/-- The curvature implication of (22) after scaling the test by every s > 0. -/
theorem laplace_of_lower (ν : ι → Measure ℝ) (ρ : Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure ρ]
    (hi : ∀ i, Integrable (fun x : ℝ => max x 0) (ν i))
    (hr : Integrable (fun x : ℝ => max x 0) ρ)
    (hm : Tendsto (fun i => moment (ν i)) l (𝓝 (moment ρ)))
    (hl : ∀ s : ℝ, 0 < s → ∀ c : ℝ, c < curve ρ s → ∀ᶠ i in l, c ≤ curve (ν i) s) :
    Tendsto (fun i => laplace (ν i)) l (𝓝 (laplace ρ)) := by
  have h : Tendsto (fun i => ∫ s, |curve (ν i) s - curve ρ s| ∂σ) l (𝓝 0) := by
    refine mass_comparison (fun i => curve_integrable (hi i)) (curve_integrable hr)
      (fun i => Eventually.of_forall fun s => integral_nonneg fun x => kernel_nonneg _ _)
      (Eventually.of_forall fun s => integral_nonneg fun x => kernel_nonneg _ _) ?_ ?_
    · simp_rw [curve_mass hr, show ∀ i, (∫ s, curve (ν i) s ∂σ) = moment (ν i)
        from fun i => curve_mass (hi i)]
      exact hm
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with s hs
      exact hl s hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hlt
  rw [Real.dist_eq]
  exact (laplace_gap (hi i) hr).trans_lt hlt

/-- Pointwise minorant retaining a quadratic moment. -/
theorem quadratic_minorant {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (b : ℝ) :
    Real.exp (-b) * ((2*a + a*b) * v - a * v^2 - a^2) ≤ kernel v 1 := by
  have ha' := Real.add_one_le_exp ((b - v)/2)
  have h := mul_le_mul_of_nonneg_left ha'
    (show 0 ≤ Real.exp (-b) * (2*a*v) by positivity)
  have he : Real.exp (-b) * (2*a*v) * Real.exp ((b - v)/2) =
      2 * (a * Real.exp (-b/2)) * (v * Real.exp (-v/2)) := by
    calc
      _ = 2*a*v * (Real.exp (-b) * Real.exp ((b-v)/2)) := by ring
      _ = 2*a*v * (Real.exp (-b/2) * Real.exp (-v/2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
      _ = _ := by ring
  rw [he] at h
  have sq (u : ℝ) : Real.exp (-u/2)^2 = Real.exp (-u) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs := sub_nonneg.mpr (show
      2 * (a * Real.exp (-b/2)) * (v * Real.exp (-v/2)) ≤
      (a * Real.exp (-b/2))^2 + (v * Real.exp (-v/2))^2 by
        nlinarith only [sq_nonneg (a * Real.exp (-b/2) - v * Real.exp (-v/2))])
  rw [mul_pow, mul_pow, sq b, sq v] at hs
  unfold kernel
  rw [mul_one]
  linarith only [hs,h]

theorem second_moment_floor {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => max x 0) ν)
    (hs : Integrable (fun x : ℝ => (max x 0) ^ 2) ν) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Real.exp (-b) * ((2*a + a*b) * moment ν - a * (∫ x, (max x 0) ^ 2 ∂ν) - a^2)
      ≤ curve ν 1 := by
  have hk : Integrable (fun x : ℝ => kernel (max x 0) 1) ν := by
    refine hs.mono' (by unfold kernel; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (kernel_nonneg _ _)]
    unfold kernel
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
      (by rw [mul_one]; exact neg_nonpos.mpr (le_max_right _ _)))
  have h := integral_mono
    ((((hi.const_mul (2*a+a*b)).sub (hs.const_mul a)).sub
      (integrable_const (μ := ν) (a^2))).const_mul (Real.exp (-b))) hk
    (fun x => quadratic_minorant ha (le_max_right x 0) b)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub (f := fun x => (2*a + a*b) * max x 0 - a * (max x 0) ^ 2)
      (Integrable.sub (hi.const_mul (2*a+a*b)) (hs.const_mul a)) (integrable_const _),
      integral_sub (hi.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, integral_const] at h
  simpa [curve, moment] using h

/-- The finite comparator can move with the height, as in equation (22).
The assumed lower bound is on the signed difference, tested at every
positive dilation of the observable. -/
theorem laplace_of_scaled_deficit (ν : ι → Measure ℝ) (ρ : Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure ρ]
    (hi : ∀ i, Integrable (fun x : ℝ => max x 0) (ν i))
    (hr : Integrable (fun x : ℝ => max x 0) ρ)
    (hm : Tendsto (fun i => moment (ν i)) l (𝓝 (moment ρ)))
    (d : ι → ℝ → ℝ)
    (hd : ∀ s : ℝ, 0 < s → Tendsto (fun i => d i s) l (𝓝 (s^2 * curve ρ s)))
    (hl : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, -ε ≤ s^2 * curve (ν i) s - d i s) :
    Tendsto (fun i => laplace (ν i)) l (𝓝 (laplace ρ)) := by
  apply laplace_of_lower ν ρ hi hr hm
  intro s hs c hc
  have hsq : 0 < s^2 := sq_pos_of_pos hs
  let ε := s^2 * (curve ρ s - c) / 2
  have hε : 0 < ε := half_pos (mul_pos hsq (sub_pos.mpr hc))
  filter_upwards [hl s hs ε hε,
    (hd s hs).eventually (lt_mem_nhds (sub_lt_self _ hε))] with i h1 h2
  apply le_of_mul_le_mul_left _ hsq
  dsimp [ε] at h1 h2
  linarith only [h1, h2]

/-- A necessary signed correction to the second-order prime diagonal.
Here x is the separation in unfolded coordinates. -/
theorem pair_correction {x : ℝ} (hx : x ≠ 0) :
    1 - Real.sinc (Real.pi*x)^2 - (1 - 1/(2*Real.pi^2*x^2)) =
      Real.cos (2*Real.pi*x) / (2*Real.pi^2*x^2) := by
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx),
    mul_assoc 2 Real.pi x, Real.cos_two_mul_eq_one_sub]
  have hp := Real.pi_ne_zero
  field_simp
  ring

/-- Two-scale smoothing, equation (15), for a finite list of labels.
The ordinates need not be distinct. The variable z is already in ordinary units. -/
theorem smoothing {κ f : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    {α : Type*} (A : Finset α) (z : α → ℝ)
    (hi : ∀ j ∈ A, Integrable (fun x => f x * κ (z j - x))) :
    (∑ j ∈ A, ∫ x, f x * κ (z j - x)) =
    D * ∫ x, f x * ∑ j ∈ A, (D⁻¹ * κ ((D * z j - D * x) / D)) := by
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, mul_div_cancel_left₀ _ hD.ne']
  field_simp

/-- A bound on the Laplace error with no exponential moment assumption. -/
lemma clipped_exp_gap (x y : ℝ) :
    |Real.exp (-(max x 0)) - Real.exp (-(max y 0))| ≤ |x-y| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Real.exp (-a) - Real.exp (-b) ≤ b-a := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a-b) = -b by ring] at ht
    have hu := mul_le_of_le_one_right (sub_nonneg.mpr hab)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith
  have one (a b : ℝ) :
      Real.exp (-(max a 0)) - Real.exp (-(max b 0)) ≤ |a-b| := by
    rcases le_total (max a 0) (max b 0) with h | h
    · refine (aux _ _ (le_max_right _ _) h).trans ?_
      rcases le_total b 0 with h' | h'
      · rw [max_eq_right h']
        exact le_trans (sub_nonpos.mpr (le_max_right _ _)) (abs_nonneg _)
      · rw [max_eq_left h']
        linarith [le_max_left a (0:ℝ), neg_le_abs (a-b)]
    · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))).trans (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨one x y, by rw [abs_sub_comm x y]; exact one y x⟩

/-- The response in (22) is bounded independently of the length of the prime sum. -/
theorem kernel_cap {v : ℝ} (hv : 0 ≤ v) :
    kernel v 1 ≤ 4 / Real.exp 2 := by
  have ht := Real.add_one_le_exp (v/2 - 1)
  have he : v ≤ 2 * Real.exp (v/2 - 1) := by linarith
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv he 2)
    (Real.exp_pos (-v)).le
  have hsq : Real.exp (v/2 - 1) ^ 2 * Real.exp (-v) = (Real.exp 2)⁻¹ := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  unfold kernel
  rw [mul_one, div_eq_mul_inv, ← hsq]
  rw [mul_pow, mul_assoc] at h
  norm_num at h
  exact h

/-- With a second moment ceiling b times the mean, the positive bound
is a² exp(-b). No spacing assumption enters. -/
theorem positive_floor {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => max x 0) ν)
    (hs : Integrable (fun x : ℝ => (max x 0) ^ 2) ν) {b : ℝ}
    (hb : (∫ x, (max x 0) ^ 2 ∂ν) ≤ b * moment ν) :
    moment ν ^ 2 * Real.exp (-b) ≤ curve ν 1 := by
  have hn : 0 ≤ moment ν := integral_nonneg fun x => le_max_right _ _
  apply le_trans _ (second_moment_floor hi hs hn b)
  rw [mul_comm (moment ν ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hb hn]

/-- Equation (7) in orthonormal coordinates on any finite prime span.
The functions m and f are the multiplicities and the observed test values.
The left inverse L can in particular be the adjoint of an isometry J. -/
theorem observed_det {P Z : Type*} [Fintype P] [Fintype Z]
    [DecidableEq P] [DecidableEq Z] (J : Matrix P Z ℂ) (L : Matrix Z P ℂ)
    (hJ : L * J = 1) (m : Z → ℕ) (f : Z → ℝ) :
    Matrix.det (1 - J * Matrix.diagonal (fun j =>
      1 - Complex.exp (-((m j : ℂ) * f j))) * L) =
    Complex.exp (-(∑ j, (m j : ℂ) * f j)) := by
  let d : Z → ℂ := fun j => Complex.exp (-((m j : ℂ) * f j))
  let Q : Matrix Z Z ℂ := Matrix.diagonal (fun j => 1 - d j)
  change Matrix.det (1 - J * Q * L) = _
  rw [sub_eq_add_neg, ← Matrix.neg_mul, Matrix.det_one_add_mul_comm,
    Matrix.mul_neg, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have e : 1 + -Q = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Q]
    · simp [Q, h]
  rw [e, Matrix.det_diagonal, ← Finset.sum_neg_distrib, Complex.exp_sum]

/-- Equation (17) with finite cutoff N, mass a and Fourier transform H.
The affine parameter u is uniform in (0,1] and the same for all primes. -/
def primeSum (T : ℝ) (N : ℕ) (a : ℝ) (H : ℝ → ℂ) (u : ℝ) : ℝ :=
  a - 2 / Real.log T * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    let t := T * (1 + u) * Real.log p
    let z := H (Real.log p / Real.log T)
    Real.log p / Real.sqrt p * (z.re * Real.cos t + z.im * Real.sin t)

theorem primeSum_continuous (T : ℝ) (N : ℕ) (a : ℝ) (H : ℝ → ℂ) :
    Continuous (primeSum T N a H) := by
  unfold primeSum
  fun_prop

local notation "λ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

private theorem unit_probability : IsProbabilityMeasure λ₁ := by
  constructor
  simp

/-- Positive-part curvature floor for the actual finite prime coefficients.
The moment costs on the right of the assumptions are finite integrals. -/
theorem prime_floor (T : ℝ) (N : ℕ) (a : ℝ) (H : ℝ → ℂ) (b : ℝ)
    (hb : (∫ u, (max (primeSum T N a H u) 0) ^ 2 ∂λ₁) ≤
      b * ∫ u, max (primeSum T N a H u) 0 ∂λ₁) :
    (∫ u, max (primeSum T N a H u) 0 ∂λ₁)^2 * Real.exp (-b) ≤
      ∫ u, (max (primeSum T N a H u) 0) ^ 2 *
        Real.exp (-(max (primeSum T N a H u) 0)) ∂λ₁ := by
  have hprob := unit_probability
  let P := primeSum T N a H
  have hc : Continuous P := primeSum_continuous _ _ _ _
  have ha : Continuous (fun x : ℝ => max x 0) := by fun_prop
  have hs : Continuous (fun x : ℝ => (max x 0) ^ 2) := by fun_prop
  let ν := λ₁.map P
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr hprob
  have hi : Integrable (fun x : ℝ => max x 0) ν :=
    (integrable_map_measure ha.aestronglyMeasurable hc.measurable.aemeasurable).mpr
      ((ha.comp hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hj : Integrable (fun x : ℝ => (max x 0) ^ 2) ν :=
    (integrable_map_measure hs.aestronglyMeasurable hc.measurable.aemeasurable).mpr
      ((hs.comp hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hb' : (∫ x, (max x 0) ^ 2 ∂ν) ≤ b * moment ν := by
    unfold moment ν
    rw [integral_map hc.measurable.aemeasurable hs.aestronglyMeasurable,
      integral_map hc.measurable.aemeasurable ha.aestronglyMeasurable]
    exact hb
  have h := positive_floor hi hj hb'
  have hk : Continuous (fun x : ℝ => kernel (max x 0) 1) := by unfold kernel; fun_prop
  unfold moment curve ν at h
  rw [integral_map hc.measurable.aemeasurable ha.aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable hk.aestronglyMeasurable] at h
  simpa only [kernel, mul_one] using h


/-- Equation (22) for each positive dilation, expressed with the signed finite
prime sum. The hypotheses on mass, the finite comparator, and the signed
lower estimate must be established for the chosen test in applications. -/
theorem prime_laplace_of_deficit (N : ℝ → ℕ) (a : ℝ) (H : ℝ → ℝ → ℂ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hr : Integrable (fun x : ℝ => max x 0) ρ)
    (hm : Tendsto (fun T => ∫ u, max (primeSum T (N T) a (H T) u) 0 ∂λ₁)
      atTop (𝓝 (moment ρ)))
    (d : ℝ → ℝ → ℝ)
    (hd : ∀ s : ℝ, 0 < s → Tendsto (fun T => d T s) atTop (𝓝 (s^2 * curve ρ s)))
    (hl : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      -ε ≤ (∫ u, kernel (max (s * primeSum T (N T) a (H T) u) 0) 1 ∂λ₁) - d T s) :
    Tendsto (fun T => ∫ u, Real.exp (-(max (primeSum T (N T) a (H T) u) 0)) ∂λ₁)
      atTop (𝓝 (laplace ρ)) := by
  have hprob := unit_probability
  let P (T : ℝ) := primeSum T (N T) a (H T)
  let ν (T : ℝ) := λ₁.map (P T)
  have hc (T : ℝ) : Continuous (P T) := primeSum_continuous _ _ _ _
  have ha : Continuous (fun x : ℝ => max x 0) := by fun_prop
  have : ∀ T, IsProbabilityMeasure (ν T) := fun T =>
    (Measure.isProbabilityMeasure_map_iff (hc T).measurable.aemeasurable).mpr hprob
  have hi (T) : Integrable (fun x : ℝ => max x 0) (ν T) :=
    (integrable_map_measure ha.aestronglyMeasurable (hc T).measurable.aemeasurable).mpr
      ((ha.comp (hc T)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hm' : Tendsto (fun T => moment (ν T)) atTop (𝓝 (moment ρ)) := by
    apply hm.congr
    intro T
    exact (integral_map (μ := λ₁) (hc T).measurable.aemeasurable ha.aestronglyMeasurable).symm
  have hl' (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T in atTop, -ε ≤ s^2 * curve (ν T) s - d T s := by
    filter_upwards [hl s hs ε hε] with T hT
    have hk : Continuous (fun x : ℝ => kernel (max x 0) s) := by unfold kernel; fun_prop
    have e (x : ℝ) : kernel (max (s*x) 0) 1 = s^2 * kernel (max x 0) s := by
      rw [show max (s*x) 0 = s * max x 0 by
        rw [mul_max_of_nonneg _ _ hs.le, mul_zero]]
      unfold kernel
      rw [mul_pow, mul_one, mul_assoc, neg_mul, mul_comm (max x 0) s]
    unfold curve ν
    rw [integral_map (μ := λ₁) (hc T).measurable.aemeasurable hk.aestronglyMeasurable,
      ← integral_const_mul]
    simp_rw [e] at hT
    exact hT
  apply (laplace_of_scaled_deficit ν ρ hi hr hm' d hd hl').congr
  intro T
  have he : Continuous (fun x : ℝ => Real.exp (-(max x 0))) := by fun_prop
  exact integral_map (μ := λ₁) (hc T).measurable.aemeasurable he.aestronglyMeasurable

end RiemannResearch.Analysis.TwoScaleCurvature
