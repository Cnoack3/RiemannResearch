import RiemannResearch.Analysis.TwoMarkMoments
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Two prime marks on a compact displacement interval

See TwoMarkGaussianLimit.md, sections 2–4. We use one four-dimensional
law for the two cosine and two sine coefficients. No independence of
the actual coordinates is assumed. Arithmetic inputs are explicit.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwoMarkLimit
open TwoMarkMoments

abbrev Coeff := EuclideanSpace ℝ (Bool × Bool)

def normal : ProbabilityMeasure Coeff :=
  ⟨stdGaussian Coeff, inferInstance⟩

/-- Approximate the Fourier transform in a fixed direction by the same
polynomial on the occurrence space and the comparison torus. Each degree
has its own signed words, including balanced words of Haar value one. -/
structure Expansion where
  labels : ℕ
  atoms : ℕ
  w : Fin labels → ℂ
  z : Fin atoms → Fin labels → ℂ
  c : Fin atoms → ℂ
  haar : (j : ℕ) → (Fin j → Fin atoms) → ℂ
  a : ℕ → ℂ

namespace Expansion
variable (P : Expansion)

def actual (j : ℕ) := mixed P.w (fun _ : Fin j => P.c) P.z
def reference (j : ℕ) := model (fun _ : Fin j => P.c) (P.haar j)
def poly (d : ℕ) (f : ℕ → ℂ) := ∑ j ∈ Finset.range d, P.a j * f j
def cost (d : ℕ) (e : ℝ) :=
  ∑ j ∈ Finset.range d, ‖P.a j‖ * ((∑ i, ‖P.c i‖) ^ j * e)

theorem transfer (d : ℕ) (e : ℝ)
    (hw : ∀ j < d, ∀ f, ‖word P.w P.z f - P.haar j f‖ ≤ e) :
    ‖P.poly d P.actual - P.poly d P.reference‖ ≤ P.cost d e := by
  unfold poly cost
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [actual, reference] using mixed_bound P.w (fun _ : Fin j => P.c) P.z
    (P.haar j) e (hw j (Finset.mem_range.mp hj))

end Expansion

/-- The local-to-global error for contractive independent factors. -/
theorem product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) +
      g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hp
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih


/-- A centered bounded real block on one probability space. This applies
to all harmonics of one prime together. No identical laws are needed. -/
theorem local_block {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (h0 : ∫ w, X w ∂μ = 0) (v δ : ℝ)
    (hv : ∫ w, X w ^ 2 ∂μ = v)
    (hp : 0 ≤ δ) (hs : δ ≤ 1) (hb : ∀ w, |X w| ≤ δ) :
    ‖(∫ w, Complex.exp ((X w : ℂ) * Complex.I) ∂μ) -
      Complex.exp (-(v : ℂ) / 2)‖ ≤ 2 * δ * v := by
  let z : Ω → ℂ := fun w => (X w : ℂ) * Complex.I
  have hz (w : Ω) : ‖z w‖ = |X w| := by simp [z]
  have hi : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable δ
    (Filter.Eventually.of_forall fun w => by simpa using hb w)
  have hh (w : Ω) : X w ^ 2 ≤ δ := by
    have h := mul_self_le_mul_self (abs_nonneg _) (hb w)
    rw [← sq, sq_abs] at h
    exact h.trans (mul_le_of_le_one_right hp hs)
  have hi2 : Integrable (fun w => X w ^ 2) μ :=
    Integrable.of_bound (by fun_prop) δ (Filter.Eventually.of_forall fun w =>
      by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X w))] using hh w)
  have vp : 0 ≤ v := by rw [← hv]; exact integral_nonneg (fun w => sq_nonneg (X w))
  have vs : v ≤ δ := by
    rw [← hv]
    simpa using integral_mono hi2 (integrable_const δ) hh
  let p : Ω → ℂ := fun w => 1 + z w - ((X w ^ 2 : ℝ) : ℂ) / 2
  have iz : Integrable z μ := hi.ofReal.mul_const _
  have it : Integrable (fun w => ((X w ^ 2 : ℝ) : ℂ) / 2) μ := hi2.ofReal.div_const _
  have ip : Integrable p μ := ((integrable_const _).add iz).sub it
  have ie : Integrable (fun w => Complex.exp (z w)) μ := by
    refine Integrable.of_bound (by unfold z; fun_prop) 1 (Filter.Eventually.of_forall ?_)
    intro w
    simp [z, Complex.norm_exp]
  have hpoly : ∫ w, p w ∂μ = 1 - (v : ℂ) / 2 := by
    unfold p
    have iz₁ : Integrable (fun w => 1 + z w) μ := (integrable_const (1 : ℂ)).add iz
    rw [integral_sub iz₁ it, integral_add (integrable_const (1 : ℂ)) iz]
    simp [z, integral_mul_const, integral_div, integral_complex_ofReal, h0]
    simp only [← Complex.ofReal_pow, integral_complex_ofReal, hv]
  have ht : ‖(∫ w, Complex.exp (z w) ∂μ) - (1 - (v : ℂ) / 2)‖ ≤ δ * v := by
    rw [← hpoly, ← integral_sub ie ip, ← hv, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (ie.sub ip).norm (hi2.const_mul δ) ?_)
    intro w
    change ‖Complex.exp (z w) - p w‖ ≤ δ * X w ^ 2
    have hr := Complex.exp_bound (n := 3) ((hz w).le.trans ((hb w).trans hs)) (by decide)
    have he : (∑ m ∈ Finset.range 3, z w ^ m / m.factorial) = p w := by
      norm_num [Finset.sum_range_succ, Nat.factorial, p, z, mul_pow, Complex.I_sq]
      <;> ring
    rw [he, hz] at hr
    refine hr.trans ?_
    calc
      _ ≤ |X w| ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num [Nat.factorial]
      _ = |X w| * X w ^ 2 := by rw [mul_one, pow_succ', sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb w) (sq_nonneg _)
  have he : ‖Complex.exp (-(v : ℂ) / 2) - (1 - (v : ℂ) / 2)‖ ≤ δ * v := by
    have hn : ‖-(v : ℂ) / 2‖ = v / 2 := by
      simp [abs_of_nonneg vp]
    have hr := Complex.norm_exp_sub_one_sub_id_le (x := -(v : ℂ) / 2) (by rw [hn]; linarith)
    rw [hn, show Complex.exp (-(v : ℂ) / 2) - 1 - -(v : ℂ) / 2 =
      Complex.exp (-(v : ℂ) / 2) - (1 - (v : ℂ) / 2) by ring] at hr
    exact hr.trans (by nlinarith [mul_le_mul_of_nonneg_right vs vp])
  have hd := dist_triangle (∫ w, Complex.exp (z w) ∂μ) (1 - (v : ℂ) / 2)
    (Complex.exp (-(v : ℂ) / 2))
  rw [dist_comm (1 - (v : ℂ) / 2), dist_eq_norm, dist_eq_norm, dist_eq_norm] at hd
  exact hd.trans ((add_le_add ht he).trans_eq (by ring))

/-- One triangular array in a fixed projection, grouped by base prime.
The variance and characteristic factors may depend on that projection. -/
structure Blocks where
  count : ℕ → ℕ
  v : (n : ℕ) → Fin (count n) → ℝ
  f : (n : ℕ) → Fin (count n) → ℂ
  pos : ∀ n i, 0 ≤ v n i
  bound : ∀ n i, ‖f n i‖ ≤ 1

namespace Blocks
variable (B : Blocks)
def variance (n : ℕ) := ∑ i, B.v n i
def cf (n : ℕ) := ∏ i, B.f n i

theorem gaussian_product (n : ℕ) (η : ℝ)
    (he : ∀ i, ‖B.f n i - Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ η * B.v n i) :
    ‖B.cf n - Complex.exp (-(B.variance n : ℂ) / 2)‖ ≤ η * B.variance n := by
  have hg (i : Fin (B.count n)) : ‖Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff,
      show -(B.v n i : ℂ) / 2 = ((-B.v n i / 2 : ℝ) : ℂ) by simp,
      Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B.pos n i)) zero_le_two
  have h := product_error Finset.univ (B.f n)
    (fun i => Complex.exp (-(B.v n i : ℂ) / 2)) (B.bound n) hg
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Complex.ofReal_sum] at h
  unfold cf variance
  rw [Finset.mul_sum]
  exact h.trans (Finset.sum_le_sum fun i _ => he i)

theorem cf_limit (V : ℝ) (hv : Tendsto B.variance atTop (𝓝 V))
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ i,
      ‖B.f n i - Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ η n * B.v n i) :
    Tendsto B.cf atTop (𝓝 (Complex.exp (-(V : ℂ) / 2))) := by
  have ha : Tendsto (fun n => B.cf n - Complex.exp (-(B.variance n : ℂ) / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => η n * B.variance n)
      atTop (𝓝 0) by simpa using hη.mul hv)
    filter_upwards [he] with n hn using B.gaussian_product n (η n) hn
  have hb := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).neg.div_const
    (2 : ℂ)).cexp
  simpa [Function.comp_def] using ha.add hb

end Blocks

/-- A common polynomial with small tails and a summable coefficient cost.
This is the analytical Taylor and character input, before any Gaussian limit. -/
def Comparison (a b : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ (P : Expansion) (d : ℕ) (e : ℝ),
    (∀ j < d, ∀ f, ‖word P.w P.z f - P.haar j f‖ ≤ e) ∧
    P.cost d e ≤ δ ∧
    ‖a n - P.poly d P.actual‖ ≤ δ ∧ ‖P.poly d P.reference - b n‖ ≤ δ


/-- It suffices to control each fixed Fourier degree and only the *Haar*
even-moment tail. The Taylor inequalities use the even moments of the two
different laws. The actual tail is deduced by one more use of mixed_bound. -/
theorem comparison_of_moments (a b : ℕ → ℂ) (P : ℕ → Expansion) (e : ℕ → ℝ)
    (hw : ∀ d, ∀ᶠ n in atTop, ∀ j ≤ d, ∀ f,
      ‖word (P n).w (P n).z f - (P n).haar j f‖ ≤ e n)
    (hc : ∀ d, Tendsto (fun n => (P n).cost (d + 1) (e n)) atTop (𝓝 0))
    (ht : ∀ δ : ℝ, 0 < δ → ∃ r : ℕ, ∀ᶠ n in atTop,
      ‖(P n).a (2*r)‖ * ‖(P n).reference (2*r)‖ ≤ δ)
    (hl : ∀ n r, ‖a n - (P n).poly (2*r) (P n).actual‖ ≤
      ‖(P n).a (2*r)‖ * ‖(P n).actual (2*r)‖)
    (hr : ∀ n r, ‖(P n).poly (2*r) (P n).reference - b n‖ ≤
      ‖(P n).a (2*r)‖ * ‖(P n).reference (2*r)‖)
    (he : ∀ n, 0 ≤ e n) : Comparison a b := by
  intro δ hδ
  obtain ⟨r,hrt⟩ := ht (δ/2) (by positivity)
  filter_upwards [hrt, hw (2*r), (hc (2*r)).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ/2 by positivity))] with n htail hword hcost
  let Q := P n
  let d := 2*r
  have hb : ‖Q.actual d - Q.reference d‖ ≤ (∑ i, ‖Q.c i‖) ^ d * e n := by
    simpa [Expansion.actual, Expansion.reference] using mixed_bound Q.w
      (fun _ : Fin d => Q.c) Q.z (Q.haar d) (e n) (hword d le_rfl)
  have hsum : Q.cost d (e n) + ‖Q.a d‖ * ((∑ i, ‖Q.c i‖) ^ d * e n) < δ/2 := by
    simpa only [Expansion.cost, Finset.sum_range_succ] using hcost
  have hn : 0 ≤ Q.cost d (e n) := by
    unfold Expansion.cost
    exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _) (he n))
  have hterm := mul_le_mul_of_nonneg_left hb (norm_nonneg (Q.a d))
  have hn' := mul_nonneg (norm_nonneg (Q.a d)) (norm_nonneg (Q.actual d - Q.reference d))
  refine ⟨Q,d,e n,fun j hj => hword j hj.le,by linarith,?_,(hr n r).trans
    (htail.trans (by linarith))⟩
  refine (hl n r).trans ?_
  have htri := mul_le_mul_of_nonneg_left
    (norm_add_le (Q.actual d - Q.reference d) (Q.reference d)) (norm_nonneg (Q.a d))
  rw [sub_add_cancel] at htri
  change ‖Q.a d‖ * ‖Q.reference d‖ ≤ δ / 2 at htail
  change ‖Q.a d‖ * ‖Q.actual d‖ ≤ δ
  linarith only [htri, hterm, hn, hsum, htail]

theorem Comparison.tendsto_sub {a b : ℕ → ℂ} (h : Comparison a b) :
    Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 4) (by positivity)] with n hn
  obtain ⟨P,d,e,hw,hc,hl,hr⟩ := hn
  rw [dist_zero_right]
  have ht := (P.transfer d e hw).trans hc
  have h₁ := norm_sub_le (a n - P.poly d P.actual) (b n - P.poly d P.reference)
  have h₂ := norm_add_le ((a n - P.poly d P.actual) - (b n - P.poly d P.reference))
    (P.poly d P.actual - P.poly d P.reference)
  rw [show a n - P.poly d P.actual - (b n - P.poly d P.reference) +
    (P.poly d P.actual - P.poly d P.reference) = a n - b n by ring] at h₂
  rw [norm_sub_rev (b n) (P.poly d P.reference)] at h₁
  linarith

/-- Lévy convergence in all four coordinates at once. -/
theorem joint_gaussian (μ : ℕ → ProbabilityMeasure Coeff)
    (h : ∀ t : Coeff, ∃ (B : Blocks) (η : ℕ → ℝ),
      Comparison (fun n => charFun (μ n : Measure Coeff) t) B.cf ∧
      Tendsto B.variance atTop (𝓝 (‖t‖ ^ 2)) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i,
        ‖B.f n i - Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ η n * B.v n i) :
    Tendsto μ atTop (𝓝 normal) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  obtain ⟨B,η,hc,hv,hη,he⟩ := h t
  change Tendsto _ _ (𝓝 (charFun (stdGaussian Coeff) t))
  rw [charFun_stdGaussian]
  simpa only [sub_add_cancel, zero_add, Complex.ofReal_pow] using
    hc.tendsto_sub.add (B.cf_limit _ hv η hη he)

section Compact
variable (K : Set ℝ)

/-- The output is a pair indexed by Bool. Frequency zero gives constant
marks and frequency one gives the unit-period carrier. -/
def carrier (c : ℝ) (a : Coeff) : Bool → C(K, ℝ) :=
  fun b => ⟨fun u => a (b,false) * Real.cos (2 * Real.pi * c * u.val) +
    a (b,true) * Real.sin (2 * Real.pi * c * u.val), by fun_prop⟩

theorem continuous_carrier (c : ℝ) : Continuous (carrier K c) := by
  apply continuous_pi
  intro b
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : Coeff × K =>
    x.1 (b,false) * Real.cos (2 * Real.pi * c * x.2.val) +
    x.1 (b,true) * Real.sin (2 * Real.pi * c * x.2.val))
  fun_prop

theorem carrier_zero (a : Coeff) (b : Bool) (u : K) :
    carrier K 0 a b u = a (b,false) := by
  simp [carrier]

variable [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)]

omit [CompactSpace K] in
theorem carrier_limit (c : ℝ) (μ : ℕ → ProbabilityMeasure Coeff)
    (h : Tendsto μ atTop (𝓝 normal)) :
    Tendsto (fun n => (μ n).map (continuous_carrier K c).measurable.aemeasurable)
      atTop (𝓝 (normal.map (continuous_carrier K c).measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_carrier K c)


/-- A vanishing uniform displacement error in bounded Lipschitz tests
transfers the quadrature CLT to the spatial fields. This input must be
proved for the actual centered and normalized arithmetic field. -/
theorem spatial_limit (c : ℝ) (μ : ℕ → ProbabilityMeasure Coeff)
    (h : Tendsto μ atTop (𝓝 normal))
    (F : ℕ → ProbabilityMeasure (Bool → C(K, ℝ)))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (happrox : ∀ f : (Bool → C(K, ℝ)) → ℝ,
      (∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) →
      ∀ L, LipschitzWith L f → ∀ᶠ n in atTop,
      |(∫ x, f x ∂(F n)) - ∫ a, f (carrier K c a) ∂(μ n)| ≤ (L : ℝ) * δ n) :
    Tendsto F atTop (𝓝 (normal.map (continuous_carrier K c).measurable.aemeasurable)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hm := tendsto_iff_forall_lipschitz_integral_tendsto.mp
    (carrier_limit K c μ h) f hb hl
  obtain ⟨L,hL⟩ := hl
  have hd : Tendsto (fun n => (∫ x, f x ∂(F n)) -
      ∫ x, f x ∂((μ n).map (continuous_carrier K c).measurable.aemeasurable))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => (L : ℝ) * δ n)
      atTop (𝓝 0) by simpa using hδ.const_mul (L : ℝ))
    filter_upwards [happrox f hb L hL] with n hn
    have he : (∫ x, f x ∂((μ n).map (continuous_carrier K c).measurable.aemeasurable)) =
        ∫ a, f (carrier K c a) ∂(μ n) :=
      integral_map (continuous_carrier K c).measurable.aemeasurable
        hL.continuous.aestronglyMeasurable
    rwa [Real.norm_eq_abs, he]
  simpa only [sub_add_cancel, zero_add] using hd.add hm

end Compact

end RiemannResearch.Analysis.TwoMarkLimit
