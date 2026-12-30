import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# From Poisson-field estimates to individual Mellin sample decay

Source: *Mellin sampling at zeta ordinates*, pp. 1–4 (argument for A).
This file proves the probability and rate steps. The two tail estimates,
translation comparison, and deterministic oscillation estimate are explicit
hypotheses, not imported arithmetic theorems.
-/

noncomputable section

namespace RiemannResearch.Analysis.MellinSampleDecay

open MeasureTheory Filter Real Set
open scoped Topology

/-- The three scales, parameterized by the logarithm of the frequency. -/
def cutoff (L : ℝ) : ℝ := √(L / log L)
def rate (L : ℝ) : ℝ := √(L * log L)
def radius (L : ℝ) : ℝ := exp (L / 64)

/-- Simultaneous quantitative version of the choice of K on p. 3. -/
theorem scale_bounds {L : ℝ} (hL : 1 < L) (hl : 8 ≤ log L) :
    2 ≤ cutoff L ∧ cutoff L ^ 2 ≤ L ∧
    rate L ≤ L ∧ rate L = L / cutoff L ∧
    rate L ≤ 4 * (cutoff L * log (cutoff L)) := by
  have hx : 0 < L := by linarith
  have hy : 0 < log L := by linarith
  have hk : 0 < cutoff L := Real.sqrt_pos.2 (div_pos hx hy)
  have hk2 : cutoff L ^ 2 = L / log L := Real.sq_sqrt (div_pos hx hy).le
  have he : rate L = cutoff L * log L := by
    have hp : 0 ≤ cutoff L * log L := (mul_pos hk hy).le
    have heq : L * log L = (cutoff L * log L) ^ 2 := by
      rw [mul_pow, hk2]
      field_simp
    unfold rate
    rw [heq, Real.sqrt_sq hp]
  have hprod : rate L * cutoff L = L := by
    rw [he, show cutoff L * log L * cutoff L = cutoff L ^ 2 * log L by ring,
      hk2, div_mul_cancel₀ _ hy.ne']
  have hlog : log L ≤ 4 * log (cutoff L) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < log L / 2 by positivity)
    rw [Real.log_div hy.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hh
    unfold cutoff
    rw [Real.log_sqrt (div_pos hx hy).le, Real.log_div hx.ne' hy.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hkbig : 2 ≤ cutoff L := by
    linarith [Real.log_le_sub_one_of_pos hk]
  refine ⟨hkbig, ?_, ?_, (eq_div_iff hk.ne').2 hprod, ?_⟩
  · rw [hk2, div_le_iff₀ hy]
    nlinarith
  · have hr : 0 ≤ rate L := Real.sqrt_nonneg _
    nlinarith
  · rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hlog hk.le]

/-- Exact identity for replacing the large-hole term by an exponential. -/
theorem radius_inv_sq (L : ℝ) : (radius L ^ 2)⁻¹ = exp (-L / 32) := by
  unfold radius
  rw [sq, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  ring

/-- A convenient single exponent for all the errors on p. 4. -/
def damping (a β : ℝ) := min (a / 4) (min β (1 / 32))

theorem damping_pos {a β : ℝ} (ha : 0 < a) (hb : 0 < β) :
    0 < damping a β := by
  unfold damping
  positivity

/-- Combine the two exceptional probabilities, the sublevel-set cost and
the integration-by-parts errors, including the polynomial prefactor. -/
theorem balance {L a β : ℝ} (hL : 1 < L) (hl : 8 ≤ log L)
    (ha : 0 < a) (_hb : 0 < β) :
    exp (-a * (cutoff L * log (cutoff L))) + (radius L ^ 2)⁻¹ +
    (exp (-β * (L / cutoff L)) + exp (-2 * L / 3) +
      cutoff L ^ 2 * exp (-L / 3)) ≤ 10 * exp (-damping a β * rate L) := by
  obtain ⟨_, hk, hr, he, ht⟩ := scale_bounds hL hl
  have hd₁ : damping a β ≤ a / 4 := min_le_left _ _
  have hd₂ : damping a β ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : damping a β ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hr0 : 0 ≤ rate L := Real.sqrt_nonneg _
  have hsmall : damping a β * rate L ≤ L / 32 := by
    nlinarith [mul_le_mul_of_nonneg_right hd₃ hr0]
  have e₁ : exp (-a * (cutoff L * log (cutoff L))) ≤ exp (-damping a β * rate L) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right hd₁ hr0, mul_le_mul_of_nonneg_left ht ha.le]
  have e₂ : (radius L ^ 2)⁻¹ ≤ exp (-damping a β * rate L) := by
    rw [radius_inv_sq, Real.exp_le_exp]
    linarith
  have e₃ : exp (-β * (L / cutoff L)) ≤ exp (-damping a β * rate L) := by
    rw [← he, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hd₂ hr0]
  have e₄ : exp (-2 * L / 3) ≤ exp (-damping a β * rate L) := by
    rw [Real.exp_le_exp]
    linarith
  have e₅ : cutoff L ^ 2 * exp (-L / 3) ≤ 6 * exp (-damping a β * rate L) := by
    calc
      _ ≤ 6 * exp (L / 6) * exp (-L / 3) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (L / 6)]
      _ = 6 * exp (L / 6 + -L / 3) := by rw [mul_assoc, Real.exp_add]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6)
        rw [Real.exp_le_exp]
        linarith
  linarith


/-- Finite interpolation step from pp. 3–4. The error budget includes
the logarithm of the polynomial loss and half the contour lower bound.
The terms involving ell, the length of the bad set, are retained. -/
theorem interpolation_length {L K A C ell err : ℝ} {n : ℕ}
    (hL : 0 < L) (hK : 0 < K) (hA : 0 < A)
    (hn : 0 < (n : ℝ)) (hn' : ((n - 1 : ℕ) : ℝ) ≤ A * K)
    (budget : log 2 + log n + ((n - 1 : ℕ) : ℝ) * log (18 * n) + C * K ≤ L / 8)
    (remainder : err ≤ exp (-C * K) / 2)
    (interp : exp (-C * K) ≤ n * exp (-L / 4) * (18 * n / ell) ^ (n - 1) + err) :
    ell ≤ exp (-(1 / (8 * A)) * (L / K)) := by
  by_cases hp : 0 < ell
  · have half : exp (-C * K) / 2 ≤ n * exp (-L / 4) * (18 * n / ell) ^ (n - 1) :=
      by linarith
    have hlog := Real.log_le_log (by positivity) half
    rw [Real.log_div (Real.exp_pos (-C * K)).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp,
      Real.log_mul (by positivity : (n : ℝ) * exp (-L / 4) ≠ 0)
        (by positivity : (18 * (n : ℝ) / ell) ^ (n - 1) ≠ 0),
      Real.log_mul hn.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow, Real.log_div (by positivity : 18 * (n : ℝ) ≠ 0) hp.ne'] at hlog
    apply (Real.log_le_iff_le_exp hp).mp
    by_contra! h
    have hneg : -(1 / (8 * A)) * (L / K) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
    have hm : -(L / 8) <
        ((n - 1 : ℕ) : ℝ) * log ell := by
      have hlo : -(L / 8) = A * K * (-(1 / (8 * A)) * (L / K)) := by
        field_simp
      by_cases hnz : ((n - 1 : ℕ) : ℝ) = 0
      · rw [hnz, zero_mul]
        linarith
      · rw [hlo]
        exact lt_of_le_of_lt (mul_le_mul_of_nonpos_right hn' hneg.le)
          (mul_lt_mul_of_pos_left h (lt_of_le_of_ne (by positivity) (Ne.symm hnz)))
    linarith
  · exact (le_of_not_gt hp).trans (Real.exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Height-wise or reference-law Mellin sample. -/
def sample (μ : Measure Ω) (Y : Ω → ℝ) (u : ℝ) :=
  ∫ ω, Real.cos (u * Real.log (Real.exp (4 * Real.pi) + Y ω)) ∂μ

/-- Sample after averaging the origin over one unfolded unit. -/
def shifted (H : ℝ → ℝ) (u : ℝ) :=
  ∫ v in Ioc (0 : ℝ) 1, Real.cos (u * Real.log (Real.exp (4 * Real.pi) +
    Real.exp (-H v)))

/-- With no centers the reading is identically one. -/
theorem sample_empty (μ : Measure Ω) [IsProbabilityMeasure μ] (u : ℝ) :
    sample μ (fun _ => 1) u = Real.cos (u * Real.log (Real.exp (4 * Real.pi) + 1)) := by
  simp [sample, integral_const, measureReal_def]

theorem shifted_bound (H : ℝ → ℝ) (u : ℝ) : |shifted H u| ≤ 1 := by
  have h : ‖shifted H u‖ ≤ (1 : ℝ) * volume.real (Ioc (0 : ℝ) 1) := by
    apply norm_setIntegral_le_of_norm_le_const (by simp)
    intro v _
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  simpa [Real.norm_eq_abs, Real.volume_real_Ioc] using h

/-- The contribution of two exceptional sets costs at most their probabilities. -/
theorem excise (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {d : ℝ} (hd : 0 ≤ d) (hb : ∀ ω, |f ω| ≤ 1)
    (hg : ∀ᵐ ω ∂μ, ω ∉ A → ω ∉ B → |f ω| ≤ d) :
    |∫ ω, f ω ∂μ| ≤ μ.real A + μ.real B + d := by
  classical
  have hiA : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const _).indicator hA
  have hiB : Integrable (B.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const _).indicator hB
  have hp : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ A.indicator (fun _ => (1 : ℝ)) ω +
      B.indicator (fun _ => (1 : ℝ)) ω + d := by
    filter_upwards [hg] with ω hw
    rw [Real.norm_eq_abs]
    by_cases ha : ω ∈ A
    · by_cases h : ω ∈ B <;> simp only [Set.indicator, ha, h, ↓reduceIte] <;> linarith [hb ω]
    · by_cases h : ω ∈ B
      · simp only [Set.indicator, ha, h, ↓reduceIte]
        linarith [hb ω]
      · simpa [ha, h] using hw ha h
  have h := norm_integral_le_of_norm_le ((hiA.add hiB).add (integrable_const d)) hp
  rw [Real.norm_eq_abs, integral_add' (hiA.add hiB) (integrable_const d),
    integral_add' hiA hiB, integral_indicator_const _ hA, integral_indicator_const _ hB,
    integral_const] at h
  simpa [smul_eq_mul, measureReal_def] using h

/-- The bound from one derivative sublevel estimate and one integration by parts. -/
def oscillation (β L : ℝ) :=
  exp (-β * (L / cutoff L)) + exp (-2 * L / 3) + cutoff L ^ 2 * exp (-L / 3)

/-- Data for the dyadic zeta law or a fixed reference law.
H T ω v is the sum of shifted Poisson kernels at origin v.
The hole event at T,D means no shifted point within distance D. -/
structure Field (Ω : Type*) [MeasurableSpace Ω] where
  μ : ℝ → Measure Ω
  Y : ℝ → Ω → ℝ
  H : ℝ → Ω → ℝ → ℝ
  hole : ℝ → ℝ → Set Ω

namespace Field

variable (X : Field Ω)

def crowd (T K : ℝ) := {ω | K < X.H T ω 0}

def mean (T u : ℝ) := sample (X.μ T) (X.Y T) u

/-- The tails are in the T limit for each fixed K and D. -/
structure Estimates (C a β : ℝ) : Prop where
  constant : 0 < C
  tailExponent : 0 < a
  flatExponent : 0 < β
  probability : ∀ᶠ T in atTop, IsProbabilityMeasure (X.μ T)
  measurableCrowd : ∀ T K, MeasurableSet (X.crowd T K)
  measurableHole : ∀ T D, MeasurableSet (X.hole T D)
  crowdBound : ∀ K : ℝ, 2 ≤ K →
    limsup (fun T => (X.μ T).real (X.crowd T K)) atTop ≤ C * exp (-a * (K * log K))
  holeBound : ∀ᶠ D : ℝ in atTop,
    limsup (fun T => (X.μ T).real (X.hole T D)) atTop ≤ C * (D ^ 2)⁻¹
  shiftLimit : ∀ u : ℝ, Tendsto
    (fun T => X.mean T u - ∫ ω, shifted (X.H T ω) u ∂(X.μ T)) atTop (𝓝 0)
  oscillatory : ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
    ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
      |shifted (X.H T ω) u| ≤ C * oscillation β (log u)

variable {C a β : ℝ}

private theorem eventually_probability {A : ℝ → Set Ω} {B : ℝ}
    (hμ : ∀ᶠ T in atTop, IsProbabilityMeasure (X.μ T))
    (hb : limsup (fun T => (X.μ T).real (A T)) atTop ≤ B) (hp : 0 < B) :
    ∀ᶠ T in atTop, (X.μ T).real (A T) < 2 * B := by
  have hd : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (fun T => (X.μ T).real (A T)) := by
    apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
    filter_upwards [hμ] with T hT
    simpa [measureReal_def] using
      (measureReal_mono (μ := X.μ T) (subset_univ (A T)))
  exact eventually_lt_of_limsup_lt (hb.trans_lt (by linarith)) hd

/-- The shift may introduce an error tending to zero for each fixed frequency. -/
theorem mean_decay (h : X.Estimates C a β) :
    ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      |X.mean T u| ≤ (20 * C + 1) * exp (-damping a β * rate (log u)) := by
  have hr : Tendsto (fun u : ℝ => radius (log u)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 64))
  have ht : Tendsto (fun u : ℝ => log (log u)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h.oscillatory, hr.eventually h.holeBound,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop 8)] with u hu hd hl ht'
  have hc := h.constant
  have hK := (scale_bounds hl ht').1
  have hA := X.eventually_probability (A := fun T => X.crowd T (cutoff (log u)))
    h.probability (h.crowdBound _ hK) (by positivity)
  have hB := X.eventually_probability (A := fun T => X.hole T (radius (log u)))
    h.probability hd (by unfold radius; positivity)
  have hr₀ := Real.exp_pos (-damping a β * rate (log u))
  have hshift := (h.shiftLimit u).eventually (Metric.ball_mem_nhds (0 : ℝ) hr₀)
  filter_upwards [hA, hB, hshift, hu, h.probability] with T hA' hB' he ho hT
  rw [Real.dist_eq, sub_zero] at he
  have hi := excise (X.μ T) (fun ω => shifted (X.H T ω) u)
    (h.measurableCrowd T (cutoff (log u))) (h.measurableHole T (radius (log u)))
    (d := C * oscillation β (log u)) (by unfold oscillation; positivity)
    (fun ω => shifted_bound _ _) ho
  have hsum := balance hl ht' h.tailExponent h.flatExponent
  have hos : 0 ≤ C * oscillation β (log u) := by unfold oscillation; positivity
  unfold oscillation at hi hos
  have htri := abs_sub_le (X.mean T u) (∫ ω, shifted (X.H T ω) u ∂(X.μ T)) 0
  simp only [sub_zero] at htri
  linarith only [htri, hi, he, hA', hB', hos, mul_le_mul_of_nonneg_left hsum hc.le]

end Field

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Conditional form of (A), allowing different constants for the two laws. -/
theorem individual_samples (X : Field Ω) (Y : Field Ξ)
    {C a β C' a' β' : ℝ}
    (hX : X.Estimates C a β) (hY : Y.Estimates C' a' β') :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ u : ℝ in atTop,
      limsup (fun T => |X.mean T u - Y.mean T u|) atTop ≤
        B * exp (-c * √(log u * log (log u))) := by
  have hx := hX.constant
  have hy := hY.constant
  refine ⟨(20*C+1) + (20*C'+1), min (damping a β) (damping a' β'),
    by positivity, lt_min (damping_pos hX.tailExponent hX.flatExponent)
      (damping_pos hY.tailExponent hY.flatExponent), ?_⟩
  filter_upwards [X.mean_decay hX, Y.mean_decay hY] with u hu hv
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => abs_nonneg _))
  filter_upwards [hu, hv] with T hT hT'
  rw [add_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (hT.trans ?_) (hT'.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Real.sqrt_nonneg _)

end RiemannResearch.Analysis.MellinSampleDecay
