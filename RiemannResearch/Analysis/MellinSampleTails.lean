import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crowds and holes in Mellin sampling at zeta ordinates

Source: Christian Noack, *Mellin sampling at zeta ordinates*, page 2.
The analytic inputs are the sine process log moment generating function
estimate, the sine void determinant estimate and the smoothed second
moment limit of Hughes--Rudnick. The estimates below turn those inputs
into probability bounds. All sums are over labels, including repetitions.
-/

noncomputable section

namespace RiemannResearch.Analysis.MellinSampleTails

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A version of Markov's inequality valid also for a finite event in
an infinite ambient measure space. -/
theorem event_bound {E : Set Ω} {F : Ω → ℝ} {a : ℝ}
    (hE : MeasurableSet E) (hfin : μ E ≠ ∞) (hi : Integrable F μ)
    (hn : ∀ ω, 0 ≤ F ω) (h : ∀ ω ∈ E, a ≤ F ω) :
    μ.real E * a ≤ ∫ ω, F ω ∂μ := by
  rw [mul_comm]
  exact (setIntegral_ge_of_const_le_real hE hfin h hi.integrableOn).trans
    (setIntegral_le_integral hi (ae_of_all _ hn))

/-- The Chernoff exponent with s = (log K)/(2 B). The prefactor absorbs
the whole range K ≥ 2, including the small values. -/
theorem chernoff_exponent {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hK : 2 ≤ K) :
    A / B * (exp (log K / (2*B) * B) - 1) - log K / (2*B) * K ≤
      2*A^2 / B + -(1 / (4*B)) * (K * log K) := by
  have hk : 0 < K := by linarith
  have hlog : (1:ℝ)/2 ≤ log K := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hl
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hK]
  have he : exp (log K / 2) ^ 2 = K := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hk]
  rw [show log K / (2*B) * B = log K / 2 by field_simp]
  field_simp
  nlinarith only [sq_nonneg (exp (log K / 2) - 4*A), he, hA,
    mul_le_mul_of_nonneg_left hlog hk.le]

/-- Page 2, equation (1), for the reference law. A and B stand for the
L¹ and L∞ norms of the sum of the Poisson kernels. -/
theorem sine_crowd [IsProbabilityMeasure μ] {H : Ω → ℝ}
    (hH : Measurable H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hmgf : ∀ s : ℝ, 0 < s →
      Integrable (fun ω => exp (s * H ω)) μ ∧
      log (∫ ω, exp (s * H ω) ∂μ) ≤ A / B * (exp (s * B) - 1))
    {K : ℝ} (hK : 2 ≤ K) :
    μ.real {ω | K < H ω} ≤ exp (2*A^2/B) * exp (-(1 / (4*B)) * (K * log K)) := by
  let s := log K / (2*B)
  have hs : 0 < s := div_pos (Real.log_pos (by linarith)) (by positivity)
  obtain ⟨hi,hl⟩ := hmgf s hs
  have hp := event_bound (E := {ω | K < H ω}) (a := exp (s*K))
    (measurableSet_lt measurable_const hH) (measure_ne_top μ _) hi
    (fun _ => (Real.exp_pos _).le)
    (fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hs.le))
  have hz : 0 ≤ ∫ ω, exp (s * H ω) ∂μ :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (s*K))).mp
  apply hp.trans
  rcases hz.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  rw [← Real.exp_log hz, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have he := chernoff_exponent hA hB hK
  dsimp [s] at hl ⊢
  linarith only [hl,he]


/-- The chord inequality on [0,B] from the tangent inequalities at x. -/
theorem exponential_chord {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hx' : x ≤ B)
    (s : ℝ) : exp (s*x) - 1 ≤ x * ((exp (s*B) - 1) / B) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s*x)))
    (Real.exp_pos (s*x)).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*B-s*x))
    (Real.exp_pos (s*x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  rw [← Real.exp_add, show s*x + (s*B - s*x) = s*B by ring] at h₂
  rw [← mul_div_assoc, le_div_iff₀ hB]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left h₂ hx]

/-- Integration of the chord inequality supplies the second inequality in
the log moment generating function estimate. -/
theorem exponential_integral {h : Ω → ℝ} (hi : Integrable h μ)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ B)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, exp (s * h x) - 1 ∂μ) ≤ (∫ x, h x ∂μ) / B * (exp (s*B) - 1) := by
  calc
    _ ≤ ∫ x, h x * ((exp (s*B) - 1) / B) ∂μ := by
      refine integral_mono_of_nonneg ?_ (hi.mul_const _) ?_
      · exact ae_of_all _ fun x => sub_nonneg.mpr
          (Real.one_le_exp_iff.mpr (mul_nonneg hs.le (hb x).1))
      · exact ae_of_all _ fun x => exponential_chord hB (hb x).1 (hb x).2 s
    _ = _ := by rw [integral_mul_const]; ring

/-- The determinant/Hadamard inequality for the sine law is enough.
The domain of integration for h can in particular be the real line
with Lebesgue measure. -/
theorem sine_crowd_from_integral [IsProbabilityMeasure μ] {H : Ω → ℝ}
    (hH : Measurable H) {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h : α → ℝ} (hi : Integrable h ν) {B : ℝ}
    (hB : 0 < B) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ B)
    (hdet : ∀ s : ℝ, 0 < s →
      Integrable (fun ω => exp (s * H ω)) μ ∧
      log (∫ ω, exp (s * H ω) ∂μ) ≤ ∫ x, exp (s * h x) - 1 ∂ν)
    {K : ℝ} (hK : 2 ≤ K) :
    μ.real {ω | K < H ω} ≤ exp (2*(∫ x, h x ∂ν)^2/B) * exp (-(1 / (4*B)) * (K * log K)) := by
  refine sine_crowd hH (integral_nonneg fun x => (hb x).1) hB ?_ hK
  intro s hs
  exact ⟨(hdet s hs).1, (hdet s hs).2.trans (exponential_integral hi hB hb hs)⟩

variable {ι : Type*}

/-- A simultaneous hole for all shifted labels (X i − q). -/
def shiftedHole (X : Ω → ι → ℝ) (S : Finset ℝ) (D : ℝ) : Set Ω :=
  {ω | ∀ i, ∀ q ∈ S, D < |X ω i - q|}

/-- It suffices to use one center, so no bound on the cardinality of S
is needed here. -/
theorem centered_hole {X : Ω → ι → ℝ} {S : Finset ℝ} {D q : ℝ}
    (hq : q ∈ S) (hD : 2*|q| ≤ D)
    {ω : Ω} (hω : ω ∈ shiftedHole X S D) (i : ι) :
    D/2 < |X ω i| := by
  linarith only [hD,hω i q hq,abs_sub (X ω i) q]

/-- The shape g includes the fixed dilation b in the source. -/
def statistic (X : Ω → ι → ℝ) (g : ℝ → ℝ) (d : ℝ) (ω : Ω) :=
  ∑' i, (1 - (X ω i / d)^2) * g (X ω i / d)

theorem statistic_on_hole {X : Ω → ι → ℝ} {S : Finset ℝ} {D q : ℝ}
    (hq : q ∈ S) (hD : 2*|q| ≤ D) (hpos : 0 < D)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {ω : Ω} (hω : ω ∈ shiftedHole X S D) :
    statistic X g (D/2) ω ≤ 0 := by
  apply tsum_nonpos
  intro i
  apply mul_nonpos_of_nonpos_of_nonneg _ (hg _)
  have hu : 1 ≤ |X ω i / (D/2)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < D/2), one_le_div (by positivity)]
    exact (centered_hole hq hD hω i).le
  have hv := pow_le_pow_left₀ zero_le_one hu 2
  rw [sq_abs, one_pow] at hv
  exact sub_nonpos.mpr hv

/-- The smooth weight and the height parameter are separate. For example,
take the underlying variable to be (t−T)/T, with Lebesgue measure and
I = [0,1]. The weight need only be bounded below on I. -/
def moment (X : Ω → ι → ℝ) (w : Ω → ℝ) (g : ℝ → ℝ) (m d : ℝ) (ω : Ω) :=
  w ω * (statistic X g d ω - d*m)^2

/-- Weighted Chebyshev inequality with d = D/2. -/
theorem hole_chebyshev {X : Ω → ι → ℝ} {S : Finset ℝ} {D q m c : ℝ}
    {w : Ω → ℝ} {g : ℝ → ℝ} {I : Set Ω}
    (hI : μ I ≠ ∞) (hE : MeasurableSet (I ∩ shiftedHole X S D))
    (hq : q ∈ S) (hD : 2*|q| ≤ D) (hpos : 0 < D)
    (hg : ∀ x, 0 ≤ g x) (hm : 0 < m) (hc : 0 < c)
    (hw : ∀ ω, 0 ≤ w ω) (hl : ∀ ω ∈ I, c ≤ w ω)
    (hi : Integrable (moment X w g m (D/2)) μ) :
    μ.real (I ∩ shiftedHole X S D) * (c * (D/2*m)^2) ≤
      ∫ ω, moment X w g m (D/2) ω ∂μ := by
  apply event_bound hE (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left)
    (lt_top_iff_ne_top.mpr hI))) hi (fun ω => mul_nonneg (hw ω) (sq_nonneg _))
  intro ω hω
  apply mul_le_mul (hl ω hω.1) _ (sq_nonneg _) (hw ω)
  have hs := statistic_on_hole hq hD hpos hg hω.2
  have hp : 0 < D/2*m := by positivity
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hs hp.le]

/-- Page 2, equation (2). The input is a smooth second moment at each
sufficiently large fixed d. The limiting variance V is independent of d. -/
theorem hole_limsup {X : ℝ → Ω → ι → ℝ} {S : Finset ℝ} {m c V : ℝ}
    {w : Ω → ℝ} {g : ℝ → ℝ} {I : Set Ω}
    (hI : μ I ≠ ∞) (hE : ∀ T D, MeasurableSet (I ∩ shiftedHole (X T) S D))
    (hS : S.Nonempty) (hg : ∀ x, 0 ≤ g x) (hm : 0 < m) (hc : 0 < c)
    (hw : ∀ ω, 0 ≤ w ω) (hl : ∀ ω ∈ I, c ≤ w ω)
    (hM : ∀ᶠ d : ℝ in atTop,
      (∀ᶠ T : ℝ in atTop, Integrable (moment (X T) w g m d) μ) ∧
      Tendsto (fun T => ∫ ω, moment (X T) w g m d ω ∂μ) atTop (𝓝 V)) :
    ∀ᶠ D : ℝ in atTop,
      limsup (fun T => μ.real (I ∩ shiftedHole (X T) S D)) atTop ≤
        (4*(V+1)/(c*m^2)) * (D^2)⁻¹ := by
  obtain ⟨q,hq⟩ := hS
  have ht : Tendsto (fun D : ℝ => D/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hM, eventually_ge_atTop (2*|q|),
    eventually_gt_atTop (0:ℝ)] with D hd hD hp
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  filter_upwards [hd.1,hd.2.eventually (gt_mem_nhds (show V < V+1 by linarith))]
    with T hi hb
  have hmom := hole_chebyshev hI (hE T D) hq hD hp hg hm hc hw hl hi
  apply (mul_le_mul_iff_left₀ (show 0 < c * (D/2*m)^2 by positivity)).mp
  refine (hmom.trans hb.le).trans_eq ?_
  field_simp
  <;> ring

/-- The sine void determinant bound gives the same inverse-square estimate
for the simultaneous shifted hole. -/
theorem sine_hole [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty)
    (hvoid : ∀ d : ℝ, 0 < d → μ.real {ω | ∀ i, d < |X ω i|} ≤ exp (-2*d)) :
    ∀ᶠ D : ℝ in atTop, μ.real (shiftedHole X S D) ≤ 4 * (D^2)⁻¹ := by
  obtain ⟨q,hq⟩ := hS
  filter_upwards [eventually_ge_atTop (2*|q|),eventually_gt_atTop (0:ℝ)] with D hD hp
  have hs : shiftedHole X S D ⊆ {ω | ∀ i, D/2 < |X ω i|} :=
    fun _ hω i => centered_hole hq hD hω i
  apply ((measureReal_mono hs).trans (hvoid (D/2) (by positivity))).trans
  have hh : D/2 ≤ exp (D/2) := by linarith [Real.add_one_le_exp (D/2)]
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  rw [show -2*(D/2) = -D by ring, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [sq (exp _), ← Real.exp_add, add_halves] at hu
  linarith

end RiemannResearch.Analysis.MellinSampleTails
