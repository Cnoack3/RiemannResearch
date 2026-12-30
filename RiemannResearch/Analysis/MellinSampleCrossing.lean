import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrated crossings and the sign primitive

Following *Mellin sampling at zeta ordinates*, page 6. We isolate the
angular Jensen bound, area formula and chain rule as analytic inputs.
-/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleCrossing

/-- A choice of sign at zero that tracks strict positivity. Isolated zeros
do not affect any of the Lebesgue integrals. -/
def signTest (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem abs_signTest (x : ℝ) : |signTest x| = 1 := by
  unfold signTest
  split <;> simp

theorem measurable_signTest : Measurable signTest :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

/-- The triangular wave. -/
def primitive (t : ℝ) : ℝ := Real.arcsin (Real.sin t)

theorem periodic_primitive : Function.Periodic primitive (2 * π) :=
  fun t => by simp [primitive, Real.sin_add_two_pi]

theorem oscillation (x y : ℝ) : |primitive x - primitive y| ≤ π := by
  unfold primitive
  exact abs_sub_le_iff.mpr ⟨by linarith [Real.arcsin_le_pi_div_two (sin x),
    Real.neg_pi_div_two_le_arcsin (sin y)],
    by linarith [Real.arcsin_le_pi_div_two (sin y),
      Real.neg_pi_div_two_le_arcsin (sin x)]⟩

theorem primitive_derivative {t : ℝ} (ht : cos t ≠ 0) :
    HasDerivAt primitive (signTest (cos t)) t := by
  have hs : sin t ^ 2 < 1 := by linarith [sq_pos_of_ne_zero ht, sin_sq_add_cos_sq t]
  have hm : sin t ≠ -1 := by intro h; rw [h] at hs; norm_num at hs
  have hp : sin t ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have h := (Real.hasDerivAt_arcsin hm hp).comp t (Real.hasDerivAt_sin t)
  rw [show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t],
    Real.sqrt_sq_eq_abs] at h
  have he : 1 / |cos t| * cos t = signTest (cos t) := by
    rcases lt_or_gt_of_ne ht with hn | hn
    · rw [abs_of_neg hn, signTest, if_neg hn.not_gt]
      field_simp
    · rw [abs_of_pos hn, signTest, if_pos hn]
      field_simp
  rwa [he] at h

theorem sign_integral (F : ℝ → ℝ) (hf : Measurable F) {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioc 0 R, signTest (F t)) =
      2 * volume.real {t | t ∈ Ioc 0 R ∧ 0 < F t} - R := by
  let s := {t | 0 < F t}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  have ha : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 R) := integrableOn_const (by simp)
  have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 R) := integrableOn_const (by simp)
  have he : (fun t => signTest (F t)) =
      (fun t => s.indicator (fun _ => (2 : ℝ)) t - 1) := by
    funext t
    by_cases h : 0 < F t
    · rw [indicator_of_mem (show t ∈ s from h), signTest, if_pos h]
      norm_num
    · rw [indicator_of_notMem (show t ∉ s from h), signTest, if_neg h]
      norm_num
  rw [he, integral_sub (ha.indicator hs) hb, setIntegral_indicator hs,
    setIntegral_const, setIntegral_const, Real.volume_real_Ioc]
  simp only [smul_eq_mul, sub_zero, max_eq_left hR.le, mul_one]
  exact congrArg (fun a => a - R) (mul_comm _ _)

/-- Half-open pieces between consecutive zeros. Their endpoints may
include zeros, since a finite set does not change the integrals. The phases
at the two ends mean the corresponding one-sided limits. -/
structure Pieces where
  index : Finset ℕ
  left : ℕ → ℝ
  right : ℕ → ℝ
  argLeft : ℕ → ℝ
  argRight : ℕ → ℝ
  speed : ℕ → ℝ → ℝ
  zeros : ℕ

namespace Pieces
variable (p : Pieces)

def segment (i : ℕ) : Set ℝ := Ioc (p.left i) (p.right i)
def balance (F : ℝ → ℝ) (i : ℕ) := ∫ t in p.segment i, signTest (F t)
def variation (i : ℕ) := ∫ t in p.segment i, |p.speed i t|
def correction (F : ℝ → ℝ) (i : ℕ) :=
  ∫ t in p.segment i, signTest (F t) * p.speed i t

def endpoint (B : ℝ) (i : ℕ) :=
  primitive (B * p.right i + p.argRight i) - primitive (B * p.left i + p.argLeft i)

/-- Geometric and calculus data for one radius. The last field is the
integrated chain rule on each nonzero component. -/
structure Valid (F : ℝ → ℝ) (B R : ℝ) : Prop where
  disjoint : (↑p.index : Set ℕ).PairwiseDisjoint p.segment
  cover : (⋃ i ∈ p.index, p.segment i) = Ioc 0 R
  card : p.index.card ≤ p.zeros + 1
  chain : ∀ i ∈ p.index, p.endpoint B i = B * p.balance F i + p.correction F i

variable {p} {B R : ℝ} {F : ℝ → ℝ}

theorem correction_le (p : Pieces) (F : ℝ → ℝ) (i : ℕ) :
    |p.correction F i| ≤ p.variation i := by
  apply (abs_integral_le_integral_abs).trans
  simp only [variation, abs_mul, abs_signTest, one_mul, le_refl]

theorem balance_le (h : p.Valid F B R) {i : ℕ} (hi : i ∈ p.index) :
    |B * p.balance F i| ≤ π + p.variation i := by
  rw [← sub_eq_iff_eq_add.mpr (h.chain i hi)]
  apply (abs_sub _ _).trans
  exact add_le_add (oscillation _ _) (p.correction_le F i)


theorem sum_balance (hf : Measurable F) (h : p.Valid F B R) :
    ∑ i ∈ p.index, p.balance F i = ∫ t in Ioc 0 R, signTest (F t) := by
  rw [← h.cover]
  symm
  refine integral_biUnion_finset p.index (fun _ _ => measurableSet_Ioc) h.disjoint ?_
  intro i _
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (p.segment i) := by
    unfold segment
    exact integrableOn_const (by simp)
  refine Integrable.mono' hi (measurable_signTest.comp hf).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_signTest]

theorem endpoint_bound (hf : Measurable F) (h : p.Valid F B R) :
    |B * (∫ t in Ioc 0 R, signTest (F t))| ≤
      π + (∑ i ∈ p.index, p.variation i) + π * p.zeros := by
  rw [← sum_balance hf h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs := Finset.sum_le_sum (s := p.index) (fun _ hi => balance_le h hi)
  apply hs.trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : (p.index.card : ℝ) ≤ (p.zeros : ℝ) + 1 := by exact_mod_cast h.card
  linarith only [mul_le_mul_of_nonneg_left hc Real.pi_pos.le]

end Pieces

/-- Number of contacts integrated over all unoriented directions. -/
def integrated (N : ℝ → ℝ) := ∫ α in Ioo 0 π, N α

theorem reflection (N : ℝ → ℝ) :
    (∫ α in Ioo 0 π, N (π - α)) = integrated N := by
  simp only [integrated, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero]

/-- The contribution from the negative half-line has the reflected angle.
The Jensen input is allowed to fail on a null set of angles. -/
theorem integrated_le {N offset : ℝ → ℝ} {a R t₀ : ℝ}
    (hN : Measurable N) (hn : ∀ α, 0 ≤ N α)
    (ho : IntegrableOn offset (Ioo 0 π))
    (hj : ∀ᵐ α ∂volume.restrict (Ioo 0 π),
      N α + N (π - α) ≤ 2 * Real.exp 1 * a * (R + |t₀| + 1) / π + offset α) :
    IntegrableOn N (Ioo 0 π) ∧
    integrated N ≤ Real.exp 1 * a * R +
      (Real.exp 1 * a * (|t₀| + 1) + integrated offset / 2) := by
  let C := 2 * Real.exp 1 * a * (R + |t₀| + 1) / π
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioo 0 π) := integrableOn_const (by simp)
  have hm := Integrable.add hc ho
  have h₁ : IntegrableOn N (Ioo 0 π) := by
    refine Integrable.mono' hm hN.aestronglyMeasurable ?_
    filter_upwards [hj] with α h
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact le_trans (le_add_of_nonneg_right (hn _)) h
  refine ⟨h₁, ?_⟩
  have h₂ : IntegrableOn (fun α => N (π - α)) (Ioo 0 π) := by
    refine Integrable.mono' hm (hN.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hj] with α h
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact le_trans (le_add_of_nonneg_left (hn _)) h
  have h := integral_mono_ae (Integrable.add h₁ h₂) hm hj
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₂, reflection, integral_add hc ho, setIntegral_const,
    Real.volume_real_Ioo, sub_zero, max_eq_left Real.pi_pos.le, smul_eq_mul] at h
  have hC : π * C = 2 * Real.exp 1 * a * (R + |t₀| + 1) := by
    unfold C
    field_simp [Real.pi_pos.ne']
  rw [hC] at h
  unfold integrated at *
  linarith


/-- Each nonzero interval contributes its line-crossing multiplicity by
the area formula. Each real zero contributes a contact in every direction. -/
structure Area (p : Pieces) (N : ℝ → ℝ) : Prop where
  pieces : ∃ lines : ℕ → ℝ → ℝ,
    (∀ i ∈ p.index, IntegrableOn (lines i) (Ioo 0 π) ∧
      integrated (lines i) = p.variation i) ∧
    ∀ᵐ α ∂volume.restrict (Ioo 0 π), (∑ i ∈ p.index, lines i α) + p.zeros ≤ N α

theorem area_le {p : Pieces} {N : ℝ → ℝ} (h : Area p N)
    (hN : IntegrableOn N (Ioo 0 π)) :
    (∑ i ∈ p.index, p.variation i) + π * p.zeros ≤ integrated N := by
  obtain ⟨lines, hi, hc⟩ := h.pieces
  have hu : IntegrableOn (fun α => ∑ i ∈ p.index, lines i α) (Ioo 0 π) :=
    integrable_finsetSum _ (fun i h => (hi i h).1)
  have hz : IntegrableOn (fun _ : ℝ => (p.zeros : ℝ)) (Ioo 0 π) := integrableOn_const (by simp)
  have htot := integral_mono_ae (Integrable.add hu hz) hN hc
  simp only [Pi.add_apply] at htot
  rw [integral_add hu hz, integral_finsetSum _ (fun i h => (hi i h).1),
    setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left Real.pi_pos.le,
    smul_eq_mul] at htot
  have he : (∑ i ∈ p.index, integrated (lines i)) = ∑ i ∈ p.index, p.variation i :=
    Finset.sum_congr rfl (fun i h => (hi i h).2)
  rw [← he]
  exact htot


/-- The angular majorant is the Jensen estimate for the full symmetric
interval. Its logarithmic offset must be integrable and independent of R. -/
structure Inputs (F : ℝ → ℝ) (carrier bandHalf : ℝ) : Prop where
  measurable : Measurable F
  data : ∃ (t₀ : ℝ) (offset : ℝ → ℝ) (N : ℝ → ℝ → ℝ),
    IntegrableOn offset (Ioo 0 π) ∧ ∀ᶠ R : ℝ in atTop,
    Measurable (N R) ∧ (∀ α, 0 ≤ N R α) ∧
    (∀ᵐ α ∂volume.restrict (Ioo 0 π), N R α + N R (π - α) ≤
      2 * Real.exp 1 * bandHalf * (R + |t₀| + 1) / π + offset α) ∧
    ∃ p : Pieces, p.Valid F carrier R ∧ Area p (N R)

/-- The two crossing inequalities in the one-sided sampling criterion.
The absolute value gives the corresponding upper length bound as well. -/
theorem crossings_abs {F : ℝ → ℝ} {carrier bandHalf : ℝ}
    (lengthRatio : (ℝ → ℝ) → ℝ → ℝ)
    (hdef : ∀ R, lengthRatio F R = volume.real {u | u ∈ Ioc 0 R ∧ 0 < F u} / R)
    (h : Inputs F carrier bandHalf) :
    ∃ V : ℝ → ℝ, ∃ K : ℝ, ∀ᶠ R : ℝ in atTop,
      |carrier * (1 - 2 * lengthRatio F R)| ≤ (π + V R) / R ∧
      V R ≤ Real.exp 1 * bandHalf * R + K := by
  obtain ⟨t₀, offset, N, ho, he⟩ := h.data
  refine ⟨fun R => integrated (N R),
    Real.exp 1 * bandHalf * (|t₀| + 1) + integrated offset / 2, ?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with R hdata hR
  obtain ⟨hm, hn, hj, p, hp, ha⟩ := hdata
  obtain ⟨hi, hu⟩ := integrated_le hm hn ho hj
  refine ⟨?_, hu⟩
  have hsign := Pieces.endpoint_bound h.measurable hp
  have hv := area_le ha hi
  rw [sign_integral F h.measurable hR] at hsign
  have heq (x : ℝ) : |x| * R = |x * R| := by rw [abs_mul, abs_of_pos hR]
  rw [le_div_iff₀ hR, hdef, heq]
  rw [show carrier *
      (1 - 2 * (volume.real {u | u ∈ Ioc 0 R ∧ 0 < F u} / R)) * R =
      -(carrier * (2 * volume.real {u | u ∈ Ioc 0 R ∧ 0 < F u} - R)) by
        field_simp
        ring, abs_neg]
  linarith only [hsign, hv]

theorem crossings {F : ℝ → ℝ} {carrier bandHalf : ℝ}
    (lengthRatio : (ℝ → ℝ) → ℝ → ℝ)
    (hdef : ∀ R, lengthRatio F R = volume.real {u | u ∈ Ioc 0 R ∧ 0 < F u} / R)
    (h : Inputs F carrier bandHalf) :
    ∃ V : ℝ → ℝ, ∃ K : ℝ, ∀ᶠ R : ℝ in atTop,
      carrier * (1 - 2 * lengthRatio F R) ≤ (π + V R) / R ∧
      V R ≤ Real.exp 1 * bandHalf * R + K := by
  obtain ⟨V, K, hv⟩ := crossings_abs lengthRatio hdef h
  exact ⟨V, K, hv.mono fun _ hR => ⟨(le_abs_self _).trans hR.1, hR.2⟩⟩

end RiemannResearch.Analysis.MellinSampleCrossing
