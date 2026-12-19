import RiemannResearch.Analysis.AlternatingGaps
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum

/-! # Signed pair integrals for moving tests
Use the active interior rank for disconnected tests. The one-interval
specialization has a fixed rank difference and a triangular weight.
-/

noncomputable section
open MeasureTheory Finset
namespace RiemannResearch.Analysis.AlternatingGaps

variable {Ω : Type*}

def active (C : ℝ → Set Ω) (t : Ω) (x : ℝ) : ℝ :=
  (C x).indicator (fun _ => (1 : ℝ)) t

def bit (C : ℝ → Set Ω) (t : Ω) (x : ℝ) := 1 - 2 * active C t x

def parity (s : Finset ℝ) (C : ℝ → Set Ω) (t : Ω) := ∏ x ∈ s, bit C t x

def pairTerm (s : Finset ℝ) (C : ℝ → Set Ω) (x y : ℝ) (t : Ω) :=
  active C t x * active C t y * parity (middle s x y) C t

theorem bit_eq (C : ℝ → Set Ω) (t : Ω) (x : ℝ) [Decidable (t ∈ C x)] :
    bit C t x = if t ∈ C x then (-1 : ℝ) else 1 := by
  by_cases h : t ∈ C x <;> norm_num [bit, active, h]

theorem parity_eq (s : Finset ℝ) (C : ℝ → Set Ω) (t : Ω)
    [DecidablePred (fun x => t ∈ C x)] :
    parity s C t = (-1 : ℝ)^(s.filter (fun x => t ∈ C x)).card := by
  unfold parity
  simp_rw [bit_eq]
  rw [← prod_filter, prod_const]

theorem pair_expansion (s : Finset ℝ) (C : ℝ → Set Ω) (t : Ω) :
    parity s C t - 1 =
      -2 * (∑ x ∈ s, active C t x) +
      4 * ∑ x ∈ s, ∑ y ∈ s with x < y, pairTerm s C x y t := by
  unfold parity
  rw [endpoints, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    unfold bit
    ring
  · refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold pairTerm parity bit
    ring

theorem active_int [MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ → Set Ω}
    (hm : ∀ x, MeasurableSet (C x)) (hf : ∀ x, μ (C x) ≠ ⊤) (x : ℝ) :
    Integrable (fun t => active C t x) μ :=
  (integrable_indicator_iff (hm x)).mpr (integrableOn_const (hf x))

theorem active_abs (C : ℝ → Set Ω) (t : Ω) (x : ℝ) :
    |active C t x| = active C t x ∧ active C t x ≤ 1 := by
  by_cases hx : t ∈ C x <;> simp [active,hx]

theorem parity_abs (s : Finset ℝ) (C : ℝ → Set Ω) (t : Ω) : |parity s C t| = 1 := by
  classical
  rw [parity_eq, abs_pow]
  simp

theorem pair_int [MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ → Set Ω} (s : Finset ℝ)
    (hm : ∀ x, MeasurableSet (C x)) (hf : ∀ x, μ (C x) ≠ ⊤) (x y : ℝ) :
    Integrable (pairTerm s C x y) μ := by
  have ha (z : ℝ) : Measurable (fun t => active C t z) :=
    measurable_const.indicator (hm z)
  have hb (z : ℝ) : Measurable (fun t => bit C t z) :=
    measurable_const.sub (measurable_const.mul (ha z))
  have hp : Measurable (fun t => parity (middle s x y) C t) := by
    unfold parity
    exact Finset.measurable_prod _ fun z _ => hb z
  apply (active_int hm hf x).mono' (((ha x).mul (ha y)).mul hp).aestronglyMeasurable
  filter_upwards with t
  change ‖active C t x * active C t y * parity (middle s x y) C t‖ ≤ active C t x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, parity_abs, mul_one,
    (active_abs C t x).1, (active_abs C t y).1]
  exact mul_le_of_le_one_right ((abs_nonneg _).trans_eq (active_abs C t x).1)
    (active_abs C t y).2

theorem moving_pairs [MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ → Set Ω} (s : Finset ℝ)
    (hm : ∀ x, MeasurableSet (C x)) (hf : ∀ x, μ (C x) ≠ ⊤) :
    (∫ t, parity s C t - 1 ∂μ) =
      -2 * (∑ x ∈ s, μ.real (C x)) +
      4 * ∑ x ∈ s, ∑ y ∈ s with x < y, ∫ t, pairTerm s C x y t ∂μ := by
  have hi (x : ℝ) : Integrable (fun t => ∑ y ∈ s with x < y, pairTerm s C x y t) μ :=
    integrable_finsetSum _ fun y _ => pair_int s hm hf x y
  simp_rw [pair_expansion]
  rw [integral_add ((integrable_finsetSum s fun x _ => active_int hm hf x).const_mul _)
    ((integrable_finsetSum s fun x _ => hi x).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun x _ => active_int hm hf x),
    integral_finsetSum _ (fun x _ => hi x)]
  have he (x : ℝ) : (∫ t, active C t x ∂μ) = μ.real (C x) := by
    unfold active
    rw [integral_indicator (hm x), setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [he, integral_finsetSum _ (fun y _ => pair_int s hm hf _ y)]

/-- For (t,t+h] the admissible positions of t form [x-h,x). -/
def slide (h x : ℝ) := Set.Ico (x-h) x

theorem slide_pair (s : Finset ℝ) (h x y : ℝ) (hxy : x < y) (t : ℝ) :
    pairTerm s (slide h) x y t =
      (Set.Ico (y-h) x).indicator (fun _ => (-1 : ℝ)^(middle s x y).card) t := by
  by_cases ht : t ∈ Set.Ico (y-h) x
  · have hx : t ∈ slide h x := ⟨(sub_le_sub_right hxy.le h).trans ht.1, ht.2⟩
    have hy : t ∈ slide h y := ⟨ht.1, ht.2.trans hxy⟩
    have hm : parity (middle s x y) (slide h) t = (-1 : ℝ)^(middle s x y).card := by
      unfold parity
      rw [← prod_const]
      refine prod_congr rfl fun z hz => ?_
      obtain ⟨hxz,hzy⟩ := (mem_filter.mp hz).2
      have hh : t ∈ slide h z := ⟨(sub_le_sub_right hzy.le h).trans ht.1, ht.2.trans hxz⟩
      simp [bit,active,hh]
      norm_num
    simp [pairTerm, active, hx, hy, ht, hm]
  · rw [Set.indicator_of_notMem ht]
    by_cases hx : t ∈ slide h x
    · have hy : t ∉ slide h y := fun k => ht ⟨k.1, hx.2⟩
      simp [pairTerm, active, hy]
    · simp [pairTerm, active, hx]

theorem triangle (s : Finset ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t, parity s (slide h) t - 1) =
      -2 * (s.card : ℝ) * h +
      4 * ∑ x ∈ s, ∑ y ∈ s with x < y,
        (-1 : ℝ)^(middle s x y).card * max (h - (y-x)) 0 := by
  rw [moving_pairs (μ := volume) s (C := slide h) (fun _ => measurableSet_Ico)
    (fun x => by simp [slide])]
  have hv (x : ℝ) : volume.real (slide h x) = h := by
    rw [slide, Real.volume_real_Ico, sub_sub_cancel, max_eq_left hh]
  simp_rw [hv]
  rw [sum_const, nsmul_eq_mul, mul_assoc (-2 : ℝ)]
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  have he : pairTerm s (slide h) x y =
      (Set.Ico (y-h) x).indicator (fun _ => (-1 : ℝ)^(middle s x y).card) :=
    funext (slide_pair s h x y (mem_filter.mp hy).2)
  rw [he, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico, mul_comm, show x - (y-h) = h - (y-x) by ring]


/-- With the points in increasing order, the exponent is exactly j-i-1. -/
theorem triangle_ordered {n : ℕ} {X : Fin n → ℝ} (hx : StrictMono X)
    {h : ℝ} (hh : 0 ≤ h) :
    (∫ t, parity (univ.image X) (slide h) t - 1) =
      -2 * (n : ℝ) * h +
      4 * ∑ i, ∑ j : Fin n with i < j,
        (-1 : ℝ)^(j.val - i.val - 1) * max (h - (X j - X i)) 0 := by
  have he (i j : Fin n) :
      middle (univ.image X) (X i) (X j) = (Finset.Ioo i j).image X := by
    rw [middle, filter_image]
    congr 1
    ext k
    simp [hx.lt_iff_lt]
  rw [triangle _ hh, card_image_of_injective _ hx.injective, card_univ, Fintype.card_fin,
    sum_image hx.injective.injOn]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [filter_image, sum_image hx.injective.injOn]
  simp only [hx.lt_iff_lt, he, card_image_of_injective _ hx.injective, Fin.card_Ioo]

end RiemannResearch.Analysis.AlternatingGaps
