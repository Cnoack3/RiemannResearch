import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact cancellation in the centered jump kernel

The folded Nyman cell formula in `NYMAN_FOLDED_SPECTRUM.md` uses
`min a b - a * b`, the covariance of the centered indicators
`1_{u < a} - a` and `1_{u < b} - b` on the unit interval.

This module proves the finite algebra underlying that formula: paired-jump
cancellation, reflection parity, local moment cancellation, and the exact
negative covariance between disjoint jump intervals. The integral representation
is proved separately in `CenteredJumpIntegral`. Neither module supplies
these local moment hypotheses for the actual Nyman coefficients.
The two global homogeneous grid moments do not imply the local hypotheses.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.CenteredJumpKernel

def kernel (a b : ℝ) : ℝ := min a b - a * b

theorem kernel_comm (a b : ℝ) : kernel a b = kernel b a := by
  simp only [kernel, min_comm, mul_comm]

theorem kernel_self (a : ℝ) : kernel a a = a * (1 - a) := by
  simp only [kernel, min_self]
  ring

theorem kernel_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 ≤ kernel a b := by
  rcases le_total a b with hab | hba
  · rw [kernel, min_eq_left hab]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb')]
  · rw [kernel, min_eq_right hba]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr ha')]

theorem kernel_le_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kernel a b ≤ 1 / 4 := by
  rcases le_total a b with hab | hba
  · rw [kernel, min_eq_left hab]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hab), sq_nonneg (a - 1 / 2)]
  · rw [kernel, min_eq_right hba]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hba), sq_nonneg (b - 1 / 2)]

/-- The distance-kernel decomposition isolates both low-rank moments. -/
theorem kernel_distance (a b : ℝ) :
    kernel a b = (a + b - |a - b|) / 2 - a * b := by
  rcases le_total a b with hab | hba
  · simp only [kernel, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · simp only [kernel, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- Cancel a jump against another jump before taking absolute values.
For points in [0,1] this is exactly the squared L2 distance. -/
theorem pair_cancellation (a b : ℝ) :
    kernel a a + kernel b b - 2 * kernel a b =
      |a - b| * (1 - |a - b|) := by
  rcases le_total a b with hab | hba
  · simp only [kernel, min_self, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · simp only [kernel, min_self, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

theorem pair_cancellation_le_distance (a b : ℝ) :
    kernel a a + kernel b b - 2 * kernel a b ≤ |a - b| := by
  rw [pair_cancellation]
  nlinarith only [sq_nonneg |a - b|]

theorem pair_cancellation_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ kernel a a + kernel b b - 2 * kernel a b := by
  rw [pair_cancellation]
  have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hab)

theorem kernel_reflect (a b : ℝ) : kernel (1 - a) (1 - b) = kernel a b := by
  rcases le_total a b with hab | hba
  · have h : 1 - b ≤ 1 - a := by linarith
    simp only [kernel, min_eq_right h, min_eq_left hab]
    ring
  · have h : 1 - a ≤ 1 - b := by linarith
    simp only [kernel, min_eq_left h, min_eq_right hba]
    ring

theorem kernel_reflect_cross (a b : ℝ) :
    kernel (1 - a) b = kernel a (1 - b) := by
  have h := kernel_reflect a (1 - b)
  rw [show 1 - (1 - b) = b by ring] at h
  exact h

theorem kernel_cross {a b : ℝ} (hab : a + b ≤ 1) :
    kernel a (1 - b) = a * b := by
  rw [kernel, min_eq_left (by linarith : a ≤ 1 - b)]
  ring

/-- Opposite reflection parities are exactly orthogonal. -/
theorem mixed_reflection_zero (a b : ℝ) :
    kernel a b - kernel a (1 - b) + kernel (1 - a) b -
      kernel (1 - a) (1 - b) = 0 := by
  rw [kernel_reflect_cross, kernel_reflect]
  ring

/-- The plus pair has the Brownian minimum kernel on the half interval. -/
theorem plus_reflection_gram {a b : ℝ} (hab : a + b ≤ 1) :
    kernel a b + kernel a (1 - b) + kernel (1 - a) b +
      kernel (1 - a) (1 - b) = 2 * min a b := by
  have hc : kernel (1 - a) b = a * b :=
    (kernel_reflect_cross a b).trans (kernel_cross hab)
  rw [kernel_cross hab, hc, kernel_reflect]
  unfold kernel
  ring

/-- The minus pair has the Brownian bridge kernel on the half interval. -/
theorem minus_reflection_gram {a b : ℝ} (hab : a + b ≤ 1) :
    kernel a b - kernel a (1 - b) - kernel (1 - a) b +
      kernel (1 - a) (1 - b) = 2 * (min a b - 2 * a * b) := by
  have hc : kernel (1 - a) b = a * b :=
    (kernel_reflect_cross a b).trans (kernel_cross hab)
  rw [kernel_cross hab, hc, kernel_reflect]
  unfold kernel
  ring

/-- Splitting each pair into equal and opposite coefficients removes the
mixed parity terms before taking any estimates. -/
theorem reflection_block {a b : ℝ} (hab : a + b ≤ 1) (u v w z : ℝ) :
    u * w * kernel a b + u * z * kernel a (1 - b) +
      v * w * kernel (1 - a) b + v * z * kernel (1 - a) (1 - b) =
      (u + v) * (w + z) / 2 * min a b +
        (u - v) * (w - z) / 2 * (min a b - 2 * a * b) := by
  have hc : kernel (1 - a) b = a * b :=
    (kernel_reflect_cross a b).trans (kernel_cross hab)
  rw [kernel_cross hab, hc, kernel_reflect]
  unfold kernel
  ring

section FiniteMoments

variable {ι : Type*}

def mass (s : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ s, w i

def firstMoment (s : Finset ι) (a w : ι → ℝ) : ℝ := ∑ i ∈ s, w i * a i

def gram (s : Finset ι) (a w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * kernel (a i) (a j)

def distanceForm (s : Finset ι) (a w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * |a i - a j|

private theorem sum_separable (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * g j) = (∑ i ∈ s, f i) * (∑ j ∈ s, g j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

/-- Local zeroth and first moments are the entire low-rank part of the
centered jump Gram form; the signed distance form is retained exactly. -/
theorem gram_eq_moments (s : Finset ι) (a w : ι → ℝ) :
    gram s a w = mass s w * firstMoment s a w - firstMoment s a w ^ 2 -
      distanceForm s a w / 2 := by
  have hp (i j : ι) :
      w i * w j * kernel (a i) (a j) =
        ((w i * a i) * w j + w i * (w j * a j) -
          w i * w j * |a i - a j|) / 2 - (w i * a i) * (w j * a j) := by
    rw [kernel_distance]
    ring
  unfold gram mass firstMoment distanceForm
  simp_rw [hp]
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [sum_separable s (fun i => w i * a i) w,
    sum_separable s w (fun i => w i * a i),
    sum_separable s (fun i => w i * a i) (fun i => w i * a i)]
  ring

theorem gram_zero_mass (s : Finset ι) (a w : ι → ℝ) (h : mass s w = 0) :
    gram s a w = -(firstMoment s a w ^ 2) - distanceForm s a w / 2 := by
  rw [gram_eq_moments, h]
  ring

theorem gram_two_moments (s : Finset ι) (a w : ι → ℝ)
    (h₀ : mass s w = 0) (h₁ : firstMoment s a w = 0) :
    gram s a w = -(distanceForm s a w / 2) := by
  rw [gram_eq_moments, h₀, h₁]
  ring

end FiniteMoments

/-- Covariance of two paired jumps. -/
def intervalKernel (a b c d : ℝ) : ℝ :=
  kernel a c - kernel a d - kernel b c + kernel b d

theorem intervalKernel_comm (a b c d : ℝ) :
    intervalKernel a b c d = intervalKernel c d a b := by
  unfold intervalKernel
  linarith only [kernel_comm a c, kernel_comm a d, kernel_comm b c, kernel_comm b d]

theorem intervalKernel_self {a b : ℝ} (hab : a ≤ b) :
    intervalKernel a b a b = (b - a) * (1 - (b - a)) := by
  unfold intervalKernel
  rw [kernel_comm b a]
  have h := pair_cancellation a b
  rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
  nlinarith only [h]

/-- Two nonoverlapping intervals have negative, generally nonzero,
centered covariance. Dropping this term loses useful cancellation. -/
theorem intervalKernel_disjoint {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    intervalKernel a b c d = -(b - a) * (d - c) := by
  simp only [intervalKernel, kernel, min_eq_left (hab.trans hbc),
    min_eq_left (hab.trans (hbc.trans hcd)), min_eq_left hbc,
    min_eq_left (hbc.trans hcd)]
  ring

section DisjointIntervals

variable {ι : Type*}

def pairedGram (s : Finset ι) (a b w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * intervalKernel (a i) (b i) (a j) (b j)

/-- For disjoint paired-jump intervals, the full signed double sum is a
diagonal energy minus the square of the interval-weighted mean. -/
theorem pairedGram_eq (s : Finset ι) (a b w : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    pairedGram s a b w = (∑ i ∈ s, w i ^ 2 * (b i - a i)) -
      (∑ i ∈ s, w i * (b i - a i)) ^ 2 := by
  classical
  have hk (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      intervalKernel (a i) (b i) (a j) (b j) =
        (if i = j then b i - a i else 0) - (b i - a i) * (b j - a j) := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, intervalKernel_self (hab i hi)]
      ring
    · rw [if_neg hij]
      rcases hdisj i hi j hj hij with h | h
      · rw [intervalKernel_disjoint (hab i hi) h (hab j hj)]
        ring
      · rw [intervalKernel_comm (a i) (b i) (a j) (b j),
          intervalKernel_disjoint (hab j hj) h (hab i hi)]
        ring
  have hp (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      w i * w j * intervalKernel (a i) (b i) (a j) (b j) =
        (if i = j then w i ^ 2 * (b i - a i) else 0) -
          (w i * (b i - a i)) * (w j * (b j - a j)) := by
    rw [hk i hi j hj]
    by_cases hij : i = j
    · subst j
      simp <;> ring
    · simp only [if_neg hij]
      ring
  have hd :
      (∑ i ∈ s, ∑ j ∈ s, if i = j then w i ^ 2 * (b i - a i) else 0) =
        ∑ i ∈ s, w i ^ 2 * (b i - a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · intro hn
      exact (hn hi).elim
  unfold pairedGram
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((if i = j then w i ^ 2 * (b i - a i) else 0) -
          (w i * (b i - a i)) * (w j * (b j - a j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hp i hi j hj
    _ = _ := by
      simp only [Finset.sum_sub_distrib]
      rw [hd, sum_separable s (fun i => w i * (b i - a i))
        (fun i => w i * (b i - a i))]
      ring

theorem pairedGram_le_diagonal (s : Finset ι) (a b w : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    pairedGram s a b w ≤ ∑ i ∈ s, w i ^ 2 * (b i - a i) := by
  rw [pairedGram_eq s a b w hab hdisj]
  exact sub_le_self _ (sq_nonneg _)

end DisjointIntervals

end RiemannResearch.Analysis.CenteredJumpKernel
