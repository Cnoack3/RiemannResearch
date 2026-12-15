import RiemannResearch.Analysis.FZSectionCoefficients
import RiemannResearch.Analysis.FZGramDiagonal
import Mathlib.Tactic

/-!
# Signed Gaussian forms under frequency grouping

Test against arbitrary functions of frequency. This allows a sharp window,
including its boundary, just as for the complete Gaussian.
-/

noncomputable section
open scoped Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

namespace FrequencyList
variable {ι κ : Type}

def SameSpectrum (P : FrequencyList ι) (Q : FrequencyList κ) : Prop :=
  ∀ F : ℝ → ℂ, (∑ i ∈ P.support, P.weight i * F (P.freq i)) =
    ∑ j ∈ Q.support, Q.weight j * F (Q.freq j)

theorem SameSpectrum.kernel {P : FrequencyList ι} {Q : FrequencyList κ}
    (h : P.SameSpectrum Q) (K : ℝ → ℝ → ℂ) :
    (∑ i ∈ P.support, ∑ j ∈ P.support,
      P.weight i * conj (P.weight j) * K (P.freq i) (P.freq j)) =
    ∑ i ∈ Q.support, ∑ j ∈ Q.support,
      Q.weight i * conj (Q.weight j) * K (Q.freq i) (Q.freq j) := by
  have h' (x : ℝ) : (∑ j ∈ P.support, conj (P.weight j) * K x (P.freq j)) =
      ∑ j ∈ Q.support, conj (Q.weight j) * K x (Q.freq j) := by
    simpa only [map_sum, map_mul, starRingEnd_self_apply] using
      congrArg (starRingEnd ℂ) (h fun y => conj (K x y))
  simp only [mul_assoc, ← Finset.mul_sum, h']
  exact h (fun x => ∑ j ∈ Q.support, conj (Q.weight j) * K x (Q.freq j))

theorem SameSpectrum.gram_eq {P : FrequencyList ι} {Q : FrequencyList κ}
    (h : P.SameSpectrum Q) (a : ℝ) : P.gram a = Q.gram a :=
  congrArg Complex.re (h.kernel fun x y => ↑(Real.exp (-((x-y)^2 / (4*a)))))

theorem SameSpectrum.near_eq {P : FrequencyList ι} {Q : FrequencyList κ}
    (h : P.SameSpectrum Q) (a S : ℝ) : P.nearGram a S = Q.nearGram a S := by
  have e := h.kernel (fun x y => if (x-y)^2 / (4*a) ≤ 9 * Real.log S then
    ↑(Real.exp (-((x-y)^2 / (4*a)))) else 0)
  simpa only [nearGram, mul_ite, mul_zero] using congrArg Complex.re e

def grouped [DecidableEq κ] (P : FrequencyList ι) (k : ι → κ) (w : κ → ℝ) :
    FrequencyList κ where
  support := P.support.image k
  weight z := ∑ i ∈ P.support with k i = z, P.weight i
  freq := w

theorem same_grouped [DecidableEq κ] (P : FrequencyList ι) (k : ι → κ) (w : κ → ℝ)
    (hw : ∀ i ∈ P.support, P.freq i = w (k i)) :
    P.SameSpectrum (P.grouped k w) := by
  intro F
  have hm : ∀ i ∈ P.support, k i ∈ P.support.image k :=
    fun i hi => Finset.mem_image_of_mem k hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [grouped, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  rw [hw i hi,he]

end FrequencyList

def sectionSpectrum (α : ℝ) (X N : ℕ) : FrequencyList ℕ where
  support := Finset.Icc 1 (4*N*X)
  weight n := sectionCoeff X N n * lineAmplitude n
  freq n := -Real.log n / α

theorem section_spectrum (α : ℝ) (X N : ℕ) :
    ((eulerSpectrum α N).product (taperSpectrum α X)).SameSpectrum (sectionSpectrum α X N) := by
  intro F
  let H (n : ℕ) := lineAmplitude n * F (-Real.log n / α)
  let J (m : ℕ) := ∑ d ∈ Finset.Icc 1 X, taperEntry X d * H (m*d)
  have he (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
      H (m*d) = lineAmplitude m * lineAmplitude d * F (-Real.log m / α + -Real.log d / α) := by
    unfold H lineAmplitude
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Complex.ofReal_add,
      mul_add, Complex.exp_add]
    congr 2
    ring
  have hs : (∑ n ∈ (sectionSpectrum α X N).support,
      (sectionSpectrum α X N).weight n * F ((sectionSpectrum α X N).freq n)) =
      (∑ m ∈ Finset.Icc 1 (4*N), J m) + ∑ k ∈ Finset.Icc 1 N, -4 * J (4*k) := by
    rw [← merge_section_lists N J]
    simp only [sectionSpectrum, mul_assoc, J, Finset.mul_sum]
    simpa only [H, mul_assoc] using (section_pushforward X N H).symm
  rw [hs]
  simp only [FrequencyList.product, Finset.sum_product, eulerSpectrum, taperSpectrum,
    Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, J, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun d hd => ?_
    rw [he _ _ (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hd).1]
    ring
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun d hd => ?_
    have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
    rw [he _ _ (by positivity) (Finset.mem_Icc.mp hd).1]
    ring

def productSpectrum (α : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :=
  (phaseSpectrum v M).product (sectionSpectrum α X N)

theorem product_spectrum (α : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :
    (retainedSpectrum α X N v M).SameSpectrum (productSpectrum α X N v M) := by
  intro F
  simp only [retainedSpectrum, productSpectrum, FrequencyList.product, Finset.sum_product,
    mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg ((phaseSpectrum v M).weight i * ·)
  simpa only [FrequencyList.product, Finset.sum_product, mul_assoc, ← Finset.mul_sum] using
    (section_spectrum α X N (fun x => F ((phaseSpectrum v M).freq i + x)))

theorem product_diagonal (α : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :
    (productSpectrum α X N v M).rawDiagonal =
      (M:ℝ) * ∑ n ∈ Finset.Icc 1 (4*N*X), ‖sectionCoeff X N n‖^2 / n := by
  have hp : (phaseSpectrum v M).rawDiagonal = (M:ℝ) := by
    simp only [FrequencyList.rawDiagonal, phaseSpectrum, fourier_apply, Circle.norm_coe, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [productSpectrum, FrequencyList.diagonal_product, hp]
  apply congrArg ((M:ℝ) * ·)
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [sectionSpectrum, norm_mul, mul_pow, lineAmplitude_sq (Finset.mem_Icc.mp hn).1,
    div_eq_mul_inv]

#print axioms FrequencyList.SameSpectrum.near_eq
#print axioms product_spectrum
#print axioms product_diagonal

end RiemannResearch.Analysis.FZInterval
