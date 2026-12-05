import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Toeplitz positivity for reflected exponential moments

A finite positive weighted family with horizontal and angular coordinates
uᵢ and vᵢ supplies the real moments ∑ wᵢ cosh(k uᵢ) cos(k vᵢ).
Its Toeplitz quadratic form of size at least four times the number of
labels is positive semidefinite exactly when every uᵢ is zero.

Use the four nodes exp(±uᵢ ± i vᵢ). Each term pairs the polynomial value
at a node with its value at the reciprocal conjugate. A single polynomial
interpolating the logarithm of the modulus at every distinct node gives
the exact negative weighted sum of uᵢ². Coincident nodes give the same
prescription automatically. When all uᵢ vanish the form is a sum of
nonnegative weighted squared moduli. The size bound is sufficient and
need not be optimal. The result concerns exact positivity, without a
quantitative lower bound on negative eigenvalues.
-/

noncomputable section
open scoped ComplexConjugate BigOperators
namespace RiemannResearch.Analysis.FiniteReflectedToeplitz

variable {ι : Type*}

/-- Signed difference of two nonnegative harmonic indices. -/
def gap (j k : ℕ) : ℝ := (j : ℝ) - (k : ℝ)

/-- One real Toeplitz matrix entry from a reflected exponential pair. -/
def harmonic (u v : ℝ) (j k : ℕ) : ℝ :=
  Real.cosh (u * gap j k) * Real.cos (v * gap j k)

/-- The moment matrix from a finite weighted family. -/
def matrix (S : Finset ι) (w u v : ι → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ S, w i * harmonic (u i) (v i) j k

/-- Real part of the quadratic form, tested against arbitrary complex
coefficients. Only the first K coefficients are used. -/
def quadratic (K : ℕ) (c : ℕ → ℂ) (M : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, (c j * conj (c k)).re * M j k

/-- For a real symmetric matrix this is positive semidefiniteness. -/
def Positive (K : ℕ) (M : ℕ → ℕ → ℝ) : Prop := ∀ c : ℕ → ℂ, 0 ≤ quadratic K c M

private theorem quadratic_matrix (K : ℕ) (c : ℕ → ℂ) (S : Finset ι) (w u v : ι → ℝ) :
    quadratic K c (matrix S w u v) = ∑ i ∈ S, w i * quadratic K c (harmonic (u i) (v i)) := by
  unfold quadratic matrix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private def node (u v : ℝ) : ℂ := Complex.exp ⟨u,v⟩

private theorem node_pow_mul (u v : ℝ) (j k : ℕ) :
    node u v ^ j * conj (node (-u) v ^ k) = node (u * gap j k) (v * gap j k) := by
  unfold node
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,gap] <;> ring

private def evaluate (K : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range K, c j * z ^ j

private def paired (K : ℕ) (c : ℕ → ℂ) (u v : ℝ) : ℝ :=
  (evaluate K c (node u v) * conj (evaluate K c (node (-u) v))).re

private theorem paired_expand (K : ℕ) (c : ℕ → ℂ) (u v : ℝ) :
    paired K c u v = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      ((c j * conj (c k)) * node (u * gap j k) (v * gap j k)).re := by
  unfold paired evaluate
  rw [map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,map_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← node_pow_mul]
  congr 1
  ring

private theorem four_nodes (a : ℂ) (u v : ℝ) :
    a.re * (Real.cosh u * Real.cos v) * 4 =
      (a * node u v).re + (a * node (-u) v).re +
      (a * node u (-v)).re + (a * node (-u) (-v)).re := by
  simp only [node,Complex.mul_re,Complex.exp_re,Complex.exp_im,
    Real.cos_neg,Real.sin_neg,Real.cosh_eq]
  ring

private theorem quadratic_four (K : ℕ) (c : ℕ → ℂ) (u v : ℝ) :
    quadratic K c (harmonic u v) * 4 =
      paired K c u v + paired K c (-u) v + paired K c u (-v) + paired K c (-u) (-v) := by
  unfold quadratic
  simp only [paired_expand,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simpa only [harmonic,neg_mul] using four_nodes (c j * conj (c k)) (u * gap j k) (v * gap j k)

private theorem paired_zero_nonneg (K : ℕ) (c : ℕ → ℂ) (v : ℝ) : 0 ≤ paired K c 0 v := by
  unfold paired
  rw [neg_zero,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem quadratic_zero_nonneg (K : ℕ) (c : ℕ → ℂ) (v : ℝ) :
    0 ≤ quadratic K c (harmonic 0 v) := by
  have h := quadratic_four K c 0 v
  simp only [neg_zero] at h
  linarith only [h,paired_zero_nonneg K c v,paired_zero_nonneg K c (-v)]

private def sites (S : Finset ι) (u v : ι → ℝ) : Finset ℂ :=
  S.image (fun i => node (u i) (v i)) ∪ S.image (fun i => node (-(u i)) (v i)) ∪
  S.image (fun i => node (u i) (-(v i))) ∪ S.image (fun i => node (-(u i)) (-(v i)))

private theorem sites_card_le (S : Finset ι) (u v : ι → ℝ) : (sites S u v).card ≤ 4 * S.card := by
  let a := S.image (fun i => node (u i) (v i))
  let b := S.image (fun i => node (-(u i)) (v i))
  let c := S.image (fun i => node (u i) (-(v i)))
  let d := S.image (fun i => node (-(u i)) (-(v i)))
  have ha : a.card ≤ S.card := Finset.card_image_le
  have hb : b.card ≤ S.card := Finset.card_image_le
  have hc : c.card ≤ S.card := Finset.card_image_le
  have hd : d.card ≤ S.card := Finset.card_image_le
  have h₁ := Finset.card_union_le a b
  have h₂ := Finset.card_union_le (a ∪ b) c
  have h₃ := Finset.card_union_le (a ∪ b ∪ c) d
  change (a ∪ b ∪ c ∪ d).card ≤ 4 * S.card
  omega

/-- Simultaneous interpolation with K coefficients also works for K = 0
when the interpolation set is empty. -/
private theorem interpolate_eval (s : Finset ℂ) {K : ℕ} (hs : s.card ≤ K) (f : ℂ → ℂ) :
    ∃ c : ℕ → ℂ, ∀ z ∈ s, evaluate K c z = f z := by
  classical
  let p := Lagrange.interpolate s id f
  have hi : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := fun _ _ _ _ h => h
  have hd : p.degree < (K : WithBot ℕ) := lt_of_lt_of_le
    (Lagrange.degree_interpolate_lt f hi) (by exact_mod_cast hs)
  refine ⟨p.coeff,?_⟩
  intro z hz
  have he : p.eval z = f z := Lagrange.eval_interpolate_at_node f hi hz
  rw [← he]
  by_cases hp : p = 0
  · simp [hp,evaluate]
  exact (Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hp).mpr hd) z).symm

private theorem log_norm_node (u v : ℝ) : Real.log ‖node u v‖ = u := by
  rw [node,Complex.norm_exp,Real.log_exp]

private theorem witness_single (K : ℕ) (c : ℕ → ℂ) (u v : ℝ)
    (h₁ : evaluate K c (node u v) = (u : ℂ))
    (h₂ : evaluate K c (node (-u) v) = ((-u : ℝ) : ℂ))
    (h₃ : evaluate K c (node u (-v)) = (u : ℂ))
    (h₄ : evaluate K c (node (-u) (-v)) = ((-u : ℝ) : ℂ)) :
    quadratic K c (harmonic u v) = -(u^2) := by
  have h := quadratic_four K c u v
  simp only [paired,neg_neg,h₁,h₂,h₃,h₄,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_re] at h
  nlinarith only [h]

/-- Interpolation gives an exact negative-square witness, even with
collisions between sites and with zero labels. -/
theorem quadratic_witness (S : Finset ι) (w u v : ι → ℝ) {K : ℕ} (hK : 4 * S.card ≤ K) :
    ∃ c : ℕ → ℂ, quadratic K c (matrix S w u v) = -(∑ i ∈ S, w i * (u i)^2) := by
  classical
  obtain ⟨c,hc⟩ := interpolate_eval (sites S u v) ((sites_card_le S u v).trans hK)
    (fun z => (Real.log ‖z‖ : ℂ))
  have he (x y : ℝ) (h : node x y ∈ sites S u v) : evaluate K c (node x y) = (x : ℂ) := by
    rw [hc _ h,log_norm_node]
  refine ⟨c,?_⟩
  rw [quadratic_matrix,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : node (u i) (v i) ∈ sites S u v :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  have h₂ : node (-(u i)) (v i) ∈ sites S u v :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  have h₃ : node (u i) (-(v i)) ∈ sites S u v :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  have h₄ : node (-(u i)) (-(v i)) ∈ sites S u v :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  rw [witness_single K c (u i) (v i) (he _ _ h₁) (he _ _ h₂) (he _ _ h₃) (he _ _ h₄),mul_neg]

theorem positive_of_horizontal_zero (S : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hu : ∀ i ∈ S, u i = 0) (K : ℕ) : Positive K (matrix S w u v) := by
  intro c
  rw [quadratic_matrix]
  apply Finset.sum_nonneg
  intro i hi
  rw [hu i hi]
  exact mul_nonneg (hw i hi) (quadratic_zero_nonneg K c (v i))

/-- Finite reflected moment positivity determines horizontal criticality.
No estimate on angular spacings is required. -/
theorem positive_iff_horizontal_zero (S : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) {K : ℕ} (hK : 4 * S.card ≤ K) :
    Positive K (matrix S w u v) ↔ ∀ i ∈ S, u i = 0 := by
  classical
  constructor
  · intro hp i hi
    obtain ⟨c,hc⟩ := quadratic_witness S w u v hK
    have hl := hp c
    rw [hc] at hl
    have hsingle : w i * (u i)^2 ≤ ∑ t ∈ S, w t * (u t)^2 :=
      Finset.single_le_sum (f := fun t => w t * (u t)^2)
        (fun t ht => mul_nonneg (hw t ht).le (sq_nonneg _)) hi
    by_contra hne
    have hpos := mul_pos (hw i hi) (sq_pos_of_ne_zero hne)
    linarith only [hl,hsingle,hpos]
  · intro h
    exact positive_of_horizontal_zero S w u v (fun i hi => (hw i hi).le) h K

#print axioms quadratic_witness
#print axioms positive_iff_horizontal_zero

end RiemannResearch.Analysis.FiniteReflectedToeplitz
