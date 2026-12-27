import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.ZetaDirichletKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mellin evolution in the unsquared zeta Gram

Source: the user's prime-power vector space, section 5, and the log-generator
shift argument. The test vector is the integer Dirichlet feature at 1.
Finite sections permit imaginary time without unbounded-domain issues.
-/
noncomputable section
open Finset Matrix
namespace RiemannResearch.Analysis.PrimeShift
open ZetaDirichletKernel

def v (n : ℕ) : ℂ := 1/(n:ℂ)

theorem v_feature (n : ℕ) : v (n+1) = feature 1 n := by
  simp [v, feature_eq_cpow]

theorem v_gram (s : ℂ) (hs : 1 / 2 < s.re) :
    HasSum (fun n => star (v (n+1)) * feature s n) (riemannZeta (1+s)) := by
  simp_rw [v_feature]
  simpa using pair_hasSum 1 s (by norm_num) hs

def weight (n : ℕ) : ℝ := 1 / (n*((n:ℝ)+2))
def ratio (n : ℕ) : ℝ := n/((n:ℝ)+2)

theorem ratio_mem {n : ℕ} (hn : 0 < n) : 0 < ratio n ∧ ratio n < 1 := by
  unfold ratio
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem exp_gap {n : ℕ} (hn : 0 < n) : Real.exp (-gap n) = ratio n := by
  rw [gap_eq hn, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rfl

def U (X : ℕ) (z : ℂ) : Block X :=
  diagonal fun i => Complex.exp (z*(Real.log i.val : ℂ))

def orbit (X : ℕ) (z : ℂ) : Block X := U X z * T X * U X (-z)

theorem orbit_eq (X : ℕ) (z : ℂ) :
    orbit X z = weighted X (fun n => Complex.exp (z*(gap n : ℂ))) := by
  ext i j
  simp only [orbit, U, shift_eq, diagonal_mul, mul_diagonal, weighted, of_apply, column]
  by_cases h : i.val = j.val+2
  · by_cases he : j.val ∈ starts X
    · simp only [h, he, if_true, mul_one, ← Complex.exp_add]
      congr 1
      simp [gap]
      ring
    · simp [he]
  · simp [h]

def observe {X : ℕ} (M : Block X) :=
  ∑ j : Site X, ∑ i : Site X, star (v i.val) * M i j * v j.val

private theorem product (n : ℕ) (w : ℂ) :
    star (v (n+2)) * w * v n = (weight n : ℂ) * w := by
  simp [v, weight, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem observe_eq (X : ℕ) (w : ℕ → ℂ) :
    observe (weighted X w) = ∑ n ∈ starts X, (weight n : ℂ) * w n := by
  have he : ∀ j : Site X,
      (∑ i : Site X, star (v i.val) * weighted X w i j * v j.val) =
      if j.val ∈ starts X then (weight j.val : ℂ) * w j.val else 0 := by
    intro j
    by_cases h : j.val ∈ starts X
    · have hx := (mem_starts X j.val).mp h
      let r : Site X := ⟨j.val+2, by omega⟩
      rw [sum_eq_single r, if_pos h]
      · simpa [weighted, column, h, r] using product j.val (w j.val)
      · intro b _ hbr
        have hb : b.val ≠ j.val+2 := fun e => hbr (Fin.ext e)
        simp [weighted,hb]
      · simp
    · simp [weighted, column, h]
  unfold observe
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    if n ∈ starts X then (weight n : ℂ) * w n else 0), ← sum_filter]
  have h : (range (X+1)).filter (fun n => n ∈ starts X) = starts X := by
    ext n
    simp only [mem_filter, mem_range, mem_starts]
    exact ⟨And.right, fun he => ⟨by omega, he⟩⟩
  rw [h]

def response (X : ℕ) (z : ℂ) := observe (orbit X z)

theorem response_eq (X : ℕ) (z : ℂ) :
    response X z = ∑ n ∈ starts X,
      (weight n : ℂ) * Complex.exp (z*(gap n : ℂ)) := by
  rw [response, orbit_eq, observe_eq]

theorem response_deriv (X : ℕ) :
    HasDerivAt (response X) (observe (C X)) 0 := by
  simp_rw [funext (response_eq X), commutator_eq, observe_eq]
  apply HasDerivAt.fun_sum (A := fun n z => (weight n : ℂ)*Complex.exp (z*(gap n : ℂ)))
  intro n _
  simpa using ((((hasDerivAt_id' (0:ℂ)).mul_const (gap n : ℂ)).cexp).const_mul
    (weight n : ℂ))

def moment (X k : ℕ) := ∑ n ∈ starts X, weight n * ratio n ^ k

/-- Imaginary-time restriction of the same measurable matrix coefficient. -/
theorem mellin (X k : ℕ) : response X (- (k:ℂ)) = (moment X k : ℂ) := by
  rw [response_eq, moment, Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← exp_gap ((mem_starts X n).mp hn).1.1.pos,
    Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_nat_mul, neg_mul, mul_neg]

end RiemannResearch.Analysis.PrimeShift
