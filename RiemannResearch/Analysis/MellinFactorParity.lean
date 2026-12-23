import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Signed squarefree divisor windows and the parity obstruction

Source: user-provided Mellin window argument. The labels can be the distinct
prime factors of n and x i their normalized logarithms. The last identities
evaluate the comparison model after inversion, without identifying the
distribution of shifted primes with the model.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.MellinFactorParity

variable {ι : Type*}

theorem subset_factor (s : Finset ι) (w : ι → ℂ) :
    (∏ i ∈ s, (1 - w i)) =
      ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * ∏ i ∈ t, w i := by
  simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg]

/-- The divisor difference tested at a single Mellin frequency. -/
theorem fourier_factor (s : Finset ι) (x : ι → ℝ) (ξ : ℝ) :
    (∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card *
      Complex.exp (Complex.I * ξ * (∑ i ∈ t, (x i : ℂ)))) =
    ∏ i ∈ s, (1 - Complex.exp (Complex.I * ξ * x i)) := by
  rw [subset_factor]
  simp only [Finset.mul_sum, Complex.exp_sum]

/-- Pairing opposite frequencies after centering kills the odd projection. -/
theorem centered_parity (s : Finset ι) (z : ι → ℂ) :
    let P := ∏ i ∈ s, (z i - conj (z i))
    (1 - (-1 : ℂ) ^ s.card) * (P + conj P) = 0 := by
  let w : ι → ℂ := fun i => z i - conj (z i)
  have hw : ∀ i ∈ s, conj (w i) = -w i := by
    intro i _
    simp [w]
  have hc : conj (∏ i ∈ s, w i) =
      (-1 : ℂ) ^ s.card * ∏ i ∈ s, w i := by
    rw [map_prod, Finset.prod_congr rfl hw, Finset.prod_neg]
  have hs : ((-1 : ℂ) ^ s.card) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change (1 - (-1 : ℂ) ^ s.card) *
    ((∏ i ∈ s, w i) + conj (∏ i ∈ s, w i)) = 0
  rw [hc]
  calc
    _ = (1 - ((-1 : ℂ) ^ s.card) ^ 2) * (∏ i ∈ s, w i) := by ring
    _ = 0 := by rw [hs]; ring

/-- Exponential generating function of the parity weights at the Mellin
argument. The subtraction removes exactly the empty factorization. The
identification of the arithmetic measures with any member of this family
is not part of this identity. -/
theorem laplace_parity {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) (θ : ℝ) :
    let v := Real.log ((s + z) / s)
    (∑' k : ℕ, (1 + θ * (-1 : ℝ)^k) * (v^k / k.factorial)) - (1 + θ) =
      z / s - θ * z / (s + z) := by
  let v := Real.log ((s + z) / s)
  have hp (x : ℝ) : HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have ht : HasSum (fun k : ℕ => (1 + θ * (-1 : ℝ)^k) * (v^k / k.factorial))
      (Real.exp v + θ * Real.exp (-v)) := by
    have he : (fun k : ℕ => (1 + θ * (-1 : ℝ)^k) * (v^k / k.factorial)) =
        (fun k : ℕ => v^k / k.factorial + θ * ((-v)^k / k.factorial)) := by
      funext k
      rw [show -v = -1 * v by ring, mul_pow]
      ring
    rw [he]
    exact (hp v).add ((hp (-v)).mul_left θ)
  change (∑' k : ℕ, (1 + θ * (-1 : ℝ)^k) * (v^k / k.factorial)) - (1 + θ) = _
  have hv : Real.exp v = (s + z)/s := Real.exp_log (by positivity)
  rw [ht.tsum_eq, Real.exp_neg, hv]
  have hsz : 0 < s + z := by positivity
  field_simp
  <;> ring

/-- The two endpoint slopes of a smooth window enter with opposite signs. -/
def response (A θ left right : ℝ) := A * (-left + θ * right)

theorem invisible (A θ θ' left : ℝ) :
    response A θ left 0 = response A θ' left 0 := by simp [response]

theorem full_cancel (A : ℝ) : response A 1 0 (-1) = -A := by simp [response]

theorem margin_iff {A θ : ℝ} (hA : 0 < A) :
    -A < response A θ 0 (-1) ↔ θ < 1 := by
  rw [show response A θ 0 (-1) = -(A * θ) by unfold response; ring, neg_lt_neg_iff]
  constructor
  · intro h
    by_contra! hn
    nlinarith
  · intro h
    nlinarith

end RiemannResearch.Analysis.MellinFactorParity
