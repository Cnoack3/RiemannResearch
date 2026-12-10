import RiemannResearch.RH.ParetoOccupationFredholm
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Factorial moments of the constructed law on a Borel window

The binomial moment is the mass of the k-th ordered factorial measure on
B^k divided by k!. Coefficient extraction takes place on bounded finite
components before mixing. No differentiation under an infinite integral.
-/

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal ComplexConjugate

namespace RiemannResearch.RH.Pareto.OccupationLaw
open RiemannResearch.Probability.FiniteSelection
open ProbabilityTheory.ContinuousProjectionDPP

private def countMass (s : Finset ℕ) (B : Set ℝ) (n : ℕ) :=
  (labelled s).real {x | windowCount B x = n}

private theorem count_integral (s : Finset ℕ) {B : Set ℝ} (hB : MeasurableSet B) (g : ℕ → ℂ) :
    (∫ x, g (windowCount B x) ∂labelled s) =
      ∑ n ∈ Finset.range (s.card + 1), (countMass s B n : ℂ) * g n := by
  let A (n : ℕ) := {x : Fin s.card → ℝ | windowCount B x = n}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_singleton n).preimage (measurable_windowCount hB)
  have he (x : Fin s.card → ℝ) :
      g (windowCount B x) = ∑ n ∈ Finset.range (s.card + 1), (A n).indicator (fun _ => g n) x := by
    rw [Finset.sum_eq_single (windowCount B x)]
    · simp [A]
    · intro n _ hn
      simp [A, Ne.symm hn]
    · intro hx
      exact (hx (Finset.mem_range.mpr (Nat.lt_succ_of_le (windowCount_le B x)))).elim
  calc
    _ = ∫ x, ∑ n ∈ Finset.range (s.card + 1), (A n).indicator (fun _ => g n) x ∂labelled s :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_finsetSum _ (fun n _ => (integrable_const _).indicator (hm n))]
      exact Finset.sum_congr rfl fun n _ => by
        simp only [integral_indicator_const _ (hm n), Complex.real_smul, countMass, A]

def coefficient (B : Set ℝ) (k : ℕ) (s : Finset ℕ) : ℂ :=
  if s.card = k then minor B s else 0

theorem component_binomial (s : Finset ℕ) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    (∫ c, ((count B c).choose k : ℂ) ∂component s) =
      ∑ T ∈ s.powerset, coefficient B k T := by
  let p : Polynomial ℂ :=
    ∑ n ∈ Finset.range (s.card + 1), Polynomial.C (countMass s B n : ℂ) *
      (Polynomial.X + Polynomial.C 1) ^ n
  let q : Polynomial ℂ := ∑ T ∈ s.powerset, Polynomial.monomial T.card (minor B T)
  have hpq : p = q := by
    apply Polynomial.funext
    intro w
    calc
      p.eval w = ∫ x, (w + 1) ^ windowCount B x ∂labelled s := by
        rw [count_integral s hB]
        simp [p, Polynomial.eval_finsetSum]
      _ = (1 + w • gram B s).det := by
        simpa only [labelled, gram, add_sub_cancel_right] using
          windowCount_generating_det (family s) (family_memLp s) (family_gram s) hB (w + 1)
      _ = q.eval w := by
        rw [selected_det]
        simp [q, Polynomial.eval_finsetSum, mul_comm]
  have hm : Measurable (fun c : Measure ℝ => ((count B c).choose k : ℂ)) :=
    (measurable_of_countable (fun n : ℕ => (n.choose k : ℂ))).comp (measurable_count hB)
  rw [component, integral_map measurable_atoms.aemeasurable hm.aestronglyMeasurable]
  simp_rw [count_atoms hB]
  rw [count_integral s hB (fun n => (n.choose k : ℂ))]
  simpa only [p, q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow, one_pow, one_mul, Polynomial.coeff_monomial, coefficient,
    eq_comm] using
    congrArg (fun u : Polynomial ℂ => u.coeff k) hpq

private theorem component_choose_bound (s : Finset ℕ) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    ∀ᵐ c ∂component s, ‖((count B c).choose k : ℂ)‖ ≤ (2 : ℝ) ^ s.card := by
  have hm : Measurable (fun c : Measure ℝ => ((count B c).choose k : ℂ)) :=
    (measurable_of_countable (fun n : ℕ => (n.choose k : ℂ))).comp (measurable_count hB)
  apply (ae_map_iff measurable_atoms.aemeasurable (measurableSet_le hm.norm measurable_const)).mpr
  filter_upwards [] with x
  rw [count_atoms hB, Complex.norm_natCast]
  exact_mod_cast (Nat.choose_le_two_pow (windowCount B x) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (windowCount_le B x))

theorem factorial_window (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    (∫ c, ((count B c).choose k : ℂ) ∂continuum b) =
      ∑' s : Finset ℕ, (∏ j ∈ s, b.weight j) • coefficient B k s := by
  have hm : Measurable (fun c : Measure ℝ => ((count B c).choose k : ℂ)) :=
    (measurable_of_countable (fun n : ℕ => (n.choose k : ℂ))).comp (measurable_count hB)
  rw [integral_components b _ hm (by norm_num : (0 : ℝ) ≤ 2) (fun s => component_choose_bound s hB k)]
  simp_rw [component_binomial _ hB k]
  apply integral_subsets
  apply Summable.of_nonneg_of_le (fun s => mul_nonneg
    (Finset.prod_nonneg fun j _ => (b.bounds j).1) (norm_nonneg _))
    (f := fun s : Finset ℕ => ∏ j ∈ s, b.weight j)
  · intro s
    have hc : ‖coefficient B k s‖ ≤ 1 := by
      by_cases h : s.card = k <;> simp [coefficient, h, minor_norm_le_one hB]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc
      (Finset.prod_nonneg (s := s) fun j _ => (b.bounds j).1)
  · exact summable_products _ (fun j => (b.bounds j).1) b.summable

end RiemannResearch.RH.Pareto.OccupationLaw
