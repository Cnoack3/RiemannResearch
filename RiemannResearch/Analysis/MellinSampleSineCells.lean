import RiemannResearch.Analysis.MellinSampleJanossy
import RiemannResearch.Analysis.SinePoissonIntegrability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-!
# Exponential moments of integer cells

The unit-cell identities follow the ordinary Poisson integrability proof.
The same measure-preserving reindexing transports exponential moments.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Analysis.MellinSampleTails
open RiemannResearch.Probability.OrderedPalm

def cell (n : ℤ) (x : Config) :=
  ∑' i : ℤ, (Ioc (n:ℝ) (n+1)).indicator (fun _ => (1:ℝ≥0∞)) (pos x i)

theorem cell_measurable (n : ℤ) : Measurable (cell n) :=
  Measurable.tsum fun i =>
    (measurable_const.indicator measurableSet_Ioc).comp (measurable_pos i)

theorem cell_zero (x : Config) : cell 0 x = count x := by
  classical
  have hm (i : ℤ) : pos x i ∈ Ioc 0 1 ↔ i ∈ Finset.Ioc (0:ℤ) (count x) := by
    rw [Finset.mem_Ioc]
    constructor
    · intro h
      constructor
      · exact lt_of_not_ge fun hi => (not_lt_of_ge
          ((x.property.1.monotone hi).trans x.property.2.1)) h.1
      · exact le_of_not_gt fun hi => (not_lt_of_ge h.2)
          ((count_spec x).2.trans_le (x.property.1.monotone (by omega)))
    · intro h
      exact ⟨x.property.2.2.1.trans_le (x.property.1.monotone (by omega)),
        (x.property.1.monotone h.2).trans (count_spec x).1⟩
  unfold cell
  simp only [Int.cast_zero,zero_add]
  rw [tsum_eq_sum (s := Finset.Ioc (0:ℤ) (count x))
    (fun i hi => indicator_of_notMem (mt (hm i).mp hi) _)]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
    (fun i hi => indicator_of_mem ((hm i).mpr hi) _)]
  simp

theorem cell_shift (n : ℤ) (x : Config) : cell n (advance x) = cell (n+1) x := by
  unfold cell
  rw [← (Equiv.addLeft (count x : ℤ)).tsum_eq
    (fun i => (Ioc ((n+1:ℤ):ℝ) (((n+1:ℤ):ℝ)+1)).indicator (fun _ => (1:ℝ≥0∞)) (pos x i))]
  apply tsum_congr
  intro i
  have hm : pos (advance x) i ∈ Ioc (n:ℝ) (n+1) ↔
      pos x ((count x : ℤ)+i) ∈ Ioc ((n+1:ℤ):ℝ) (((n+1:ℤ):ℝ)+1) := by
    change pos x ((count x : ℤ)+i) - 1 ∈ Ioc (n:ℝ) (n+1) ↔ _
    push_cast
    simp only [mem_Ioc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he : (Equiv.addLeft (count x : ℤ)) i = (count x : ℤ) + i := rfl
  simp only [indicator_apply,hm,he]

theorem cell_mean {P : Measure Config} (hm : MeasurePreserving advance P P)
    (hc : (∫⁻ x, (count x : ℝ≥0∞) ∂P) = 1) (n : ℤ) :
    (∫⁻ x, cell n x ∂P) = 1 := by
  have h (k : ℤ) : (∫⁻ x, cell (k+1) x ∂P) = ∫⁻ x, cell k x ∂P := by
    simp_rw [← cell_shift]
    exact hm.lintegral_comp (cell_measurable k)
  induction n using Int.induction_on with
  | zero => simpa only [cell_zero] using hc
  | succ i ih => exact (h _).trans ih
  | pred i ih => exact (h _).symm.trans (by simpa using ih)


abbrev sineMeasure := (ordinarySine : Measure Config)

def hits (n : ℤ) (z : Config) : ℝ := (cell n z).toReal

theorem hits_measurable (n : ℤ) : Measurable (hits n) :=
  (cell_measurable n).ennreal_toReal

theorem cell_finite : ∀ᵐ z ∂sineMeasure, ∀ n, cell n z ≠ ∞ := by
  apply ae_all_iff.mpr
  intro n
  have hh := cell_mean ordinarySine_spec.1.ergodic.toMeasurePreserving ordinarySine_spec.2 n
  exact (ae_lt_top (cell_measurable n) (by rw [hh]; simp)).mono (fun _ h => h.ne)

theorem hits_mgf :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ n : ℤ,
      (∫⁻ z, ENNReal.ofReal (Real.exp (s * hits n z)) ∂sineMeasure) ≤
        ENNReal.ofReal (A * Real.exp (Real.exp s)) := by
  obtain ⟨A,hA,h⟩ := ordinary_count_mgf
  refine ⟨A,hA,?_⟩
  intro s hs n
  have hh (k : ℤ) : (∫⁻ z, ENNReal.ofReal (Real.exp (s * hits (k+1) z)) ∂sineMeasure) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (s * hits k z)) ∂sineMeasure := by
    simp_rw [hits, ← cell_shift]
    exact ordinarySine_spec.1.ergodic.toMeasurePreserving.lintegral_comp
      (measurable_const.mul (hits_measurable k)).exp.ennreal_ofReal
  induction n using Int.induction_on with
  | zero => simpa only [hits,cell_zero,ENNReal.toReal_natCast] using h s hs
  | succ i ih => exact (hh _).trans_le ih
  | pred i ih => exact (hh _).symm.trans_le (by simpa using ih)

open Real
theorem tangent_sum {g a : ℤ → ℝ} (hg : Summable g) (hg' : ∀ i, 0 ≤ g i)
    (ha : Summable (fun i => g i * a i)) {K s : ℝ} (hs : 0 < s)
    (hK : K ≤ ∑' i, g i * a i) (hW : 0 < ∑' i, g i)
    (hy : Summable (fun i => g i * exp (s * a i))) :
    (∑' i, g i) * exp (s*K/(∑' i, g i)) ≤ ∑' i, g i * exp (s * a i) := by
  let W := ∑' i, g i
  let v := s*K/W
  have h (i : ℤ) : g i * a i * (s * exp v) + g i * ((1-v)*exp v) ≤
      g i * exp (s * a i) := by
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*a i-v)) (exp_pos v).le
    rw [← Real.exp_add, sub_add_cancel] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (hg' i)]
  have hh := ((ha.mul_right (s*exp v)).add (hg.mul_right ((1-v)*exp v))).tsum_le_tsum h hy
  rw [(ha.mul_right _).tsum_add (hg.mul_right _), tsum_mul_right, tsum_mul_right] at hh
  have hv : v*W = s*K := div_mul_cancel₀ _ hW.ne'
  change W * exp v ≤ _
  change _ + W * _ ≤ _ at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hK (show 0 ≤ s*exp v by positivity),
    congrArg (· * exp v) hv]

end RiemannResearch.Analysis.MellinSampleTails
