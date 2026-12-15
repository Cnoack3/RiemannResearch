import RiemannResearch.Analysis.FZGaussianGram
import RiemannResearch.Analysis.FZEulerSection
import RiemannResearch.Analysis.FZTwistBlocks
import Mathlib.Tactic

/-!
# Frequencies of the pole-free Euler section, the taper and the phase vector

Both copies of a multiple of four stay in the sum. No distinct-frequency
hypothesis is needed for this signed representation.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open scoped FourierTransform

def lineAmplitude (n : ℕ) : ℂ := Complex.exp (-(1 / 2 : ℂ) * Real.log n)

theorem criticalWave_eq (α x : ℝ) (n : ℕ) :
    lineAmplitude n * planeWave (-Real.log n / α) x =
      Complex.exp (-linePoint (x/α) * (Real.log n : ℂ)) := by
  rw [lineAmplitude, planeWave, ← Complex.exp_add, linePoint]
  push_cast
  ring_nf

theorem criticalPower_eq (α x : ℝ) {n : ℕ} (hn : 0 < n) :
    lineAmplitude n * planeWave (-Real.log n / α) x = (n:ℂ)^(-linePoint (x/α)) := by
  rw [criticalWave_eq, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), mul_comm]

def taperSpectrum (α : ℝ) (X : ℕ) : FrequencyList ℕ where
  support := Finset.Icc 1 X
  weight n := taperEntry X n * lineAmplitude n
  freq n := -Real.log n / α

theorem taperSpectrum_eq (α x : ℝ) {X : ℕ} (hx : 1 < X) :
    (taperSpectrum α X).eval x = flatMollifier 1 X (linePoint (x/α)) := by
  rw [FrequencyList.eval, singleTaper_eq hx]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [taperSpectrum, mul_assoc, criticalWave_eq, taperEntry]

def phaseSpectrum (v : ℝ) (M : ℕ) : FrequencyList ℕ where
  support := Finset.range M
  weight j := fourier (j:ℤ) (v:UnitAddCircle)
  freq j := -2 * π * j

theorem phaseSpectrum_eq (v x : ℝ) (M : ℕ) :
    (phaseSpectrum v M).eval x = phaseVector v M x := by
  unfold FrequencyList.eval phaseVector
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phaseSpectrum, planeWave, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  ring_nf

def eulerSpectrum (α : ℝ) (N : ℕ) : FrequencyList (ℕ ⊕ ℕ) where
  support := (Finset.Icc 1 (4*N)).disjSum (Finset.Icc 1 N)
  weight := Sum.elim lineAmplitude (fun n => -4 * lineAmplitude (4*n))
  freq := Sum.elim (fun n => -Real.log n / α) (fun n => -Real.log (4*n:ℕ) / α)

theorem eulerSpectrum_eq (α x : ℝ) (N : ℕ) :
    (eulerSpectrum α N).eval x = eulerSection N (x/α) := by
  rw [FrequencyList.eval, eulerSection, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  simp only [eulerSpectrum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun n hn => criticalPower_eq _ _ (Finset.mem_Icc.mp hn).1
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
    have hh := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (Nat.cast_nonneg n) (-linePoint (x/α))
    push_cast at hh
    rw [mul_assoc, criticalPower_eq _ _ (by positivity : 0 < 4*n), quadruplePhase,
      sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (4:ℂ) ≠ 0), Complex.cpow_one]
    push_cast
    rw [hh]
    ring

def retainedSpectrum (α : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :=
  (phaseSpectrum v M).product ((eulerSpectrum α N).product (taperSpectrum α X))

theorem retainedSpectrum_eq (α v x : ℝ) (M N : ℕ) {X : ℕ} (hx : 1 < X) :
    (retainedSpectrum α X N v M).eval x =
      phaseVector v M x * (eulerSection N (x/α) * flatMollifier 1 X (linePoint (x/α))) := by
  rw [retainedSpectrum, FrequencyList.eval_product, FrequencyList.eval_product,
    phaseSpectrum_eq, eulerSpectrum_eq, taperSpectrum_eq α x hx]

#print axioms retainedSpectrum_eq


end RiemannResearch.Analysis.FZInterval
