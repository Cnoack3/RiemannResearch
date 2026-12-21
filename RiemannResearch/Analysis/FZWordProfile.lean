import RiemannResearch.Analysis.FZPairProfile
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.Tactic

/-!
# Positive comparison profiles with repeated spectral peaks

Multiply the usual continuous gap density by a Fejér polynomial.
The polynomial describes the spectral atoms explicitly. The absolutely
integrable correction is evaluated by PairProfile.transform. The profiles
model Fourier data only. They are not asserted to be zeta-zero statistics.
See FZPairProfile for the comparison convention and literature.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs.WordProfile
open TentFourierIntegral PairProfile FejerFrequencyGrid MarkedFourierTail

def node {N : ℕ} (c : ℝ) (i j : Fin N) := (((i : ℕ) : ℝ)-(j : ℕ))*c

def average (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :=
  (∑ i : Fin N, ∑ j : Fin N, f (node c i j)) / N

def polynomial (N : ℕ) (c u : ℝ) := average N c (fun x => wave x u)

def notch (N : ℕ) (c x : ℝ) := average N c (fun a => tent 1 (x-a))

def modelGap (N : ℕ) (c u : ℝ) :=
  polynomial N c u * (1 - Real.sinc (Real.pi*u)^2)

theorem polynomial_exact {N : ℕ} (hN : 0 < N) (c u : ℝ) :
    polynomial N c u = N * gridKernel N (Real.pi*u*c) := by
  rw [polynomial,average,gridKernel_eq_cosAverage]
  have h (i j : Fin N) : wave (node c i j) u =
      Real.cos ((((i : ℕ) : ℝ) - (j : ℕ)) * (2*(Real.pi*u*c))) := by
    unfold wave node
    congr 1
    ring
  simp_rw [h]
  generalize (∑ i : Fin N, ∑ j : Fin N,
    Real.cos ((((i : ℕ) : ℝ) - (j : ℕ)) * (2*(Real.pi*u*c)))) = z
  field_simp

theorem modelGap_nonneg {N : ℕ} (hN : 0 < N) (c u : ℝ) : 0 ≤ modelGap N c u := by
  rw [modelGap,polynomial_exact hN]
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gridKernel_mem_unit N hN _).1)
  apply sub_nonneg.mpr
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*u)) 2

private theorem one_line (a x : ℝ) :
    Integrable (fun u => wave x u * (wave a u * Real.sinc (Real.pi*u)^2)) ∧
    (∫ u, wave x u * (wave a u * Real.sinc (Real.pi*u)^2)) =
      (tent 1 (x+a) + tent 1 (x-a))/2 := by
  obtain ⟨hi,he⟩ := transform 1 (x+a) zero_le_one
  obtain ⟨hj,hf⟩ := transform 1 (x-a) zero_le_one
  have h (u : ℝ) : wave x u * (wave a u * Real.sinc (Real.pi*u)^2) =
      (wave (x+a) u * tentTransform 1 u + wave (x-a) u * tentTransform 1 u)/2 := by
    unfold wave
    rw [TentSpectralPairing.transform_sinc,mul_add (2*Real.pi*u) x,mul_sub (2*Real.pi*u) x,
      Real.cos_add,Real.cos_sub,mul_one Real.pi]
    ring
  simp_rw [h]
  rw [integral_div,integral_add hi hj,he,hf]
  exact ⟨(hi.add hj).div_const _,rfl⟩

theorem modelGap_transform (N : ℕ) (c x : ℝ) :
    Integrable (fun u => wave x u * (polynomial N c u - modelGap N c u)) ∧
    (∫ u, wave x u * (polynomial N c u - modelGap N c u)) = notch N c x := by
  let f := fun (i j : Fin N) (u : ℝ) => wave x u * (wave (node c i j) u * Real.sinc (Real.pi*u)^2)
  have hf (i j : Fin N) : Integrable (f i j) := (one_line _ _).1
  have hi (i : Fin N) : Integrable (fun u => ∑ j, f i j u) :=
    integrable_finsetSum _ fun j _ => hf i j
  have he (u : ℝ) : wave x u * (polynomial N c u - modelGap N c u) =
      (∑ i, ∑ j, f i j u) / N := by
    rw [modelGap,show ∀ p t : ℝ, p - p*(1-t) = p*t by intros; ring]
    simp only [polynomial,average,f,← Finset.mul_sum,← Finset.sum_mul]
    ring
  simp_rw [he]
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  have hj (i : Fin N) : (∫ u, ∑ j, f i j u) =
      ∑ j, (tent 1 (x+node c i j)+tent 1 (x-node c i j))/2 := by
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    exact Finset.sum_congr rfl fun j _ => (one_line _ _).2
  have hs : (∑ i : Fin N, ∑ j : Fin N, tent 1 (x+node c i j)) =
      ∑ i : Fin N, ∑ j : Fin N, tent 1 (x-node c i j) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show x+node c j i = x-node c i j by unfold node; ring]
  simp only [hj,← Finset.sum_div,Finset.sum_add_distrib,hs,notch,average]
  ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.polynomial_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polynomial_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.modelGap_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modelGap_nonneg

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.modelGap_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modelGap_transform

end RiemannResearch.Analysis.AnnularPairs.WordProfile
