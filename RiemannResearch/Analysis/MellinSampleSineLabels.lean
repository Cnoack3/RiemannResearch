import RiemannResearch.Analysis.MellinSampleSineShift
import RiemannResearch.Analysis.MellinSampleField
import RiemannResearch.Analysis.MellinSampleSineHole
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.Tactic.Ring

/-!
# Label representation of the ordinary sine reading

Summability at one origin gives the translated representation
simultaneously for all real translations on a single full measure set.
-/
noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open PoissonWindow XiOverlap MellinSampleOscillation MellinSampleTails
open RiemannResearch.Probability.OrderedPalm

abbrev SineLabel (s : Finset Center) := (↥s) × ℤ

def sinePosition (s : Finset Center) (x : Config) (j : SineLabel s) := pos x j.2 - loc j.1

theorem sine_no_hole {s : Finset Center} {x : Config} {D : ℝ} (h : x ∉ sineHole s D) :
    ∃ j, |sinePosition s x j| ≤ D := by
  by_contra! hh
  exact h fun i q hq => hh (⟨q,hq⟩,i)

theorem sine_atom (q : Center) (z v : ℝ) :
    atom (z - loc q) v = (basis q).test (z - v) := by
  simp only [basis, Probe.test, K, one_pow, atom, show loc q - (z-v) = v - (z-loc q) by ring]
  rw [div_mul_div_comm, one_mul]

theorem sine_label_sum (s : Finset Center) :
    ∀ᵐ x ∂(ordinarySine : Measure Config), ∀ v : ℝ,
      HasSum (fun j => atom (sinePosition s x j) v) (sinePotential s x v) := by
  have h := sine_finite ordinarySine_spec.1 ordinarySine_spec.2
  have hs : ∀ᵐ x ∂(ordinarySine : Measure Config), ∀ q : ↥s,
      Summable (fun i => atom (pos x i - loc q) 0) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [h (basis q)] with x hx
    simpa only [sineCloud,one_mul,sine_atom,sub_zero] using hx
  filter_upwards [hs] with x hx v
  let f := fun j => atom (sinePosition s x j) v
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (fun _ => (atom_pos _ _).le)).mpr
    refine ⟨fun q => ?_,(hasSum_fintype _).summable⟩
    exact Summable.of_nonneg_of_le (fun _ => (atom_pos _ _).le)
      (fun _ => atom_le (le_refl |v|) _) ((hx q).mul_left (2 + 2*|v|^2))
  have he : ∑' j, f j = sinePotential s x v := by
    rw [hf.tsum_prod,tsum_fintype]
    simp only [f,sinePosition,sine_atom,sinePotential]
    exact Finset.sum_attach s (fun q => ∑' i, (basis q).test (pos x i - v))
  rw [← he]
  exact hf.hasSum

end RiemannResearch.Analysis.UnitProbe.MellinSampling
