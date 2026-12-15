import RiemannResearch.Analysis.PalmModeArray
import RiemannResearch.RH.ParetoPalmModes
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.ParetoGapCube
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.InfiniteDyadicPrimePath

/-!
# Probability arrays of shifted Fourier energies at a fixed band

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §3. Normalization upgrades a one-sided family to convergence
of the whole array in the sum norm. Recovery of the original gap law from
these mode probabilities is a separate uniqueness question.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoGap
open ActualOrdinatePath ModeArray GapCube
open RiemannResearch.RH.Pareto.ResidueMellin
open InfiniteDyadicPrimePath (count_atTop)

def frequencies (b : ℝ) {d : ℕ} (r : Fin d → ℤ) (P : ProbabilityMeasure Path)
    (k : Fin d → ℤ) := ∫ x : Path, ∏ i, mode (k i) (b*x (r i)) ∂P

def retained (b : ℝ) {d : ℕ} (r : Fin d → ℤ) (P : ProbabilityMeasure Path)
    (k : Fin d → ℕ) := ∫ x : Path, ∏ i, modeWeight (b*x (r i)) (k i) ∂P

theorem frequencies_mass (b : ℝ) {d : ℕ} (r : Fin d → ℤ) (P : ProbabilityMeasure Path) :
    Mass (frequencies b r P) := by
  apply mixture (P : Measure Path) (fun x (k : Fin d → ℤ) => ∏ i, mode (k i) (b*x (r i)))
  · intro k
    exact (show Continuous (fun x : Path => ∏ i, mode (k i) (b*x (r i))) by
      unfold mode; fun_prop).measurable
  exact ae_of_all _ fun x => tensor (fun i k => mode k (b*x (r i)))
    fun i => ⟨fun _ => sq_nonneg _,mode_parseval _⟩

theorem retained_mass {b : ℝ} (hb : 0 < b) {d : ℕ} (r : Fin d → ℤ) (P : ProbabilityMeasure Path)
    (hp : ∀ᵐ x ∂(P : Measure Path), nonneg x) :
    Mass (retained b r P) := by
  apply mixture (P : Measure Path) (fun x (k : Fin d → ℕ) =>
    ∏ i, modeWeight (b*x (r i)) (k i))
  · intro k
    have hc (m : ℕ) : Continuous (fun y => tailMode y m) := by
      by_cases hm : m = 0
      · simp only [tailMode,hm,if_true]
        exact continuous_const
      · simp only [tailMode,if_neg hm,mode]; fun_prop
    have hc' (m : ℕ) : Continuous (fun y => modeWeight y m) := (hc m).sub (hc _)
    exact (continuous_finsetProd _ fun i _ =>
      (hc' (k i)).comp (show Continuous (fun x : Path => b*x (r i)) by fun_prop)).measurable
  filter_upwards [hp] with x hx
  exact tensor (fun i k => modeWeight (b*x (r i)) k) fun i =>
    ⟨modeWeight_nonneg (mul_nonneg hb.le (hx _)),modeWeight_one (mul_nonneg hb.le (hx _))⟩

theorem fixed_band_upgrade (b : ℝ) {d : ℕ} (r : Fin d → ℤ) (Q : ProbabilityMeasure Path) :
    ModeArray.Lower (fun T => frequencies b r (actualLaw T)) (frequencies b r Q) ↔
      Tendsto (fun T => ∑' k, |frequencies b r (actualLaw T) k - frequencies b r Q k|)
        atTop (𝓝 0) :=
  lower_iff_total_variation (Eventually.of_forall fun T => frequencies_mass b r (actualLaw T))
    (frequencies_mass b r Q)

theorem retained_upgrade {b : ℝ} (hb : 0 < b) {d : ℕ} (r : Fin d → ℤ)
    {Q : ProbabilityMeasure Path} (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) :
    ModeArray.Lower (fun T => retained b r (actualLaw T)) (retained b r Q) ↔
      Tendsto (fun T => ∑' k, |retained b r (actualLaw T) k - retained b r Q k|)
        atTop (𝓝 0) := by
  apply lower_iff_total_variation _ (retained_mass hb r Q hq)
  filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
  exact retained_mass hb r _ (actual_nn ht hc)

end RiemannResearch.Analysis.ParetoGap
