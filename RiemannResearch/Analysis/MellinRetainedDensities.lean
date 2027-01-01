import RiemannResearch.Analysis.MellinRetainedCoefficients
import RiemannResearch.Analysis.MellinLogProfiles
import RiemannResearch.Analysis.MellinDensityPerturbation
import RiemannResearch.Analysis.MellinTruncatedPairs

/-!
# The three retained densities in the actual Mellin space

Each nonconstant divisor term acquires the factor V log(endpoint) - 1.
The prime at the left endpoint leaves the right logarithm and conversely.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.CompositeMellinTransfer
open RiemannResearch.Analysis.MellinLocalFactors (seriesS)

def crtProfile (X : ℕ) (Y v : ℝ) : ℝ :=
  density X 1 v * pairRatio X *
    (1 + (logLeft X v + logRight X v) * alpha X Y +
      (logLeft X v * logRight X v) * roughPair X ⌊Y⌋₊)

def primeProfile (leftPrime : Bool) (X : ℕ) (Y v : ℝ) : ℝ :=
  density X 1 v * mixedRatio X *
    (1 + (if leftPrime then logRight X v else logLeft X v) * alphaPhi X Y)

private theorem fast_to_main {f g : ℕ → ℝ → ℝ} (T : ℕ → ℝ) (hf : FastProfile f)
    (he : ∀ X v, density X seriesS v + f X v = g X v) :
    Rapid fun X => ‖transform (T X) (g X) - mainTerm X seriesS (T X)‖ := by
  have eq : (fun X v => density X seriesS v + f X v) = g :=
    funext (fun X => funext (he X))
  rw [← eq]
  exact hf.transform_error T seriesS

theorem crtProfile_rapid {Y : ℕ → ℝ} (h : CoefficientDecay Y) (T : ℕ → ℝ) :
    Rapid fun X =>
      ‖transform (T X) (crtProfile X (Y X)) - mainTerm X seriesS (T X)‖ := by
  have f := profile_of_rapid pairRatio_rapid 200 2 log_base_bound
  have g := profile_of_rapid (rapid_times_ratio h.1 pairRatio_rapid) 200 2 log_sum_bound
  have j := profile_of_rapid (rapid_times_ratio h.2.2 pairRatio_rapid) 200 2 log_product_bound
  refine fast_to_main (g := fun X => crtProfile X (Y X)) T ((f.add g).add j) ?_
  intro X v
  simp only [crtProfile, density]
  ring

theorem primeProfile_rapid (p : Bool) {Y : ℕ → ℝ} (h : CoefficientDecay Y) (T : ℕ → ℝ) :
    Rapid fun X =>
      ‖transform (T X) (primeProfile p X (Y X)) - mainTerm X seriesS (T X)‖ := by
  have f := profile_of_rapid mixedRatio_rapid 200 2 log_base_bound
  have g := rapid_times_ratio h.2.1 mixedRatio_rapid
  cases p
  · refine fast_to_main (g := fun X => primeProfile false X (Y X)) T
      (f.add (profile_of_rapid g 200 2 log_left_bound)) ?_
    intro X v
    simp [primeProfile, density]
    ring
  · refine fast_to_main (g := fun X => primeProfile true X (Y X)) T
      (f.add (profile_of_rapid g 200 2 log_right_bound)) ?_
    intro X v
    simp [primeProfile, density]
    ring

def ArithmeticDiscrepancy (Y T : ℕ → ℝ) (p q : Bool) (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  Rapid fun X =>
    ‖pair X (T X) (endpoint X (Y X) p true) (endpoint X (Y X) q true) -
      transform (T X) (F X (Y X))‖

def Discrepancies (Y T : ℕ → ℝ) : Prop :=
  ArithmeticDiscrepancy Y T false false crtProfile ∧
  ArithmeticDiscrepancy Y T true false (primeProfile true) ∧
  ArithmeticDiscrepancy Y T false true (primeProfile false)

theorem transfer_of_discrepancies {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X)
    (hd : Discrepancies Y T) :
    Rapid (error seriesS Y T) ∧ LimitingTransfer seriesS Y T := by
  have hc := wide_coefficients h hy
  apply transfer_of_short h hy
  let r := fun X => mainTerm X seriesS (T X)
  exact ⟨rapid_norm_replace (T := T) r hd.1 (crtProfile_rapid hc T),
    rapid_norm_replace (T := T) r hd.2.1 (primeProfile_rapid true hc T),
    rapid_norm_replace (T := T) r hd.2.2 (primeProfile_rapid false hc T)⟩

end RiemannResearch.Analysis.CompositeMellinTransfer
