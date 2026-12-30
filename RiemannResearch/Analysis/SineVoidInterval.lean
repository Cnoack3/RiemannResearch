import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordinary sine void on a translated interval

The ordered process uses the uniform probability law on each window.
The first-gap calculation uses Lebesgue measure on a cube. Restore the
volume factors before translating the cube in the Fredholm expansion.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint RiemannResearch.Analysis.PrimeCountingWindow

private theorem restore_volume (W : Window) (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun _ => W.carrier) =
      volume W.carrier ^ k • Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ)) := by
  let μ : FiniteMeasure ℝ := ⟨volume.restrict W.carrier, ⟨by
    rw [Measure.restrict_apply_univ]
    obtain ⟨a,b,h⟩ := W.bounded
    exact (measure_mono h).trans_lt (measure_Icc_lt_top (μ := volume))⟩⟩
  have h (s : Set ℝ) :
      (volume.restrict W.carrier) s = volume W.carrier * (W.uniform : Measure ℝ) s := by
    have he := congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ) s)
      μ.self_eq_mass_smul_normalize
    rw [FiniteMeasure.toMeasure_smul,Measure.coe_nnreal_smul_apply,FiniteMeasure.ennreal_mass,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] at he
    change (volume.restrict W.carrier) s =
      (volume.restrict W.carrier) univ * (W.uniform : Measure ℝ) s at he
    rwa [Measure.restrict_apply_univ] at he
  rw [volume_pi,Measure.restrict_pi_pi]
  let _ : IsFiniteMeasure (volume.restrict W.carrier) := μ.property
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,h,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem windowSeries_eq_integral (W : Window) :
    windowSeries W.uniform W.length =
      ∑' k : ℕ, (-1:ℝ)^k * ((∫ x in univ.pi fun _ : Fin k => W.carrier,
        (stationarySineGram x).det) / k.factorial) := by
  apply tsum_congr
  intro k
  change (-W.length)^k / k.factorial * windowMean W.uniform k = _
  rw [restore_volume, integral_smul_measure, ENNReal.toReal_pow, smul_eq_mul]
  change (-W.length)^k / k.factorial * windowMean W.uniform k =
    (-1:ℝ)^k * (W.length^k * windowMean W.uniform k / k.factorial)
  rw [neg_eq_neg_one_mul W.length, mul_pow]
  ring

private theorem translate_cube (a b : ℝ) (k : ℕ) :
    (∫ x in univ.pi fun _ : Fin k => Ioc a b, (stationarySineGram x).det) =
    ∫ x in univ.pi fun _ : Fin k => Ioc 0 (b-a), (stationarySineGram x).det := by
  classical
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
    ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
    ← integral_add_left_eq_self _ (fun _ : Fin k => a)]
  apply integral_congr_ae
  filter_upwards with x
  have hm : (fun _ : Fin k => a) + x ∈ univ.pi (fun _ => Ioc a b) ↔
      x ∈ univ.pi (fun _ => Ioc 0 (b-a)) := by
    simp only [mem_pi, mem_univ, true_implies, Pi.add_apply,mem_Ioc]
    apply forall_congr'
    intro i
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hg : stationarySineGram ((fun _ : Fin k => a) + x) = stationarySineGram x := by
    ext i j
    simp [stationarySineGram]
  simp only [indicator_apply,hm,hg]

def intervalWindow (a b : ℝ) : Window :=
  ⟨Ioc a b,measurableSet_Ioc,⟨a,b,Ioc_subset_Icc_self⟩⟩

theorem interval_series (a b : ℝ) :
    windowSeries (intervalWindow a b).uniform (intervalWindow a b).length =
      sineFredholmVoid (b-a) := by
  rw [windowSeries_eq_integral]
  apply tsum_congr
  intro k
  unfold sineWindowCoefficient
  dsimp only [intervalWindow]
  rw [translate_cube]

theorem interval_of_single {P : Measure Config}
    (hp : ∀ W : Window, P.real (void W.carrier) = windowSeries W.uniform W.length) (a b : ℝ) :
    P.real (void (Ioc a b)) = sineFredholmVoid (b-a) :=
  (hp (intervalWindow a b)).trans (interval_series a b)

theorem SineVoidLaw.interval {P : Measure Config} (hp : SineVoidLaw P) (a b : ℝ) :
    P.real (void (Ioc a b)) = sineFredholmVoid (b-a) :=
  interval_of_single hp.single a b

end RiemannResearch.Probability.OrderedPalm
