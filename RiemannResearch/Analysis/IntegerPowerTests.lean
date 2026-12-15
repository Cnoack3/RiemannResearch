import RiemannResearch.Analysis.PositivePowerCriterion
import RiemannResearch.Analysis.HighBandPairCriterion
import RiemannResearch.Analysis.TranslatedTentPower
import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Tactic

/-! # One explicit sine bound for every integer cutoff

The nonnegative uncentered power increases with the cutoff. The full
model value is therefore an admissible bound at every finite cutoff if
and only if the original sharp spectral comparison holds asymptotically.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing DyadicAnchoredSinePairs
open DyadicGapVarianceDuality (sineTriangle)

def sinePower (c r : ℝ) :=
  c * (r + sineTriangle r - r^2) - (2*r + sineTriangle (2*r) - (2*r)^2)

theorem sinePower_eq (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ ξ, positiveWeight c r ξ * formFactor ξ) = sinePower c r := by
  simp only [positiveWeight,sub_mul,mul_assoc c]
  rw [integral_sub ((model_integrable r).const_mul c) (model_integrable (2*r)),
    integral_const_mul,model_integral hr,model_integral (by positivity : 0 ≤ 2*r),sinePower]

theorem bandModel_le {c r : ℝ} (hc : 4 ≤ c) (hr : 0 ≤ r) (B : ℝ) :
    bandModel c r B ≤ sinePower c r := by
  rw [← sinePower_eq c hr]
  exact setIntegral_le_integral (bandModel_integrable c r) (ae_of_all _ fun ξ =>
    mul_nonneg (positiveWeight_bounds hc _ _).1 (le_min (abs_nonneg _) zero_le_one))

theorem bandPower_mono {c T r : ℝ} (hc : 4 ≤ c) (hd : 0 < countD T) (hr : 0 ≤ r) :
    Monotone (bandPower c T r) := by
  have hi : Integrable (fun ξ => positiveWeight c r ξ * rawPower T ξ) := by
    simp only [positiveWeight,sub_mul,mul_assoc c]
    have h1 := (shifted_power hd hr 0).1
    have h2 := (shifted_power hd (by positivity : 0 ≤ 2*r) 0).1
    simp only [sub_zero] at h1 h2
    exact (h1.const_mul c).sub h2
  intro A B hab
  unfold bandPower
  apply add_le_add le_rfl
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun ξ =>
    mul_nonneg (positiveWeight_bounds hc _ _).1 (rawPower_nonneg _ _))
    (ae_of_all _ fun _ h => ⟨h.1,h.2.trans_le hab⟩)

theorem bandModel_limit (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => bandModel c r n) atTop (𝓝 (sinePower c r)) := by
  have hu : (⋃ n : ℕ, core n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hm : Monotone (fun n : ℕ => core n) := by
    intro m n h x hx
    change |x| < (m:ℝ) at hx
    change |x| < (n:ℝ)
    exact hx.trans_le (Nat.cast_le.mpr h)
  have ht := tendsto_setIntegral_of_monotone (fun n : ℕ => core_measurable n)
    hm (bandModel_integrable c r).integrableOn
  rw [hu,setIntegral_univ,sinePower_eq c hr] at ht
  exact ht

def IntegerPowerUpper (c : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, bandPower c T r n ≤ sinePower c r + ε

theorem dyadicGUE2_iff_integerPowerUpper {c : ℝ} (h4 : 4 < c) (h16 : c < 16) :
    DyadicGUE2 ↔ IntegerPowerUpper c := by
  rw [dyadicGUE2_iff_powerUpper h4 h16]
  constructor
  · intro h r hr n _ ε he
    have hp : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
    obtain ⟨B,_,hb,hu⟩ := h r hr ε he n
    filter_upwards [hu,countD_atTop.eventually (eventually_gt_atTop 0)] with T ht hd
    exact (bandPower_mono h4.le hd hp hb).trans
      (ht.trans (add_le_add (bandModel_le h4.le hp B) le_rfl))
  · intro h r hr ε he A
    have hp : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
    have ht := (bandModel_limit c hp).eventually_const_lt
      (sub_lt_self (sinePower c r) (half_pos he))
    obtain ⟨n,hn,ha,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)).and ht)).exists
    refine ⟨n,by exact_mod_cast hn,ha,?_⟩
    filter_upwards [h r hr n hn _ (half_pos he)] with T hv
    change sinePower c r - ε/2 < bandModel c r n at hu
    linarith only [hu,hv]

end RiemannResearch.Analysis.ExactDyadicUnfolding
