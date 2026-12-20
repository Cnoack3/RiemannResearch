import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZCappedSmall
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.MontgomeryFejerDensity
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# One-sided dyadic differences on the actual zero copies

Montgomery (1973), https://public.websites.umich.edu/~hlm/paircor1.pdf,
motivates the triangle and the ramp. We use the repository's unweighted
subunit theorem. No high-frequency asymptotic is imported. A lower bound
on a nonnegative test that vanishes at ties propagates the upper estimate
upwards and the diagonal lower estimate downwards.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryPrimeTrace MontgomeryFormFactor MontgomeryPoisson DyadicAnchoredSinePairs

def tentPower (T r : ℝ) := r^2 * fejerPairs T r

def tentModel (r : ℝ) := if r < 1 then r + r^3/3 else r^2 + 1/3

def dyadicLoss (T r : ℝ) := 4 * tentPower T (r/2) - tentPower T r

def lossModel (r : ℝ) := 4 * tentModel (r/2) - tentModel r

/-- The sole extra arithmetic estimate in the dyadic reduction. Open. -/
def DyadicLossLower : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, lossModel r - ε ≤ dyadicLoss T r

def lossKernel (r v : ℝ) :=
  r^2 * (Real.sinc (r*v/4) * Real.sin (r*v/4))^2

theorem lossKernel_nonneg (r v : ℝ) : 0 ≤ lossKernel r v := by
  unfold lossKernel
  positivity

@[simp] theorem lossKernel_zero (r : ℝ) : lossKernel r 0 = 0 := by
  simp [lossKernel]

theorem lossKernel_eq (r v : ℝ) :
    lossKernel r v = 4 * ((r/2)^2 * sincSquared (r/2) v) - r^2 * sincSquared r v := by
  let x := r*v/4
  have hs : Real.sinc (2*x) = Real.sinc x * Real.cos x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hx : 2*x ≠ 0),
      Real.sinc_of_ne_zero hx, Real.sin_two_mul]
    field_simp
  rw [lossKernel, sincSquared, sincSquared, show r/2*v/2 = x by unfold x; ring,
    show r*v/2 = 2*x by unfold x; ring, hs, mul_pow, Real.sin_sq]
  unfold x
  ring

/-- All off-diagonal copies at the same height vanish as well. -/
theorem dyadicLoss_eq (T r : ℝ) :
    dyadicLoss T r = pairMean T (fun x y => lossKernel r (Real.log T * (x-y))) := by
  unfold dyadicLoss tentPower fejerPairs pairMean
  simp only [lossKernel_eq, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem dyadicLoss_nonneg {T : ℝ} (ht : 1 < T) (r : ℝ) : 0 ≤ dyadicLoss T r := by
  rw [dyadicLoss_eq,pairMean]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    lossKernel_nonneg _ _) (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le

theorem weighted_le_plain {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    fejerFormFactor T r ≤ fejerPairs T r := by
  rw [fejerFormFactor_eq_kernelEnergy T hr, fejerPairs, pairMean, unfoldingScale,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (flatBandMass_pos ht).le
  unfold kernelEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold cauchyWeight
  exact mul_le_of_le_one_left (sincSquared_nonneg _ _)
    ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (copyOrdinate T i - copyOrdinate T j)]))

theorem tentModel_upper (r : ℝ) : tentModel r ≤ r^2 + 1/3 := by
  unfold tentModel
  split_ifs with hr
  · linarith only [pow_nonneg (sub_nonneg.mpr hr.le) 3]
  · exact le_rfl

theorem subunit_tent_upper (hRH : RiemannHypothesis) {r ε : ℝ}
    (hr : 0 < r) (hr' : r < 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, tentPower T r ≤ tentModel r + ε := by
  filter_upwards [fejer_upper hRH hr hr' (div_pos he (pow_pos hr 2))] with T ht
  rw [tentPower, tentModel, if_pos hr']
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg r)).trans_eq ?_
  field_simp

private theorem upper_iterate (hRH : RiemannHypothesis) (h : DyadicLossLower)
    (n : ℕ) {r ε : ℝ} (hr : 0 < r) (hb : r < 2 ^ n) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, tentPower T r ≤ tentModel r + ε := by
  induction n generalizing r ε with
  | zero => exact subunit_tent_upper hRH hr (by simpa using hb) he
  | succ n ih =>
    rcases lt_or_ge r 1 with hlt|hge
    · exact subunit_tent_upper hRH hr hlt he
    rw [pow_succ] at hb
    filter_upwards [ih (half_pos hr) (by linarith : r/2 < 2 ^ n)
      (by positivity : 0 < ε/8), h r hge _ (half_pos he)] with T hu hl
    unfold lossModel dyadicLoss at hl
    linarith only [hu,hl]

theorem dyadic_tent_upper (hRH : RiemannHypothesis) (h : DyadicLossLower)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, tentPower T r ≤ tentModel r + ε := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop r)).exists
  exact upper_iterate hRH h n hr hn he

private theorem lower_iterate (h : DyadicLossLower) (n : ℕ)
    {r ε : ℝ} (hr : 1 / 2 ≤ r) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, tentModel r - (1/4:ℝ)^n / 3 - ε ≤ tentPower T r := by
  induction n generalizing r with
  | zero =>
    have hp : 0 < r := by linarith
    filter_upwards [collision_lower (div_pos he (pow_pos hp 2)),
      eventually_gt_atTop (1:ℝ)] with T hc ht
    have hb := hc.trans ((collision_div_main_le_fejerFormFactor ht hp).trans
      (weighted_le_plain ht hp))
    have hu := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')] at hu
    rw [pow_zero, tentPower]
    linarith only [hu,tentModel_upper r]
  | succ n ih =>
    have hb : 1 ≤ 2*r := by linarith
    filter_upwards [ih (by linarith : 1/2 ≤ 2*r),
      h (2*r) hb _ he] with T hu hl
    unfold lossModel dyadicLoss at hl
    rw [show 2*r/2 = r by ring] at hl
    rw [pow_succ]
    linarith only [hu,hl,he]

theorem dyadic_tent_lower (h : DyadicLossLower) {r ε : ℝ}
    (hr : 1 / 2 ≤ r) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, tentModel r - ε ≤ tentPower T r := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  obtain ⟨n, hn⟩ := (hz.eventually_lt_const he).exists
  filter_upwards [lower_iterate h n hr (half_pos he)] with T ht
  linarith only [ht,hn,he]

end RiemannResearch.Analysis.AnnularPairs
