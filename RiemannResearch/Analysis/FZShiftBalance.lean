import RiemannResearch.Analysis.FZEdgeSharp
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZEdgeTiles
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import Mathlib.Tactic

/-!
# Exact scope of the shifted pair upper bound

The test vanishes at its left endpoint, even when that endpoint is zero.
The low triangles use the full ramp under RH. For the converse across
one, an upper bound of two on both sides suffices.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open OrdinateCollisionCertificate DyadicAnchoredSinePairs

def shiftHat (r c x : ℝ) := max 0 (1-|x-c|/r)

theorem shiftHat_cont (r c : ℝ) : Continuous (shiftHat r c) := by
  unfold shiftHat
  fun_prop

theorem shiftHat_int {r : ℝ} (hr : 0 < r) (c : ℝ) (g : ℝ → ℝ) :
    (∫ x in c - r..c + r, shiftHat r c x * g x) =
      ∫ u in (-r)..r, (1-|u|/r) * g (u+c) := by
  have h := intervalIntegral.integral_comp_add_right (a:=-r) (b:=r)
    (fun x => shiftHat r c x * g x) c
  rw [neg_add_eq_sub,add_comm r c] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by linarith : -r ≤ r)] at hu
  simp only [shiftHat,add_sub_cancel_right,
    max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr (abs_le.mpr hu)))]

theorem shifted_integral (T c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in c - r..c + r, shiftHat r c x * foldedZeroPower T x) =
      2 * r * shiftedPairs T r c := by
  rw [shiftHat_int hr, mul_comm (2 : ℝ),mul_assoc,← highTriangle_exact T c hr,
    highTriangle,← mul_assoc,mul_one_div,div_self hr.ne',one_mul]

theorem shifted_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (c : ℝ) :
    0 ≤ shiftedPairs T r c := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*r by positivity)
  rw [← shifted_integral T c hr]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x _
  apply mul_nonneg (le_max_left _ _)
  rw [fold_power]
  exact div_nonneg (by positivity) (flatBandMass_pos ht).le

private theorem affine_hat {r : ℝ} (hr : 0 < r) (c : ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (A : ℝ) (h : ∀ x : ℝ, g (x + c) + g (-x + c) = 4 * A) :
    (∫ x in c - r..c + r, shiftHat r c x * g x) = 2 * r * A := by
  let f := fun u : ℝ => (1-|u|/r) * g (u+c)
  have hf : Continuous f := by unfold f; fun_prop
  rw [shiftHat_int hr,fold_spectral_integral r f hf]
  have he : (∫ x in (0 : ℝ)..r, f x + f (-x)) =
      ∫ x in (0 : ℝ)..r, (1-x/r) * (4*A) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    simp only [f,abs_neg,abs_of_nonneg hx.1,← mul_add,h]
  rw [he,intervalIntegral.integral_mul_const,half_integral_one_sub_div hr.ne']
  ring

private theorem affine_upper {c r A ε : ℝ} (hr : 0 < r) (hc : r ≤ c)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x ∈ Icc (c - r) (c + r), 0 ≤ g x)
    (h : ∀ x : ℝ, g (x + c) + g (-x + c) = 4 * A)
    (hu : SpectralIntervalUpper (c - r) (c + r) g) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ A+ε := by
  have hz : shiftHat r c (c-r) = 0 := by
    rw [shiftHat,show c-r-c = -r by ring,abs_neg,abs_of_pos hr,div_self hr.ne']
    simp
  have hb := weighted_spectral_upper (sub_nonneg.mpr hc) (by linarith)
    (shiftHat_cont r c) hg (fun _ => le_max_left _ _) hg0 hu
    (by positivity : 0 < 2 * r*ε)
  filter_upwards [hb] with T ht
  rw [shifted_integral _ _ hr,hz,zero_mul,zero_add,affine_hat hr c g hg A h,← mul_add] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem shifted_low_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ} (hr : 0 < r)
    (hc : r ≤ c) (hc' : c + r ≤ 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ c + ε := by
  apply affine_upper hr hc (g:=fun x => 2*x) (by fun_prop)
    (fun x hx => mul_nonneg (by norm_num) ((sub_nonneg.mpr hc).trans hx.1))
    (fun x => by ring) _ he
  exact fun a b ha hab hb =>
    lowZeroPowerUpper_of_RH hRH a b ((sub_nonneg.mpr hc).trans ha) hab (hb.trans hc')

private theorem across_one (hRH : RiemannHypothesis) (h : HighZeroPowerUpper)
    {u v : ℝ} (hu : 0 ≤ u) : SpectralIntervalUpper u v (fun _ => 2) := by
  intro a b ha hab _ ε he
  have ha' := hu.trans ha
  have low (w : ℝ) (hw : a < w) (hw' : w ≤ 1) (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ T : ℝ in atTop, (∫ x in a..w, foldedZeroPower T x) ≤
        initialSpectralAtom a + (∫ _x in a..w, (2 : ℝ)) + δ := by
    filter_upwards [lowZeroPowerUpper_of_RH hRH a w ha' hw hw' δ hd] with T ht
    refine ht.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
    apply intervalIntegral.integral_mono_on hw.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
    intro x hx
    linarith [hx.2]
  rcases le_or_gt b 1 with hb|hb
  · exact low b hab hb ε he
  rcases le_or_gt 1 a with h₁|h₁
  · exact h b hb.le a b h₁ hab le_rfl ε he
  filter_upwards [low 1 h₁ le_rfl _ (half_pos he),
    h b hb.le 1 b le_rfl hb le_rfl _ (half_pos he)] with T hl hh
  have hf := folded_continuous T
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a 1) (hf.intervalIntegrable 1 b)]
  rw [initialSpectralAtom,if_neg one_ne_zero,intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl ⊢
  linarith only [hl,hh]

theorem shifted_iff_high (hRH : RiemannHypothesis) :
    ShiftedPairUpper ↔ HighZeroPowerUpper := by
  refine ⟨high_of_shifted,?_⟩
  intro h r hr hr' c hc ε he
  exact affine_upper hr (hr'.le.trans hc) continuous_const (fun _ _ => by norm_num)
    (fun _ => by norm_num) (across_one hRH h (by linarith)) he

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_integral

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_low_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_low_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_iff_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_iff_high

end RiemannResearch.Analysis.AnnularPairs
