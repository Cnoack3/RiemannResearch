import RiemannResearch.Analysis.FZWordBands
import RiemannResearch.Analysis.FZWordProfile
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.FZPairProfile
import Mathlib.Tactic

/-!
# A sharp obstruction for nonnegative profiles at every c ≥ 2

The signed hat is the atomic contribution minus the tent notch.
The unit background is removed, just as the equal-label term is
removed in the actual statistic. This calculation is on the spectral
side of the model, not a construction of ordinates.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs.WordProfile
open TentFourierIntegral PairProfile FejerFrequencyGrid MarkedFourierTail


def signedHat (N : ℕ) (c r b : ℝ) :=
  (average N c (fun a => tent r (b-a)) -
    (∫ u in (-r)..r, tent r u * notch N c (b+u))) / r^2

def baseHat (r b : ℝ) :=
  (tent r b - (∫ u in (-r)..r, tent r u * tent 1 (b+u))) / r^2

theorem signedHat_low {N : ℕ} (hN : 0 < N) {c r b : ℝ} (hc : 2 ≤ c)
    (hr : 0 < r) (hu : |b| + r ≤ 1) :
    signedHat N c r b = baseHat r b := by
  have hz : ∀ z, 1 ≤ |z| → tent r z = 0 :=
    fun _ h => tent_eq_zero_of_le_abs (by linarith [abs_nonneg b])
  have h : (∫ u in (-r)..r, tent r u * notch N c (b+u)) =
      ∫ u in (-r)..r, tent r u * tent 1 (b+u) := by
    apply intervalIntegral.integral_congr
    intro u h
    rw [uIcc_of_le (by linarith)] at h
    have hb : |b+u| ≤ 1 := (abs_add_le _ _).trans
      ((add_le_add le_rfl (abs_le.mpr h)).trans hu)
    dsimp only
    rw [notch,low_band hN hc hb (f:=tent 1) (fun _ h' => tent_eq_zero_of_le_abs h')]
  rw [signedHat,h,low_band hN hc (by linarith : |b| ≤ 1) hz]
  rfl

private theorem tent_overlap {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    (∫ u in (-r)..r, tent r u * tent 1 u) = r^2-r^3/3 := by
  let f := fun u => tent r u * tent 1 u
  have hf : Continuous f := (tent_continuous _).mul (tent_continuous _)
  have he (u : ℝ) : f (-u) = f u := by simp [f,tent]
  have hneg := intervalIntegral.integral_comp_neg (a:=0) (b:=r) f
  simp only [he,neg_zero] at hneg
  have hpos : (∫ u in (0:ℝ)..r, f u) = ∫ u in (0:ℝ)..r, (r-u)*(1-u) := by
    apply intervalIntegral.integral_congr
    intro u h
    rw [uIcc_of_le hr.le] at h
    simp only [f,tent,abs_of_nonneg h.1,max_eq_left (sub_nonneg.mpr h.2),
      max_eq_left (sub_nonneg.mpr (h.2.trans hu))]
  let p := fun x : ℝ => r*x - (r+1)*x^2/2 + x^3/3
  have hp (x : ℝ) : HasDerivAt p ((r-x)*(1-x)) x := by
    have h := hasDerivAt_id x
    convert ((h.const_mul r).sub (((h.pow 2).const_mul (r+1)).div_const 2)).add
      ((h.pow 3).div_const 3) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  change (∫ u in (-r)..r, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-r) 0)
    (hf.intervalIntegrable 0 r),← hneg,hpos,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hp x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring

theorem signedHat_high (n : ℕ) {c r : ℝ} (hc : 2 ≤ c) (hr : 0 < r) (hu : r ≤ 1) :
    signedHat (n+1) c r c = (n:ℝ)/(n+1)*(1/r+r/3-1) := by
  have hz : ∀ z, 1 ≤ |z| → tent r z = 0 :=
    fun _ h => tent_eq_zero_of_le_abs (hu.trans h)
  have ha := side_band n hc (x:=0) (by norm_num) hz
  rw [add_zero,show tent r 0 = r by simp [tent,max_eq_left hr.le]] at ha
  have h : (∫ u in (-r)..r, tent r u * notch (n+1) c (c+u)) =
      (n:ℝ)/(n+1) * ∫ u in (-r)..r, tent r u * tent 1 u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u h
    rw [uIcc_of_le (by linarith)] at h
    dsimp only
    rw [notch,side_band n hc ((abs_le.mpr h).trans hu) (f:=tent 1)
      (fun _ h' => tent_eq_zero_of_le_abs h'),mul_left_comm]
  rw [signedHat,ha,h,tent_overlap hr hu]
  field_simp
  ring

theorem signedHat_sharp {c r : ℝ} (hc : 2 ≤ c) (hr : 0 < r) (hu : r ≤ 1) :
    Tendsto (fun n : ℕ => signedHat (n+1) c r c) atTop (𝓝 (1/r+r/3-1)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.const_div_atTop 1)).mul_const (1/r+r/3-1)
  rw [sub_zero,one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have he : 1 - 1/((n:ℝ)+1) = (n:ℝ)/(n+1) := by
    rw [eq_div_iff (by positivity),sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [signedHat_high _ hc hr hu,he]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.signedHat_low' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedHat_low

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.signedHat_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedHat_high

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.signedHat_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedHat_sharp

end RiemannResearch.Analysis.AnnularPairs.WordProfile
