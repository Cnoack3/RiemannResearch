import RiemannResearch.Analysis.FZPairDilation
import RiemannResearch.Analysis.FZPairProfile
import RiemannResearch.Analysis.TentFourierIntegral
import Mathlib.Tactic

/-!
# A three-harmonic comparison with radius-two loss 7/8

Use one minus the order-four Fejér kernel translated by π. Only the first
harmonic contributes to the triangular integrals at radii one and two.
The comparison uses the same two unit atoms as PairProfile.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.PairProfile.Harmonic
open TentFourierIntegral

def gap (u : ℝ) := (3/2)*gapChange 2 u - gapChange 4 u + (1/2)*gapChange 6 u

def spectral (x : ℝ) := (3/2)*correction 2 x - correction 4 x + (1/2)*correction 6 x

def change (r : ℝ) := ∫ x in (0:ℝ)..r, 2*(r-x)*spectral x

private theorem harmonic_le (y : ℝ) :
    3/2 * Real.cos (y*2) - Real.cos (y*4) + 1/2 * Real.cos (y*6) ≤ 1 := by
  rw [show y*4 = 2*(y*2) by ring,show y*6 = 3*(y*2) by ring,
    Real.cos_two_mul,Real.cos_three_mul]
  linarith only [mul_nonneg (sq_nonneg (Real.cos (y*2)))
    (sub_nonneg.mpr (Real.cos_le_one (y*2)))]

theorem gap_nonneg (u : ℝ) : 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gap u := by
  have h1 : Real.sinc (Real.pi*u/2)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*u/2)) 2
  have h2 : Real.sinc (Real.pi*u)^2 ≤ Real.sinc (Real.pi*u/2)^2 := by
    simpa using Dilation.sinc_sq_le (n:=2) (by decide) (Real.pi*u)
  unfold gap gapChange
  linarith only [h1,mul_nonneg (sub_nonneg.mpr (harmonic_le (2*Real.pi*u)))
    (sub_nonneg.mpr h2)]

theorem cosine_transform (x : ℝ) :
    Integrable (fun u => Real.cos (2*Real.pi*u*x) * gap u) ∧
    (∫ u : ℝ, Real.cos (2*Real.pi*u*x) * gap u) = spectral x := by
  obtain ⟨hi,he⟩ := PairProfile.cosine_transform 2 x
  obtain ⟨hj,hf⟩ := PairProfile.cosine_transform 4 x
  obtain ⟨hk,hg⟩ := PairProfile.cosine_transform 6 x
  have h : (fun u => Real.cos (2*Real.pi*u*x) * gap u) = fun u =>
      3/2 * (Real.cos (2*Real.pi*u*x) * gapChange 2 u) -
      Real.cos (2*Real.pi*u*x) * gapChange 4 u +
      1/2 * (Real.cos (2*Real.pi*u*x) * gapChange 6 u) := by
    funext u
    unfold gap
    ring
  have hsub : Integrable (fun u =>
      3/2 * (Real.cos (2*Real.pi*u*x) * gapChange 2 u) -
        Real.cos (2*Real.pi*u*x) * gapChange 4 u) := (hi.const_mul (3/2 : ℝ)).sub hj
  rw [h,integral_add hsub (hk.const_mul (1/2 : ℝ)),integral_sub (hi.const_mul (3/2 : ℝ)) hj,
    integral_const_mul,integral_const_mul,he,hf,hg]
  exact ⟨hsub.add (hk.const_mul (1/2 : ℝ)),rfl⟩

private theorem far {c x : ℝ} (hc : 2 ≤ c) (hx : c + 1 ≤ |x|) : correction c x = 0 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    rw [correction,bump_zero (by linarith [le_abs_self (x+c)] : 1 ≤ |x+c|),
      bump_zero (by linarith [le_abs_self (x-c)] : 1 ≤ |x-c|)]
    norm_num
  · rw [abs_of_nonpos h] at hx
    rw [correction,bump_zero (by linarith [neg_le_abs (x+c)] : 1 ≤ |x+c|),
      bump_zero (by linarith [neg_le_abs (x-c)] : 1 ≤ |x-c|)]
    norm_num

private theorem bounds {c : ℝ} (hc : 2 ≤ c) (x : ℝ) :
    -(1/2) ≤ correction c x ∧ correction c x ≤ 1/2 := by
  have hu (t : ℝ) : bump t ≤ 1 := by
    unfold bump tent
    have h : max (1-|t|) 0 ≤ 1 := max_le (by linarith [abs_nonneg t]) zero_le_one
    linarith [le_max_right (1/2-|t|) (0:ℝ)]
  rcases le_total 0 x with h|h
  · rw [correction,bump_zero (by linarith [le_abs_self (x+c)] : 1 ≤ |x+c|)]
    constructor <;> linarith [bump_floor (x-c),hu (x-c)]
  · rw [correction,bump_zero (by linarith [neg_le_abs (x-c)] : 1 ≤ |x-c|)]
    constructor <;> linarith [bump_floor (x+c),hu (x+c)]

theorem band {x : ℝ} (h : |x| ≤ 1) : spectral x = 0 := by
  rw [spectral,band_unchanged (by linarith : |x| ≤ 2-1),
    band_unchanged (by linarith : |x| ≤ 4-1),band_unchanged (by linarith : |x| ≤ 6-1)]
  ring

theorem spectral_nonneg (x : ℝ) : 0 ≤ min |x| 1 + spectral x := by
  rcases le_total |x| 1 with h|h
  · rw [band h,add_zero]
    exact le_min (abs_nonneg _) zero_le_one
  rw [min_eq_right h,spectral]
  rcases le_total |x| 3 with h3|h3
  · rw [band_unchanged (by linarith : |x| ≤ 4-1),band_unchanged (by linarith : |x| ≤ 6-1)]
    linarith [(bounds (c:=2) le_rfl x).1]
  rw [far (c:=2) le_rfl (by linarith : 2+1 ≤ |x|)]
  linarith [(bounds (c:=4) (by norm_num) x).2,(bounds (c:=6) (by norm_num) x).1]

theorem change_eq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    change r = 3/2 * tentChange 2 r := by
  unfold change tentChange
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hr] at hx
  have h : |x| ≤ 2 := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hr'
  change 2*(r-x)*spectral x = _
  rw [spectral,band_unchanged (by linarith : |x| ≤ 4-1),band_unchanged (by linarith : |x| ≤ 6-1)]
  ring

theorem three_harmonics :
    (∀ u, 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gap u) ∧
    (∀ x, 0 ≤ min |x| 1 + spectral x) ∧
    (∀ x : ℝ, |x| ≤ 1 → spectral x = 0) ∧
    (∀ x : ℝ, Integrable (fun u => Real.cos (2*Real.pi*u*x) * gap u) ∧
      (∫ u : ℝ, Real.cos (2*Real.pi*u*x) * gap u) = spectral x) ∧
    1 + (4 * change 1 - change 2) = 7/8 := by
  refine ⟨gap_nonneg,spectral_nonneg,fun x hx => band hx,cosine_transform,?_⟩
  rw [change_eq zero_le_one (by norm_num),change_eq (by norm_num : (0:ℝ) ≤ 2) le_rfl]
  have h := dyadic_change (c:=2) le_rfl
  rw [show (2:ℝ)/2 = 1 by norm_num] at h
  linarith only [h]

/-- info: 'RiemannResearch.Analysis.PairProfile.Harmonic.three_harmonics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_harmonics

end RiemannResearch.Analysis.PairProfile.Harmonic
