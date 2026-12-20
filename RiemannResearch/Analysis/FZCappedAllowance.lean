import RiemannResearch.Analysis.FZCappedUpper
import RiemannResearch.Analysis.MontgomeryGapIntegratedCriterion
import RiemannResearch.Analysis.FZAnnularCapped
import RiemannResearch.Analysis.FZAnnularHistogram
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.FZCappedWindow
import Mathlib.Tactic

/-!
# A uniform allowance for the capped upper test

Use convex secants of the triangle moment. Taking both endpoints
retains the collision term, even for a shell whose enlarged lower
endpoint reaches zero. All bounds hold for arbitrary choices of cuts.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open ActualZeroCollisionCertificate

def atomMass (T : ℝ) := (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))

private theorem atom_nonneg {T : ℝ} (ht : 1 < T) : 0 ≤ atomMass T := by
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  unfold atomMass
  positivity

private theorem window_floor {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ T : ℝ in atTop, q^2 - 1 ≤ unfoldedWindowEnergy T q := by
  rcases hq.eq_or_lt with rfl|hp
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hn : 0 ≤ unfoldedWindowEnergy T 0 := by
      unfold unfoldedWindowEnergy ActualZeroWindowVariance.actualPhysicalTriangleEnergy
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (zero_lt_one.trans ht).le
    linarith only [hn]
  · exact eventually_physicalTriangle_ge_sq_sub hp zero_lt_one

def allowance (B K : ℝ) := 8 + Real.sqrt (K+1+4*Real.log (1+B^2))

private theorem allowance_sq {B K : ℝ} (hk : 0 ≤ K)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ B + allowance B K) :
    K+1+4*Real.log (1+q^2/4) ≤ allowance B K ^ 2 := by
  let h := allowance B K
  have hp : 0 ≤ h := by unfold h allowance; positivity
  have hl : 1+q^2/4 ≤ (1+B^2)*(1+h^2) := by
    have hx : q^2 ≤ (B+h)^2 := pow_le_pow_left₀ hq hu _
    nlinarith only [hx,sq_nonneg (B-h),sq_nonneg B,sq_nonneg h,sq_nonneg (B*h)]
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity)] at he
  have he' := Real.log_le_log (by positivity : 0 < 1+h^2)
    (show 1+h^2 ≤ (1+h)^2 by linarith)
  rw [Real.log_pow,Nat.cast_ofNat] at he'
  have hh : (h-8)^2 = K+1+4*Real.log (1+B^2) := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ 1+B^2 by linarith [sq_nonneg B])
    unfold h allowance
    rw [add_sub_cancel_left,Real.sq_sqrt (by positivity)]
  have h8 : 8 ≤ h := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  change _ ≤ h^2
  linarith only [he,he',hh,h8,Real.log_le_sub_one_of_pos (show 0 < 1+h by positivity)]

private theorem secant_estimate {K B : ℝ} (hk : 0 ≤ K)
    (hw : ∀ q : ℝ, 1 ≤ q → ∀ᶠ T : ℝ in atTop,
      unfoldedWindowEnergy T q ≤ q^2 + 4 * Real.log (1+q^2/4) + K)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ B) :
    ∀ᶠ T : ℝ in atTop, -allowance B K-1 ≤ positiveGapMass T q + atomMass T/2 - q ∧
      positiveGapMass T q + atomMass T/2 - q ≤ allowance B K := by
  let h := allowance B K
  have h8 : 8 ≤ h := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hp : 0 < h := by linarith
  have h₁ : ∀ᶠ T : ℝ in atTop, positiveGapMass T q + atomMass T/2 - q ≤ h := by
    have he : K+1+4*Real.log (1+(q+h)^2/4) ≤ h^2 :=
      allowance_sq hk (by positivity) (by change q+h ≤ B+h; linarith)
    filter_upwards [hw (q+h) (by linarith),window_floor hq,eventually_gt_atTop (1:ℝ)]
      with T ht hf ht'
    have hs := (unfoldedWindowEnergy_secant_bounds ht' hq (lt_add_of_pos_right q hp)).1
    rw [add_sub_cancel_left,le_div_iff₀ hp] at hs
    apply le_of_mul_le_mul_right _ hp
    unfold atomMass
    linarith only [hs,he,ht,hf]
  have h₂ : ∀ᶠ T : ℝ in atTop, -h-1 ≤ positiveGapMass T q + atomMass T/2 - q := by
    by_cases hqh : q-h < 1
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
      linarith only [positiveGapMass_nonneg ht q,atom_nonneg ht,hqh]
    have hle : 1 ≤ q-h := le_of_not_gt hqh
    have he : K+1+4*Real.log (1+(q-h)^2/4) ≤ h^2 :=
      allowance_sq hk (by linarith) (by change q-h ≤ B+h; linarith)
    filter_upwards [hw (q-h) hle,window_floor hq,eventually_gt_atTop (1:ℝ)] with T ht hf ht'
    have hs := (unfoldedWindowEnergy_secant_bounds ht' (zero_le_one.trans hle)
      (sub_lt_self q hp)).2
    rw [sub_sub_cancel,div_le_iff₀ hp] at hs
    apply le_of_mul_le_mul_right _ hp
    unfold atomMass
    linarith only [hs,he,ht,hf,hp]
  filter_upwards [h₁,h₂] with T hr hl
  exact ⟨hl,hr⟩

/-- The uniform additive allowance grows like the square root of log(b+2).
The threshold depends on the shell, and works simultaneously for every cap. -/
theorem capped_allowance_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 ≤ a → a < b →
      ∀ᶠ T : ℝ in atTop, ∀ (α δ s : ℝ) (Z : Finset ℝ) (J : ℕ), 0 < δ → δ ≤ 1 →
        cappedHistogram α T δ s a b Z J ≤
          modelBand a b + 8 + 4*allowance (b+2) K := by
  obtain ⟨K,hk,hw⟩ := window_log_of_RH hRH
  refine ⟨K,hk,?_⟩
  intro a b ha hab
  have hb := ha.trans hab.le
  have hB : 0 ≤ b+2 := by linarith
  have sec := @secant_estimate K (b+2) hk hw
  filter_upwards [sec hB le_rfl,sec (le_max_left 0 (a-2)) (max_le hB (by linarith)),
    sec (by norm_num : (0:ℝ) ≤ 2) (by linarith),sec le_rfl hB,
    eventually_gt_atTop (1:ℝ)] with T hr hl hs hz ht
  intro α δ s Z J hd hd₁
  have hband := histogram_le_band (b := b) ht ha hd α s Z
  rw [band_exact (le_max_left _ _) (max_lt (by linarith) (by linarith))] at hband
  have hat : (if max 0 (a-2*δ) = 0 then atomMass T else 0) ≤ atomMass T := by
    split
    · exact le_rfl
    · exact atom_nonneg ht
  have hcap := (clipping_le_rank ht ha hb hd hd₁ α s Z J).1
  have hm := positiveGapMass_mono ht
  have hh : (0:ℝ) ≤ (if a = 0 then 1 else 0) := by split <;> norm_num
  have hu : atomMass T / 2 ≤ allowance (b+2) K := by
    linarith only [hz.2,positiveGapMass_nonneg ht 0]
  unfold atomMass at hat hu hr hl hs
  linarith only [hband,hat,hcap,hr.2,hl.1,hs.2,hu,
    le_max_right (0:ℝ) (a-2),hm (show b+2*δ ≤ b+2 by linarith),
    hm (show max 0 (a-2) ≤ max 0 (a-2*δ) from max_le_max le_rfl (by linarith)),
    hm (show 2*δ ≤ 2 by linarith),hh,model_lower ha hab]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.capped_allowance_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_allowance_of_RH

end RiemannResearch.Analysis.AnnularPairs
