import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.DyadicWassersteinPrimeCosine

/-!
# Dyadic occurrence sampling for the three shared prime fields

The sum is over actual zeros, retaining analytic multiplicity, in (U, 2U].
The calibration of every field is held at the upper height. The outer
horizontal edge is included, for either sign of the displacement.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate DyadicZeroWasserstein

/-- The window normalization equals the difference of cumulative counts. -/
theorem dyadic_mass_eq_cumulative_difference {U : ℝ} (hU : 0 ≤ U) :
    mass U = (Ncount 0 (2 * U) : ℝ) - (Ncount 0 U : ℝ) := by
  have h := Ncount_add hU (show U ≤ 2 * U by linarith)
  unfold mass
  rw [h, Nat.cast_add]
  ring

/-- Uniformly in the nonnegative observable, including observables whose
calibration changes with U, restriction incurs only a bounded count ratio. -/
theorem eventually_dyadic_nonneg_transfer :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ U : ℝ in atTop, ∀ F : ℂ → ℝ, (∀ z, 0 ≤ F z) →
      massSum U F / mass U ≤ A * (realSum (2*U) F / (Ncount 0 (2*U) : ℝ)) := by
  obtain ⟨c, _, hc, _, hm⟩ := dyadic_mass_bounds
  obtain ⟨B, hB, hb⟩ := exists_count_le_height_log
  refine ⟨4*B/c, by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (9 : ℝ)] with U hm hU F hf
  have hUp : 0 < U := by linarith
  have hL : 0 < Real.log U := Real.log_pos (by linarith)
  have hmpos : 0 < mass U := lt_of_lt_of_le (by positivity) hm.1
  have hmn : mass U ≤ (Ncount 0 (2*U) : ℝ) := by
    unfold mass
    exact_mod_cast (Ncount_mono (a := U) (b := 2*U) (c := 0) (d := 2*U) hUp.le le_rfl)
  have hnp := hmpos.trans_le hmn
  have hlog : Real.log (2*U) ≤ 2*Real.log U := by
    rw [Real.log_mul (by norm_num) hUp.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ U)]
  have hratio : (Ncount 0 (2*U) : ℝ) ≤ (4*B/c) * mass U := calc
    _ ≤ B*(2*U)*Real.log (2*U) := by
      simpa only [mul_assoc] using hb (2*U) (by linarith)
    _ ≤ B*(2*U)*(2*Real.log U) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (4*B/c)*(c*U*Real.log U) := by field_simp [hc.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm.1 (by positivity)
  have hs (t : ℝ) : 0 ≤ realSum t F := by
    apply realSum_nonneg
    exact fun z _ => hf z
  apply (div_le_iff₀ hmpos).mpr
  calc
    _ ≤ realSum (2*U) F := by rw [massSum_eq_realSum_sub hUp.le F]; exact sub_le_self _ (hs U)
    _ = (realSum (2*U) F / (Ncount 0 (2*U) : ℝ)) * (Ncount 0 (2*U) : ℝ) :=
      (div_mul_cancel₀ _ hnp.ne').symm
    _ ≤ (realSum (2*U) F / (Ncount 0 (2*U) : ℝ)) * ((4*B/c) * mass U) :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg (hs _) hnp.le)
    _ = _ := by ring

/-- Draw one occurrence uniformly from the half-open height window. Both
outer boundaries count as exceptional. -/
def dyadicExteriorFraction (U d : ℝ) : ℝ :=
  massSum U (fun ρ => if d ≤ |ρ.re - 1/2| then 1 else 0) / mass U

/-- Discarding the exterior from the unconditioned dyadic average costs at
most the sup bound of a test times the exterior probability. The test may
observe all three fields together through the one common zero label. -/
theorem dyadic_discarded_bounded_test (U d B : ℝ) (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ B) :
    |massSum U (fun z => if d ≤ |z.re-1/2| then f z else 0) / mass U| ≤
      B * dyadicExteriorFraction U d := by
  have hm : 0 ≤ mass U := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hm, dyadicExteriorFraction, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm
  unfold massSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : d ≤ |i.1.val.re-1/2|
  · simpa only [if_pos hi, mul_one] using hf i.1.val
  · simp only [if_neg hi, abs_zero, mul_zero, le_refl]

def dyadicMarkWidth (T g : ℝ) : ℝ :=
  ((3/2) * Real.log (Real.log T) + (3/4)*g) / Real.log T

private theorem doubleHeight_atTop :
    Tendsto (fun U : ℝ => 2*U) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num)

/-- A fixed change of one in the surplus lets the strict exponential tail
charge labels exactly on the prescribed boundary. No union over fields occurs. -/
theorem dyadic_exterior_inclusive_ingham_margin :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ g : ℝ, 1 ≤ g →
      dyadicExteriorFraction U (dyadicMarkWidth (2*U) g) ≤ C * Real.exp (-g) := by
  obtain ⟨A, hA, hmove⟩ := eventually_dyadic_nonneg_transfer
  obtain ⟨B, hB, htail⟩ := exceptional_fraction_ingham_margin
  refine ⟨A*B*Real.exp 1, by positivity, ?_⟩
  filter_upwards [hmove, doubleHeight_atTop.eventually htail,
    eventually_gt_atTop (1 : ℝ)] with U hm hb hU g hg
  let T := 2*U
  let d := dyadicMarkWidth T g
  let d' := dyadicMarkWidth T (g-1)
  let F : ℂ → ℝ := fun ρ => if d ≤ |ρ.re-1/2| then 1 else 0
  have hL : 0 < Real.log T := Real.log_pos (by dsimp [T]; linarith)
  have hdd : d' < d := by
    apply (div_lt_div_iff_of_pos_right hL).mpr
    linarith
  have hF (ρ : ℂ) : 0 ≤ F ρ := by dsimp [F]; split_ifs <;> norm_num
  have hsum : realSum T F ≤ strictTail T d' := by
    rw [strictTail_eq_realSum, realSum_eq_copies, realSum_eq_copies]
    apply Finset.sum_le_sum
    intro z _
    dsimp [F]
    by_cases hz : d ≤ |z.1.1.re-1/2|
    · rw [if_pos hz, if_pos (hdd.trans_le hz)]
    · rw [if_neg hz]
      split_ifs <;> norm_num
  have hs : strictTail T d' / (Ncount 0 T : ℝ) ≤ B * Real.exp (-(g-1)) :=
    hb (g-1) (sub_nonneg.mpr hg)
  calc
    _ ≤ A*(realSum T F / (Ncount 0 T : ℝ)) := hm F hF
    _ ≤ A*(strictTail T d' / (Ncount 0 T : ℝ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)) hA.le
    _ ≤ A*(B*Real.exp (-(g-1))) := mul_le_mul_of_nonneg_left hs hA.le
    _ = _ := by rw [show -(g-1)=1+(-g) by ring, Real.exp_add]; ring

theorem tendsto_dyadic_exterior_inclusive_ingham (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun U : ℝ => dyadicExteriorFraction U (dyadicMarkWidth (2*U) (g (2*U))))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := dyadic_exterior_inclusive_ingham_margin
  have hgg := hg.comp doubleHeight_atTop
  apply squeeze_zero' (Eventually.of_forall fun U => by
    unfold dyadicExteriorFraction massSum mass
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    dsimp only
    split_ifs <;> norm_num) _
    (by simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgg).const_mul C)
  filter_upwards [hc, hgg.eventually_ge_atTop 1] with U h hp
  exact h _ hp

theorem dyadic_exterior_fraction_inverse_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      dyadicExteriorFraction U (inghamMarkCut (2*U)) ≤ C / (Real.log (2*U))^2 := by
  obtain ⟨C, hC, hc⟩ := dyadic_exterior_inclusive_ingham_margin
  refine ⟨C, hC, ?_⟩
  have hx := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp doubleHeight_atTop
  filter_upwards [hc, hx.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with U h hX hU
  let T := 2*U
  let L := Real.log T
  let X := Real.log L
  have hL : 0 < L := Real.log_pos (by dsimp [T]; linarith)
  change 1 ≤ X at hX
  have hw : dyadicMarkWidth T (2*X) = inghamMarkCut T := by
    dsimp [dyadicMarkWidth, inghamMarkCut, X, L]; ring
  have hp : Real.exp (2*X) = L^2 := by
    rw [show (2:ℝ)*X=(2:ℕ)*X by norm_num, Real.exp_nat_mul, Real.exp_log hL]
  have hb : dyadicExteriorFraction U (dyadicMarkWidth T (2*X)) ≤ C*Real.exp (-(2*X)) :=
    h _ (by linarith)
  rw [hw, Real.exp_neg, hp] at hb
  simpa only [div_eq_mul_inv] using hb

/-- All three views use the upper-height prime array for the entire average. -/
def dyadicMeanSquareDiscrepancy (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (U : ℝ) : ℝ :=
  massSum U (fun ρ => dist (three K order (2*U) ρ)
    (diagonal (observation K .orbit order (2*U) ρ))^2) / mass U

theorem eventually_dyadic_mean_square_discrepancy_ingham_rate
    (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, dyadicMeanSquareDiscrepancy K order U ≤
      C * ((Real.log (Real.log (2*U)))^6 / (Real.log (2*U))^2) := by
  obtain ⟨A, hA, hm⟩ := eventually_dyadic_nonneg_transfer
  obtain ⟨B, hB, hb⟩ := eventually_mean_square_discrepancy_ingham_rate K order
  refine ⟨A*B, by positivity, ?_⟩
  filter_upwards [hm, doubleHeight_atTop.eventually hb] with U h ht
  let T := 2*U
  let F : ℂ → ℝ := fun ρ => dist (three K order T ρ)
    (diagonal (observation K .orbit order T ρ))^2
  have hs := h F (fun _ => sq_nonneg _)
  rw [realSum_eq_copies] at hs
  change dyadicMeanSquareDiscrepancy K order U ≤ A * meanSquareDiscrepancy K order T at hs
  calc
    _ ≤ _ := hs
    _ ≤ A*(B*((Real.log (Real.log T))^6/(Real.log T)^2)) :=
      mul_le_mul_of_nonneg_left ht hA.le
    _ = _ := by ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.dyadic_exterior_inclusive_ingham_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_exterior_inclusive_ingham_margin

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_dyadic_mean_square_discrepancy_ingham_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_dyadic_mean_square_discrepancy_ingham_rate

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
