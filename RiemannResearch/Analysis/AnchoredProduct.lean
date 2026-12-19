import RiemannResearch.Analysis.AnchoredMultiplicity
import RiemannResearch.Analysis.FujiiThirdMomentConsequences
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open ActualZeroHorizontalEnergy MontgomeryFormFactor MontgomeryPoisson
open OrdinateCollisionCertificate GLSSHorizontalThirdMoment
open RiemannResearch.RH.ParetoHorizontalZeroBridge

def repeatFraction (T : ℝ) := 1 - simpleMass T / mass (block T)
def tieProduct (T : ℝ) := repeatFraction T * companionMoment T

theorem repeat_nonneg {T : ℝ} (hm : 0 < mass (block T)) : 0 ≤ repeatFraction T := by
  apply sub_nonneg.mpr
  apply (div_le_one hm).mpr
  unfold simpleMass mass
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · rename_i h
    simp [h]
  · exact Nat.cast_nonneg _

theorem repeat_zero_of_tie_RH (rh : RiemannHypothesis)
    (h : Tendsto tieMean atTop (𝓝 0)) : Tendsto repeatFraction atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact block_mass_pos.mono fun _ hm => repeat_nonneg hm
  · filter_upwards [eventually_gt_atTop (1:ℝ), block_mass_pos] with T ht hm
    exact repeated_le_tie_RH rh ht hm

/-- Each analytic copy injects into its horizontal fibre. -/
private theorem fibre_le {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) :
    zeroMult z ≤ actualOrdinateMultiplicity T z.im := by
  let f : Fin (zeroMult z) → Copies T := fun i => ⟨⟨z,hz⟩,i⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh := congrArg (fun c : Copies T => c.2.val) he
    exact Fin.ext hh
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (fun c : Copies T => copyOrdinate T c = z.im) := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem moment_le_prefix_RH (rh : RiemannHypothesis) (T : ℝ) :
    companionMoment T ≤ horizontalThird (2*T) / mass (block T) := by
  classical
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  have cut : ∀ z ∈ block T, z ∈ cutoff (2*T) := fun _ hz => (Finset.mem_sdiff.mp hz).1
  have inj : Set.InjOn Complex.im ↑(block T) := by
    intro z hz w hw he
    exact Complex.ext ((hall (2*T) z (cut z hz)).trans (hall (2*T) w (cut w hw)).symm) he
  have sub : (block T).image Complex.im ⊆ actualOrdinateSupport (2*T) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    let c : Copies (2*T) := ⟨⟨z,cut z hz⟩,⟨0,multiplicity_pos (cut z hz)⟩⟩
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  unfold companionMoment horizontalThird
  apply div_le_div_of_nonneg_right _ (by unfold mass; positivity)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun y => (actualOrdinateMultiplicity (2*T) y : ℝ)^3) (by intros; positivity))
  rw [Finset.sum_image inj]
  refine Finset.sum_le_sum fun z hz => ?_
  have hp : 1 ≤ (zeroMult z : ℝ) := by exact_mod_cast multiplicity_pos (cut z hz)
  have hle : (zeroMult z : ℝ) ≤ actualOrdinateMultiplicity (2*T) z.im := by
    exact_mod_cast fibre_le (cut z hz)
  calc
    _ ≤ (zeroMult z : ℝ) * (zeroMult z : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
    _ = (zeroMult z : ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle 3

theorem moment_bounded_RH (rh : RiemannHypothesis) (hc : CubicUpper) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in atTop, companionMoment T ≤ K := by
  obtain ⟨C,hC,h⟩ := hc
  have hi : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(T*unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm
  have hd : Tendsto (fun T:ℝ => 2*T) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b/2)).mono fun _ ht => by linarith)
  have ratio : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/mass (block T)) atTop (𝓝 1) := by
    have hr := hi.div anchor_intensity_one one_ne_zero
    rw [div_one] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T hT hM
    have hL := scale_pos hT
    change (_ / (T*unfoldingScale T)) / (_ / (T*unfoldingScale T)) = _
    field_simp
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hd.eventually h, ratio.eventually_lt_const (by norm_num : (1:ℝ)<2),
    block_mass_pos, eventually_ge_atTop (0:ℝ)] with T hb hr hm ht
  have he : (Ncount 0 (2*T):ℝ) = Ncount 0 T + mass (block T) := by
    rw [block_mass ht, Ncount_add (a:=0) (b:=T) ht (by linarith), Nat.cast_add]
  change (Ncount 0 T:ℝ)/mass (block T) < 2 at hr
  have hn := (div_lt_iff₀ hm).mp hr
  apply (moment_le_prefix_RH rh T).trans
  apply (div_le_iff₀ hm).mpr
  change horizontalThird (2*T) ≤ C * (Ncount 0 (2*T):ℝ) at hb
  rw [he] at hb
  nlinarith only [hb, mul_lt_mul_of_pos_left hn hC]

theorem product_iff_repeat_RH (rh : RiemannHypothesis) (hc : CubicUpper) :
    Tendsto tieProduct atTop (𝓝 0) ↔ Tendsto repeatFraction atTop (𝓝 0) := by
  refine ⟨fun h => repeat_zero_of_tie_RH rh (tie_vanish_of_product_RH rh h), fun h => ?_⟩
  obtain ⟨K,_,hk⟩ := moment_bounded_RH rh hc
  have hu := h.mul_const K
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [block_mass_pos] with T hm
    exact mul_nonneg (repeat_nonneg hm) (by unfold companionMoment; positivity)
  · filter_upwards [block_mass_pos,hk] with T hm ht
    exact mul_le_mul_of_nonneg_left ht (repeat_nonneg hm)

theorem product_iff_tie_fujii_RH (rh : RiemannHypothesis) (hf : FujiiThirdMomentAt 2) :
    Tendsto tieProduct atTop (𝓝 0) ↔ Tendsto tieMean atTop (𝓝 0) := by
  exact ⟨fun h => tie_vanish_of_product_RH rh h, fun h =>
    (product_iff_repeat_RH rh (cubicUpper_of_fujii_dyadic hf)).mpr (repeat_zero_of_tie_RH rh h)⟩

theorem density_of_product_RH (rh : RiemannHypothesis) (h : Tendsto tieProduct atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) :=
  (simpleCritical_of_dyadic_ties (tie_vanish_of_product_RH rh h)).1

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
