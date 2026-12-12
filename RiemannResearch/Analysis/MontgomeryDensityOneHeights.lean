import RiemannResearch.Analysis.ZeroPairTrace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount

/-! # Removing a set of heights of density zero in cumulative PCC

For the cumulative strict pair count of Goldston, Lee, Schettler and Suriajaya,
*Pair Correlation Conjecture for the zeros of the Riemann zeta-function I*,
https://doi.org/10.1112/mtk.70127, (1.3)–(1.5), asymptotically adjacent good
heights sandwich the full count if we also slightly adjust the width. We
only require convergence on positive rational widths at good heights.
This argument concerns the cutoff T, not deletion of individual zeros.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate MontgomeryPrimeTrace

/-- Measure of exceptional real heights up to T. -/
def missingLength (S : Set ℝ) (T : ℝ) : ℝ := volume.real (Ioc 0 T \ S)

def HeightDensityOne (S : Set ℝ) : Prop :=
  Tendsto (fun T => missingLength S T / T) atTop (𝓝 0)

private theorem interval_hits {S : Set ℝ} {a b X : ℝ} (ha : 0 ≤ a) (hb : b ≤ X)
    (hlen : missingLength S X < b-a) : ∃ t ∈ S, a < t ∧ t ≤ b := by
  by_contra! hn
  have hs : Ioc a b ⊆ Ioc 0 X \ S := by
    intro t ht
    exact ⟨⟨ha.trans_lt ht.1, ht.2.trans hb⟩,fun hm => (hn t hm ht.1).not_ge ht.2⟩
  have hf : volume (Ioc (0 : ℝ) X \ S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono diff_subset) measure_Ioc_lt_top)
  have hh := measureReal_mono hs hf
  rw [Real.volume_real_Ioc] at hh
  exact hlen.not_ge ((le_max_left _ _).trans hh)

/-- Two good heights whose relative distances from T go to zero. -/
theorem HeightDensityOne.bracket {S : Set ℝ} (h : HeightDensityOne S) :
    ∃ U V : ℝ → ℝ, Tendsto (fun T => U T / T) atTop (𝓝 1) ∧
      Tendsto (fun T => V T / T) atTop (𝓝 1) ∧
      ∀ᶠ T : ℝ in atTop, U T ∈ S ∧ V T ∈ S ∧ U T ≤ T ∧ T ≤ V T := by
  classical
  let r := fun T : ℝ => missingLength S (2*T) + 1
  have hr : Tendsto (fun T => r T / T) atTop (𝓝 0) := by
    unfold HeightDensityOne at h
    have hd := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have hh := (hd.const_mul 2).add (tendsto_id.const_div_atTop (1 : ℝ))
    rw [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    simp only [Function.comp_apply, id_eq, r]
    field_simp
    <;> ring
  let U := fun T : ℝ => Classical.epsilon fun u => u ∈ S ∧ T-r T < u ∧ u ≤ T
  let V := fun T : ℝ => Classical.epsilon fun v => v ∈ S ∧ T < v ∧ v ≤ T+r T
  have he : ∀ᶠ T : ℝ in atTop, (U T ∈ S ∧ T-r T < U T ∧ U T ≤ T) ∧
      (V T ∈ S ∧ T < V T ∧ V T ≤ T+r T) := by
    filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℝ)] with T hrT ht
    have hs := (div_lt_one ht).mp hrT
    have ha := interval_hits (S := S) (a := T-r T) (b := T) (X := 2*T)
      (by linarith) (by linarith) (by unfold r; linarith)
    have hb := interval_hits (S := S) (a := T) (b := T+r T) (X := 2*T)
      ht.le (by linarith) (by unfold r; linarith)
    exact ⟨Classical.epsilon_spec ha, Classical.epsilon_spec hb⟩
  refine ⟨U,V,?_,?_,he.mono fun _ ht => ⟨ht.1.1,ht.2.1,ht.1.2.2,ht.2.2.1.le⟩⟩
  · have hl := hr.const_sub 1
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with T ht hp
      have hw := div_le_div_of_nonneg_right ht.1.2.1.le hp.le
      rwa [sub_div, div_self hp.ne'] at hw
    · filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with T ht hp
      exact (div_le_one hp).mpr ht.1.2.2
  · have hu := hr.const_add 1
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with T ht hp
      exact (one_le_div hp).mpr ht.2.2.1.le
    · filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with T ht hp
      have hw := div_le_div_of_nonneg_right ht.2.2.2 hp.le
      rwa [add_div, div_self hp.ne'] at hw

private theorem cutoff_pos {T : ℝ} (ht : 1 < T) : 0 < unfoldedCutoff T :=
  div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)

/-- Increase the height and the physical gap, keeping analytic multiplicities. -/
theorem positiveGapMass_raw_mono {U V x y : ℝ} (hu : 1 < U) (huv : U ≤ V)
    (hxy : x * Real.log V ≤ y * Real.log U) :
    positiveGapMass U x * unfoldedCutoff U ≤ positiveGapMass V y * unfoldedCutoff V := by
  have hv := hu.trans_le huv
  have hlu := Real.log_pos hu
  have hlv := Real.log_pos hv
  have hs : cutoff U ⊆ cutoff V := by
    intro z hz
    obtain ⟨hz',h0,hU⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨hz',h0,hU.trans huv⟩
  have hk (a b : ℝ) : zeroPairStep U x a b ≤ zeroPairStep V y a b := by
    unfold zeroPairStep unfoldingScale
    split_ifs with ha hb
    · exact le_rfl
    · exfalso
      apply hb
      refine ⟨mul_pos (by positivity) (pos_of_mul_pos_right ha.1 (by positivity)), ?_⟩
      apply le_of_mul_le_mul_right _ hlu
      have hm := mul_le_mul_of_nonneg_left ha.2 hlv.le
      simp only [div_eq_mul_inv] at hm ⊢
      linarith only [hm,hxy]
    · norm_num
    · exact le_rfl
  have hn (a b : ℝ) : 0 ≤ zeroPairStep V y a b := by
    unfold zeroPairStep
    split <;> norm_num
  rw [positiveGapMass_eq_zeroPairSum, positiveGapMass_eq_zeroPairSum,
    div_mul_cancel₀ _ (cutoff_pos hu).ne', div_mul_cancel₀ _ (cutoff_pos hv).ne']
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun z _ _ => Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (hn z.im w.im)))
  apply Finset.sum_le_sum
  intro z _
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun w _ _ => mul_nonneg (by positivity) (hn z.im w.im)))
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hk z.im w.im) (by positivity)

private theorem nearby_scale {U : ℝ → ℝ}
    (hu : Tendsto (fun T => U T / T) atTop (𝓝 1)) :
    Tendsto U atTop atTop ∧
    Tendsto (fun T => Real.log (U T) / Real.log T) atTop (𝓝 1) ∧
    Tendsto (fun T => unfoldedCutoff (U T) / unfoldedCutoff T) atTop (𝓝 1) := by
  have ht : Tendsto U atTop atTop := by
    apply (hu.pos_mul_atTop zero_lt_one tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_mul_cancel₀ _ hT.ne'
  have hl : Tendsto (fun T => Real.log (U T) / Real.log T) atTop (𝓝 1) := by
    have hlog := hu.log one_ne_zero
    rw [Real.log_one] at hlog
    have hh := (hlog.mul (Real.tendsto_log_atTop.const_div_atTop 1)).add_const 1
    rw [zero_mul,zero_add] at hh
    apply hh.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1 : ℝ)] with T hU hT
    have hL := Real.log_pos hT
    rw [Real.log_div hU.ne' (zero_lt_one.trans hT).ne']
    field_simp
    <;> ring
  refine ⟨ht,hl,?_⟩
  have he := hu.mul hl
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have h0 := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  unfold unfoldedCutoff
  field_simp

/-- Exceptional heights can depend on the rational width. -/
def DensityOneHeightPCC : Prop :=
  ∀ q : ℚ, 0 < q → ∃ S : Set ℝ, HeightDensityOne S ∧
    Tendsto (fun T => positiveGapMass T q) (atTop ⊓ 𝓟 S) (𝓝 (sineGapMass q))

private theorem nearby_good {q : ℚ} {S : Set ℝ} {U : ℝ → ℝ}
    (hu : Tendsto (fun T => U T / T) atTop (𝓝 1)) (hm : ∀ᶠ T in atTop, U T ∈ S)
    (hp : Tendsto (fun T => positiveGapMass T q) (atTop ⊓ 𝓟 S) (𝓝 (sineGapMass q))) :
    Tendsto (fun T => positiveGapMass (U T) q * (unfoldedCutoff (U T) / unfoldedCutoff T))
      atTop (𝓝 (sineGapMass q)) := by
  obtain ⟨ht,_,hd⟩ := nearby_scale hu
  have hi : Tendsto U atTop (atTop ⊓ 𝓟 S) := tendsto_inf.mpr ⟨ht,tendsto_principal.mpr hm⟩
  simpa only [Function.comp_apply, mul_one] using (hp.comp hi).mul hd

/-- A density-one set of cutoff heights cannot hide a failure of cumulative
strict PCC. The proof uses no zero-density estimate or model for the ties. -/
theorem positiveGapPCC_of_density_one_heights (h : DensityOneHeightPCC) :
    PositiveGapPCC := by
  apply positiveGapPCC_of_pointwise
  intro q hq
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨x,hx,hxq⟩ := exists_rat_btwn (max_lt hq (by linarith : q - (sineGapMass q-a) < q))
    have hx0 := (le_max_left _ _).trans_lt hx
    obtain ⟨S,hS,hp⟩ := h x (by exact_mod_cast hx0)
    obtain ⟨U,V,hu,_,hb⟩ := hS.bracket
    have hx' : a < sineGapMass x := by
      linarith only [(le_max_right _ _).trans_lt hx,(sineGapMass_increment_bounds hxq.le).2]
    have hg := nearby_good hu (hb.mono fun _ ht => ht.1) hp
    obtain ⟨ht,hl,_⟩ := nearby_scale hu
    have hlog := hl.const_mul q
    rw [mul_one] at hlog
    filter_upwards [hg.eventually (lt_mem_nhds hx'),hb,ht.eventually (eventually_gt_atTop 1),
      hlog.eventually (lt_mem_nhds hxq),eventually_gt_atTop (1:ℝ)] with T hs hb' hU hw hT
    have hl' : (x : ℝ) * Real.log T ≤ q * Real.log (U T) := by
      rw [← mul_div_assoc] at hw
      exact ((lt_div_iff₀ (Real.log_pos hT)).mp hw).le
    have he := positiveGapMass_raw_mono hU hb'.2.2.1 hl'
    apply hs.trans_le
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (cutoff_pos hT)).mpr he
  · intro b hb
    obtain ⟨x,hqx,hx⟩ := exists_rat_btwn (show q < q + (b-sineGapMass q) by linarith)
    have hx0 := hq.trans hqx
    obtain ⟨S,hS,hp⟩ := h x (by exact_mod_cast hx0)
    obtain ⟨U,V,_,hv,hbr⟩ := hS.bracket
    have hx' : sineGapMass x < b := by
      linarith only [hx,(sineGapMass_increment_bounds hqx.le).2]
    have hg := nearby_good hv (hbr.mono fun _ ht => ht.2.1) hp
    have hlog := (nearby_scale hv).2.1.const_mul q
    rw [mul_one] at hlog
    filter_upwards [hg.eventually (gt_mem_nhds hx'),hbr,hlog.eventually (gt_mem_nhds hqx),
      eventually_gt_atTop (1:ℝ)] with T hs hb' hw hT
    have hl' : q * Real.log (V T) ≤ (x : ℝ) * Real.log T := by
      rw [← mul_div_assoc] at hw
      exact ((div_lt_iff₀ (Real.log_pos hT)).mp hw).le
    have he := positiveGapMass_raw_mono hT hb'.2.2.2 hl'
    apply lt_of_le_of_lt _ hs
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (cutoff_pos hT)).mpr he

theorem positiveGapPCC_iff_density_one_heights :
    PositiveGapPCC ↔ DensityOneHeightPCC := by
  refine ⟨?_,positiveGapPCC_of_density_one_heights⟩
  intro h q hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨univ,?_,?_⟩
  · simp [HeightDensityOne, missingLength]
  · apply Tendsto.mono_left _ inf_le_left
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h q q hr le_rfl (ε/2) (half_pos hε)] with T ht
    rw [Real.dist_eq]
    exact (ht q ⟨le_rfl,le_rfl⟩).trans_lt (half_lt_self hε)

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.positiveGapPCC_iff_density_one_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_density_one_heights

end RiemannResearch.Analysis.MontgomeryPositiveGap
