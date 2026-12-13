import RiemannResearch.Analysis.RunSelfAlias
import RiemannResearch.Analysis.RiseVisibility
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The one-progression density alternative

Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Theorem 7. Under failure of RH,
each sufficiently large successful slope consumes a different actual zero.
Even the union over all progression indices has density zero.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- A choice of one index, possibly made after observing the slope. -/
def OneSuccess (j : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ riseRadius (testValuation j k) (1 / (j : ℝ))

theorem all_progressions_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    (k : ℕ) : 1 < riseRadius (testValuation j k) (1 / (j : ℝ)) := by
  have hp : 0 < j := by omega
  have hb : 0 < 1 / (j : ℝ) := by positivity
  have hr (z : ℂ) (hz : z ∈ modes j) : rate j z < 1 / (j : ℝ) :=
    (rate_lt hj hz).trans_le ((le_abs_self _).trans ((displacement_le_maximal hz).trans
      ((maximalDisplacement_eq_zero_iff_RH.mpr h).le.trans hb.le)))
  obtain ⟨c,_,hc,hu⟩ := rise_radius_of_rates hb hr
  obtain ⟨hv,he⟩ := testValuation_spec hj k
  apply lt_of_lt_of_le _ (hu _ hv he)
  rw [ENNReal.one_lt_ofReal, Real.one_lt_exp_iff]
  exact mul_pos (stride_pos _) (sub_pos.mpr hc)

private theorem need_partner (h : ¬RiemannHypothesis) :
    ∃ z : ℂ, 0 < z.im ∧ ∀ᶠ j : ℕ in atTop, OneSuccess j →
      ∃ w ∈ modes j, w ≠ z ∧ 0 < rate j w ∧ rate j w = rate j z := by
  have hd := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  obtain ⟨j₀,h4,d,hd',⟨z,hz⟩,_⟩ := leading_above le_rfl hd
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  have hgap := (hd'.trans_eq he.symm).trans (rate_lt h4 hm)
  obtain ⟨c,hc,hc'⟩ := exists_between hgap
  have ht : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have ht' := ht.add ht
  rw [add_zero] at ht'
  refine ⟨z,(mem_cutoff.mp hm).2.1,?_⟩
  filter_upwards [fixed_mode_above hm hc', ht'.eventually_lt_const hc, eventually_ge_atTop 5,
    eventually_no_self (-z.im/Real.pi) (-z.im*z.re/(2*Real.pi))] with j hj hl hj5 hn
  rintro ⟨k,hk⟩
  have hp : 0 < j := by omega
  have hb : 0 < 1 / (j : ℝ) := by positivity
  obtain ⟨hv,hj'⟩ := testValuation_spec (by omega : 4 ≤ j) k
  have hi : (z,true) ∈ signedModes j := Finset.mem_product.mpr ⟨hj.1,Finset.mem_univ _⟩
  obtain ⟨⟨w,e⟩,hw,hr,m,hmo,hme⟩ := odd_partner hv hj' (add_pos hb hb)
    (term_test_of_unit_disk hb hk) hi (hl.trans hj.2).le
  change rate j w = rate j z at hr
  refine ⟨w,(Finset.mem_product.mp hw).1,?_,((hc.trans hj.2).trans_eq hr.symm),hr⟩
  intro hwz
  subst w
  cases e with
  | false =>
    apply hn k
    refine ⟨m,hmo,?_⟩
    rw [← hme]
    congr 1
    simp only [cycleFrequency, signedFrequency, Bool.false_eq_true, ↓reduceIte, freq]
    field_simp
    ring
  | true =>
    rw [sub_self, mul_zero] at hme
    have hem : m = 0 := by exact_mod_cast hme.symm
    exact (Int.not_even_iff_odd.mpr hmo) (by rw [hem]; exact ⟨0,by norm_num⟩)

/-- Distinct positive ordinates cannot have the same rate at two slopes. -/
private theorem partner_unique {z w : ℂ} (hw : w ≠ z) (hz : 0 < z.im) (hp : 0 < w.im)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : rate a w = rate a z) (h₂ : rate b w = rate b z) : a = b := by
  by_contra hn
  have hne : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  unfold rate at h₁ h₂
  field_simp at h₁ h₂
  have hr : w.re = z.re := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((a:ℝ)-b) * (w.re-z.re) = 0 by
      linarith only [h₁,h₂])).resolve_left hne
  rw [hr] at h₁
  apply hw
  refine Complex.ext hr ?_
  nlinarith only [h₁, hz, hp]

private theorem partner_height {J j : ℕ} (hj : 4 ≤ j) (hJ : j ≤ J) {w : ℂ}
    (hw : w ∈ modes j) (hr : 0 < rate j w) : w ∈ cutoff (2 * Real.sqrt J) := by
  obtain ⟨hx,hp,_⟩ := mem_cutoff.mp hw
  refine mem_cutoff.mpr ⟨hx,hp,?_⟩
  obtain ⟨_,hl,hu⟩ := hx
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hJ' : (j:ℝ) ≤ J := by exact_mod_cast hJ
  have h0 : 0 ≤ rate j w := hr.le
  unfold rate at h0
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 4 * (j:ℝ))] at h0
  have hs : w.im^2 < 2 * (j : ℝ) + 3 / 4 := by
    nlinarith only [h0, mul_pos (sub_pos.mpr hu) (show 0 < 4*(j : ℝ)+w.re+1 by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) J), Real.sqrt_nonneg (J:ℝ)]

open scoped Classical in
/-- Successful slopes from 4 through J inclusive, with a free progression index. -/
def successfulSlopes (J : ℕ) := (Finset.Icc 4 J).filter OneSuccess

theorem successfulSlopes_bound (h : ¬RiemannHypothesis) :
    ∃ N : ℕ, ∀ J : ℕ, (successfulSlopes J).card ≤ N + Ncount 0 (2 * Real.sqrt J) := by
  classical
  obtain ⟨z,hz,he⟩ := need_partner h
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun J => ?_⟩
  let S := successfulSlopes J
  let F := S.filter (fun j => N ≤ j)
  have spec (j : ℕ) (hj : j ∈ F) :
      4 ≤ j ∧ j ≤ J ∧ N ≤ j ∧ OneSuccess j := by
    obtain ⟨hj',hn⟩ := Finset.mem_filter.mp hj
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hj'
    exact ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,hn,hs⟩
  have hex (j : ℕ) (hj : j ∈ F) : ∃ w ∈ modes j, w ≠ z ∧ 0 < rate j w ∧ rate j w = rate j z :=
    hN j (spec j hj).2.2.1 (spec j hj).2.2.2
  choose! w hw hd hr heq using hex
  have hi : F.card ≤ (cutoff (2 * Real.sqrt J)).card := by
    apply Finset.card_le_card_of_injOn w
    · intro j hj
      exact partner_height (spec j hj).1 (spec j hj).2.1 (hw j hj) (hr j hj)
    · intro a ha b hb hab
      have h₁ := (spec a ha).1
      have h₂ := (spec b hb).1
      apply partner_unique (hd a ha) hz (mem_cutoff.mp (hw a ha)).2.1
        (by omega) (by omega) (heq a ha)
      rw [hab]
      exact heq b hb
  have hm : (cutoff (2 * Real.sqrt J)).card ≤ Ncount 0 (2 * Real.sqrt J) := by
    rw [count_eq_sum]
    exact (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw' => multiplicity_pos hw')
  have hsub : S ⊆ Finset.range N ∪ F := by
    intro j hj
    rcases lt_or_ge j N with hlt | hge
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr hlt))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hj,hge⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_range _).le (hi.trans hm)))

private theorem height_limit :
    Tendsto (fun J : ℕ => 2 * Real.sqrt J) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)

theorem successfulSlopes_log_bound (h : ¬RiemannHypothesis) :
    ∃ N : ℕ, ∀ᶠ J : ℕ in atTop, ((successfulSlopes J).card : ℝ) ≤
      N + 2 * Real.sqrt J * Real.log (2 * Real.sqrt J) := by
  obtain ⟨N,hn⟩ := successfulSlopes_bound h
  have hc := eventually_count_le_log_of_lt (c := 1)
    (by rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith [Real.pi_gt_three])
  refine ⟨N,?_⟩
  filter_upwards [height_limit.eventually hc] with J hj
  rw [one_mul] at hj
  exact le_trans (by exact_mod_cast hn J :
    ((successfulSlopes J).card:ℝ) ≤ (N:ℝ) + Ncount 0 (2 * Real.sqrt J))
      (add_le_add_right hj _)

theorem successfulSlopes_density_zero (h : ¬RiemannHypothesis) :
    Tendsto (fun J : ℕ => ((successfulSlopes J).card : ℝ) / J) atTop (𝓝 0) := by
  obtain ⟨N,hn⟩ := successfulSlopes_log_bound h
  have h₁ : Tendsto (fun J : ℕ => (N:ℝ) / J) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (N:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht := h₁.add ((h₂.comp height_limit).const_mul 4)
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hn,eventually_gt_atTop 0] with J hj hp
  apply (div_le_div_of_nonneg_right hj (Nat.cast_nonneg J)).trans_eq
  simp only [Function.comp_apply, add_div]
  congr 1
  have hs : 0 < Real.sqrt J := by positivity
  field_simp
  ring_nf
  simp [Real.sq_sqrt,mul_comm]

open scoped Classical in
/-- One preselected progression per slope. The index sequence is arbitrary. -/
def chosenSlopes (k : ℕ → ℕ) (J : ℕ) :=
  (Finset.Icc 4 J).filter fun j => 1 ≤ riseRadius (testValuation j (k j)) (1 / (j:ℝ))

/-- Positive upper density for a single progression per slope is equivalent to RH. -/
theorem one_progression_iff_RH (k : ℕ → ℕ) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ J : ℕ in atTop, ε ≤ ((chosenSlopes k J).card:ℝ) / J)
      ↔ RiemannHypothesis := by
  classical
  constructor
  · rintro ⟨ε,hε,hf⟩
    by_contra h
    obtain ⟨J,hJ,hlt⟩ :=
      (hf.and_eventually ((successfulSlopes_density_zero h).eventually_lt_const hε)).exists
    have hs : chosenSlopes k J ⊆ successfulSlopes J := by
      intro j hj
      obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hm,k j,hh⟩
    exact hlt.not_ge (hJ.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hs)) (Nat.cast_nonneg _)))
  · intro h
    refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 6] with J hj
    have he : chosenSlopes k J = Finset.Icc 4 J := by
      ext j
      exact Finset.mem_filter.trans ⟨And.left,fun hm =>
        ⟨hm,(all_progressions_of_RH h (Finset.mem_Icc.mp hm).1 (k j)).le⟩⟩
    rw [he,Nat.card_Icc,le_div_iff₀ (by exact_mod_cast (by omega : 0 < J) : 0 < (J:ℝ))]
    have hc : J ≤ 2*(J+1-4) := by omega
    have hc' : (J:ℝ) ≤ 2*((J+1-4:ℕ):ℝ) := by exact_mod_cast hc
    linarith only [hc']

#print axioms one_progression_iff_RH

#print axioms all_progressions_of_RH
#print axioms successfulSlopes_bound
#print axioms successfulSlopes_density_zero

end RiemannResearch.Analysis.PrimeRuns
