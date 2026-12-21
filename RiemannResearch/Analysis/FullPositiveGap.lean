import RiemannResearch.Analysis.CompanionEndpoint
import RiemannResearch.Analysis.OrdinateSlopeCorrection
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.Analysis.ActualZeroCountNormalization

/-!
# Detecting an isolated repeated zero using positive gaps

At q = T log T / (2π), every unequal pair of ordinates contributes in
one direction. The multiplicity correction of MicroscopicPositiveGapProjection
therefore counts even a repeated ordinate isolated from all small gaps.
The analysis here is for that growing width. No pair-correlation
asymptotics or independence assumptions enter.
-/

noncomputable section
open Zeta23 Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FullPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate VerticalWindows
open MicroscopicPositiveGapProjection ZeroDPPCollisionLoss MontgomeryPositiveGap
open ReciprocalLogDerivOrder OrdinateSlopeCorrection

/-- The excess at a distinct ordinate, with all complex locations included. -/
def extra (T a : ℝ) : ℝ := (actualOrdinateMultiplicity T a : ℝ) - 1

def distinct (T : ℝ) : ℝ := (actualOrdinateSupport T).card

def excess (T : ℝ) : ℝ := (Ncount 0 T : ℝ) - distinct T

def correction (T : ℝ) : ℝ :=
  positiveGapMass T (normalizer T) - distinctPositiveMass T (normalizer T)

/-- Cross products between excess copies at different ordinates. -/
def cross (T : ℝ) : ℝ :=
  ∑ a ∈ actualOrdinateSupport T, ∑ b ∈ actualOrdinateSupport T,
    extra T a * extra T b * gapIndicator T (normalizer T) a b

theorem extra_slopes (T a : ℝ) :
    extra T a = (∑ ρ ∈ (cutoff T).filter (fun ρ => ρ.im = a), slopeWeight ρ) - 1 := by
  rw [extra, ordinateMultiplicity_eq_inverseSlopeSum]

theorem correction_eq (T : ℝ) :
    correction T = multiplicityCorrection T (normalizer T) := by
  rw [correction, positiveMass_eq_distinct_add_correction, add_sub_cancel_left]

theorem extra_nonneg {T a : ℝ} (ha : a ∈ actualOrdinateSupport T) :
    0 ≤ extra T a := by
  apply sub_nonneg.mpr
  exact_mod_cast multiplicity_pos_at ha

theorem cross_nonneg (T : ℝ) : 0 ≤ cross T := by
  refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
  exact mul_nonneg (mul_nonneg (extra_nonneg ha) (extra_nonneg hb))
    (by dsimp [gapIndicator]; split_ifs <;> norm_num)

theorem sum_extra (T : ℝ) :
    ∑ a ∈ actualOrdinateSupport T, extra T a = excess T := by
  simp [extra, Finset.sum_sub_distrib, excess, distinct, actualCount_eq_sum_ordinateMultiplicity]

theorem normalizer_pos {T : ℝ} (ht : 1 < T) : 0 < normalizer T :=
  div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)

private theorem both {T a b : ℝ} (ht : 1 < T)
    (ha : a ∈ actualOrdinateSupport T) (hb : b ∈ actualOrdinateSupport T) :
    gapIndicator T (normalizer T) a b + gapIndicator T (normalizer T) b a =
      1 - (if a = b then (1 : ℝ) else 0) := by
  let L := Real.log T / (2 * Real.pi)
  have hl : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have hn : normalizer T = L * T := by unfold normalizer L; ring
  obtain ⟨ha₁,ha₂⟩ := support_bounds ha
  obtain ⟨hb₁,hb₂⟩ := support_bounds hb
  have h1 : L * (b-a) ≤ normalizer T := by
    rw [hn]
    exact mul_le_mul_of_nonneg_left (by linarith) hl.le
  have h2 : L * (a-b) ≤ normalizer T := by
    rw [hn]
    exact mul_le_mul_of_nonneg_left (by linarith) hl.le
  change (if 0 < L * (b-a) ∧ L * (b-a) ≤ normalizer T then (1:ℝ) else 0) +
    (if 0 < L * (a-b) ∧ L * (a-b) ≤ normalizer T then (1:ℝ) else 0) = _
  rcases lt_trichotomy a b with h|h|h
  · rw [if_pos ⟨mul_pos hl (sub_pos.mpr h),h1⟩,
      if_neg (fun k => (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr h.le)).not_gt k.1),
      if_neg h.ne]
    ring
  · subst b
    simp
  · rw [if_neg (fun k => (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr h.le)).not_gt k.1),
      if_pos ⟨mul_pos hl (sub_pos.mpr h),h2⟩,if_neg h.ne']
    ring

private theorem row {T a : ℝ} (ht : 1 < T)
    (ha : a ∈ actualOrdinateSupport T) :
    ∑ b ∈ actualOrdinateSupport T,
      (gapIndicator T (normalizer T) a b + gapIndicator T (normalizer T) b a) =
        distinct T - 1 := by
  classical
  refine (Finset.sum_congr rfl fun b hb => both ht ha hb).trans ?_
  simp [Finset.sum_sub_distrib, ha, distinct]

/-- The signed difference retains the entire cross term. -/
theorem correction_exact {T : ℝ} (ht : 1 < T) :
    normalizer T * correction T = (distinct T - 1) * excess T + cross T := by
  classical
  let S := actualOrdinateSupport T
  let g := gapIndicator T (normalizer T)
  have hr : (∑ a ∈ S, ∑ b ∈ S, extra T a * g a b) +
      (∑ a ∈ S, ∑ b ∈ S, extra T b * g a b) = (distinct T - 1) * excess T := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← sum_extra, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib, mul_comm (distinct T - 1), ← row ht ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (mul_add _ _ _).symm
  rw [correction_eq, multiplicityCorrection,
    mul_div_cancel₀ _ (normalizer_pos ht).ne', ← hr, cross,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [extra, g]
  ring

theorem one_le_excess {T : ℝ} (hb : bad T ≠ 0) : 1 ≤ excess T := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨hs,hm⟩ := mem_sites.mp ha
  have hh : (2 : ℝ) ≤ actualOrdinateMultiplicity T a := by exact_mod_cast hm
  rw [← sum_extra]
  refine le_trans ?_ (Finset.single_le_sum (f := extra T) (fun _ h => extra_nonneg h) hs)
  unfold extra
  linarith

theorem correction_zero {T : ℝ} (ht : 1 < T) (hb : bad T = 0) :
    correction T = 0 := by
  have hm {a : ℝ} (ha : a ∈ actualOrdinateSupport T) :
      actualOrdinateMultiplicity T a = 1 := by
    have hp := multiplicity_pos_at ha
    by_contra h
    have hs : a ∈ sites T (2 ≤ ·) := mem_sites.mpr ⟨ha, by omega⟩
    have hpos : 0 < bad T := Finset.card_pos.mpr ⟨a,hs⟩
    omega
  rw [correction_eq, correction_eq_zero_iff_singleton_endpoints ht]
  exact fun _ ha _ hb _ => ⟨hm ha,hm hb⟩

theorem lower_of_bad {T : ℝ} (ht : 1 < T) (hd : 2 ≤ distinct T) (hb : bad T ≠ 0) :
    (Ncount 0 T : ℝ) - 2 ≤ normalizer T * correction T := by
  rw [correction_exact ht]
  have hh := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (one_le_excess hb))
  have h : (Ncount 0 T : ℝ) = distinct T + excess T := by unfold excess; ring
  linarith only [hh,h,cross_nonneg T]

/-- A support point beyond any prescribed real height. -/
private theorem next_site (A : ℝ) :
    ∃ y > A, ∀ T ≥ y, y ∈ actualOrdinateSupport T := by
  classical
  obtain ⟨t,ht,hc⟩ := cluster (by norm_num : (0:ℝ) < 1) A
  have he : ¬ cutoff (t+1) ⊆ cutoff t := by
    intro hf
    have hh : Ncount 0 (t+1) ≤ Ncount 0 t := by
      rw [count_eq_sum,count_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => Nat.zero_le _)
    unfold delta at hc
    omega
  obtain ⟨z,hz,hne⟩ := Finset.not_subset.mp he
  obtain ⟨hp,h0,_⟩ := mem_cutoff.mp hz
  have hlt : t < z.im := lt_of_not_ge fun h => hne (mem_cutoff.mpr ⟨hp,h0,h⟩)
  exact ⟨z.im,ht.trans_lt hlt, fun T hT =>
    support_iff.mpr ⟨z,mem_cutoff.mpr ⟨hp,h0,hT⟩,rfl⟩⟩

private theorem support_mono {A T : ℝ} (h : A ≤ T) :
    actualOrdinateSupport A ⊆ actualOrdinateSupport T := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := support_iff.mp ha
  exact support_iff.mpr ⟨z,cutoff_mono h hz,rfl⟩

theorem excess_mono : Monotone excess := by
  classical
  intro A T h
  rw [← sum_extra, ← sum_extra]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := extra T) (support_mono h)
    (fun _ hy _ => extra_nonneg hy))
  apply Finset.sum_le_sum
  intro a ha
  have he : (cutoff A).filter (fun ρ => ρ.im = a) =
      (cutoff T).filter (fun ρ => ρ.im = a) := by
    ext z
    simp only [Finset.mem_filter,mem_cutoff]
    constructor
    · exact fun hz => ⟨⟨hz.1.1,hz.1.2.1,hz.1.2.2.trans h⟩,hz.2⟩
    · exact fun hz => ⟨⟨hz.1.1,hz.1.2.1,hz.2.le.trans (support_bounds ha).2⟩,hz.2⟩
  rw [extra_slopes, extra_slopes, he]

theorem eventually_distinct (k : ℕ) : ∀ᶠ T : ℝ in atTop, (k:ℝ) ≤ distinct T := by
  classical
  induction k with
  | zero => exact Eventually.of_forall fun T => by unfold distinct; simp
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih.exists
    obtain ⟨y,hy,hs⟩ := next_site A
    filter_upwards [eventually_ge_atTop y] with T ht
    have hh : actualOrdinateSupport A ⊂ actualOrdinateSupport T :=
      ⟨support_mono (hy.le.trans ht), fun h => hy.not_ge (support_bounds (h (hs T ht))).2⟩
    unfold distinct at hA ⊢
    have hk : k ≤ (actualOrdinateSupport A).card := by exact_mod_cast hA
    exact_mod_cast (show k + 1 ≤ (actualOrdinateSupport T).card from
      Nat.lt_of_le_of_lt hk (Finset.card_lt_card hh))

theorem cross_upper (T : ℝ) : cross T ≤ excess T ^ 2 := by
  rw [sq, ← sum_extra, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb =>
    mul_le_of_le_one_right (mul_nonneg (extra_nonneg ha) (extra_nonneg hb))
      (by dsimp [gapIndicator]; split_ifs <;> norm_num)

theorem upper {T : ℝ} (ht : 1 < T) :
    normalizer T * correction T ≤ excess T * (Ncount 0 T : ℝ) := by
  rw [correction_exact ht]
  have h := cross_upper T
  have he : 0 ≤ excess T := by rw [← sum_extra]; exact Finset.sum_nonneg fun i hi => extra_nonneg hi
  unfold excess at *
  nlinarith only [h,he]

theorem lower {T k : ℝ} (ht : 1 < T) (hd : k + 1 ≤ distinct T) (he : k ≤ excess T) :
    k * ((Ncount 0 T : ℝ) - (k + 1)) ≤ normalizer T * correction T := by
  rw [correction_exact ht]
  have h := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
  unfold excess at *
  linarith only [h,cross_nonneg T]

private theorem main_offset (c : ℝ) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℝ)-c) / normalizer T) atTop (𝓝 1) := by
  have hn : Tendsto normalizer atTop atTop := by
    exact (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const
      (by positivity : 0 < 2 * Real.pi)
  have hr : Tendsto (fun T => c / normalizer T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  simpa only [normalizer, sub_div, sub_zero] using tendsto_count_div_mainTerm.sub hr

theorem persistent {k : ℕ} {A : ℝ} (he : (k : ℝ) ≤ excess A)
    {c : ℝ} (hc : c < k) : ∀ᶠ T : ℝ in atTop, c < correction T := by
  have hlim : Tendsto (fun T : ℝ =>
      (k : ℝ) * (((Ncount 0 T : ℝ) - (k + 1)) / normalizer T)) atTop (𝓝 (k : ℝ)) := by
    simpa only [mul_one] using (main_offset ((k : ℝ) + 1)).const_mul (k : ℝ)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (1:ℝ),
    eventually_distinct (k+1),hlim.eventually (lt_mem_nhds hc)] with T ht ht' hd hl
  apply lt_of_lt_of_le hl
  change (k : ℝ) * (((Ncount 0 T : ℝ)-(k+1)) / normalizer T) ≤ correction T
  rw [← mul_div_assoc,div_le_iff₀ (normalizer_pos ht'),mul_comm (correction T)]
  push_cast at hd
  exact lower ht' hd (he.trans (excess_mono ht))

/-- If the total excess stabilizes at k, the normalized positive-gap
difference tends to k. Even one persistent excess copy is visible. -/
theorem finite_limit (k : ℕ) (he : ∀ᶠ T : ℝ in atTop, excess T = k) :
    Tendsto correction atTop (𝓝 (k : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨A,hA⟩ := he.exists
    exact persistent hA.ge hc
  · intro c hc
    have hlim : Tendsto (fun T : ℝ =>
        (k : ℝ) * ((Ncount 0 T : ℝ) / normalizer T)) atTop (𝓝 (k : ℝ)) := by
      simpa only [normalizer, mul_one] using tendsto_count_div_mainTerm.const_mul (k : ℝ)
    filter_upwards [eventually_gt_atTop (1:ℝ),he,hlim.eventually (gt_mem_nhds hc)]
      with T ht hh hl
    apply lt_of_le_of_lt _ hl
    change correction T ≤ (k : ℝ) * ((Ncount 0 T : ℝ) / normalizer T)
    rw [← mul_div_assoc,le_div_iff₀ (normalizer_pos ht),mul_comm (correction T),← hh]
    exact upper ht

theorem infinite_limit (he : ∀ k : ℕ, ∃ T : ℝ, (k : ℝ) ≤ excess T) :
    Tendsto correction atTop atTop := by
  apply tendsto_atTop.2
  intro c
  obtain ⟨k,hk⟩ := exists_nat_gt c
  obtain ⟨A,hA⟩ := he k
  exact (persistent hA hk).mono fun _ ht => ht.le

/-- A persistent failure is visible against every fixed threshold below one. -/
theorem eventual_lower
    (hf : ¬ (RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1))
    {c : ℝ} (hc : c < 1) : ∀ᶠ T : ℝ in atTop, c < correction T := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global] at hf
  push Not at hf
  obtain ⟨A,z,hz,hfail⟩ := hf
  have hb : bad A ≠ 0 := by
    intro he
    have h := (bad_eq_zero_iff A).mp he z hz
    exact hfail h.1 h.2
  exact persistent (k := 1) (by simpa using one_le_excess hb) (by simpa using hc)

theorem frequently_below_one :
    (∃ c : ℝ, c < 1 ∧ ∃ᶠ T : ℝ in atTop, correction T < c) ↔
      RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · rintro ⟨c,hc,h⟩
    by_contra hf
    obtain ⟨T,h₁,h₂⟩ := (h.and_eventually (eventual_lower hf hc)).exists
    exact h₁.not_ge h₂.le
  · rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
    intro hall
    refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    rw [correction_zero ht ((bad_eq_zero_iff T).mpr (hall T))]
    norm_num

theorem one_width_iff :
    (∀ A : ℝ, ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h ≤ T ∧
      MeasureTheory.volume.real (V T h) < h) ↔
    (∃ c : ℝ, c < 1 ∧ ∃ᶠ T : ℝ in atTop, correction T < c) :=
  VerticalWindows.one_width_iff.trans frequently_below_one.symm

/-- The two tests agree under RH. The endpoint has no height parameter. -/
theorem norm_iff_gaps (rh : RiemannHypothesis) :
    ‖SquarefreeXiCompanion.companion 1‖ =
      Real.exp (ActualZeroReciprocalConstant.reciprocalConstant / 2) ↔
    (∃ c : ℝ, c < 1 ∧ ∃ᶠ T : ℝ in atTop, correction T < c) :=
  (CompanionEndpoint.one_width_iff_norm rh).symm.trans one_width_iff

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.correction_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_exact

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.lower_of_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_of_bad

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.finite_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_limit

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.infinite_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms infinite_limit

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.frequently_below_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequently_below_one

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.one_width_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_width_iff

/-- info: 'RiemannResearch.Analysis.FullPositiveGap.norm_iff_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_iff_gaps

end RiemannResearch.Analysis.FullPositiveGap
