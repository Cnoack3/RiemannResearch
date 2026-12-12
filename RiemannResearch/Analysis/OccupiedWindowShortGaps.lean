import RiemannResearch.Analysis.SineParityLimit
import RiemannResearch.Analysis.OccupiedWindowSignComparison

/-!
# SignUpper and the proportion of short adjacent gaps

Use the analytic parity-grid limit to remove the process assumption.
At small widths even sublinear error at one arbitrary depth per tolerance
is equivalent to vanishing mass in short adjacent gaps, including ties.
All height limits are taken after the fixed parameters have been chosen.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour
open SineParity SinePalmGapBlockSieve ActualZeroCollisionCertificate
open SignedOccurrenceSlidingDetector MontgomeryPositiveGap

theorem occupiedLower_of_signUpper_direct {q : ℝ} (hq : 0 < q)
    (h : SignUpper q) : OccupiedLower q := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((gridMass_tendsto hq).eventually_const_lt
    (show q - model 0 q - ε/2 < q - model 0 q by linarith))
  obtain ⟨n,hn,he⟩ := h (ε/2) (half_pos hε) N
  filter_upwards [eventually_gt_atTop (1:ℝ), he] with T ht hT
  rw [signError_eq ht hq.le] at hT
  linarith only [hT,hN n hn,(parity_sandwich ht hq.le n).1]

/-- The rational family of occupied lower bounds is exactly the sign
comparison, even with every sufficiently large fixed depth in the converse. -/
theorem eventual_sign_of_occupied
    (hf : ∀ r : ℚ, 0 < r → OccupiedLower r) (r : ℚ) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, signError T r n ≤ ε := by
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : Tendsto (fun n : ℕ => (r : ℝ) / 2^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    · exact Eventually.of_forall fun n => show 0 < (r : ℝ) / 2^n by positivity
  have hm := (palmCoverageLoss_tendsto_zero.comp ht).const_mul (r : ℝ)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually_lt_const (show 0 < ε/4 by linarith),
    (gridMass_tendsto hq).eventually_lt_const
      (show (r:ℝ) - model 0 r < (r:ℝ) - model 0 r + ε/4 by linarith)] with n hn hg
  have hl : OccupiedLower ((r : ℝ) / 2^n) := by simpa using hf (r / 2^n) (by positivity)
  filter_upwards [hf r hr (ε/4) (by linarith),
    miss_of_lower hq n hl (ε := ε/4) (by linarith), eventually_gt_atTop (1:ℝ)] with T ha hb ht
  change (r : ℝ) * palmCoverageLoss ((r : ℝ) / 2^n) < ε/4 at hn
  rw [signError_eq ht hq.le]
  linarith only [ha,hb,hn,hg]

theorem occupied_iff_signUpper_direct :
    (∀ r : ℚ, 0 < r → OccupiedLower r) ↔ (∀ r : ℚ, 0 < r → SignUpper r) := by
  constructor
  · intro hf r hr ε hε N
    exact ((eventually_ge_atTop N).and (eventual_sign_of_occupied hf r hr hε)).exists
  · intro hf r hr
    exact occupiedLower_of_signUpper_direct (by exact_mod_cast hr) (hf r hr)

/-- A lower bound provided by every tie and every neighboring gap of
unfolded length at most r. The count includes multiplicity. -/
theorem short_gap_charge {T r q : ℝ} (ht : 1 < T) (hr : r < q) :
    inclusive T 1 r * (q-r) ≤ potential 1 T 1 q := by
  have h := (contour_secant zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
    ht 1 hr).1
  exact ((le_div_iff₀ (sub_pos.mpr hr)).mp h).trans
    (sub_le_self _ (potential_nonneg _ _ _ _ ht))

/-- The optimal dilation of the quartic main term is 4/3. -/
theorem signUpper_cubic {r : ℝ} (hr : 0 < r) (h₁ : 4*r/3 ≤ 1)
    (hπ : Real.pi * (4*r/3) ≤ 1) (hs : SignUpper (4*r/3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, inclusive T 1 r ≤
      64 * Real.pi^2 / 243 * r^3 + (4/3:ℝ)^6 * palmCoverageErrorConst / 2 * r^5 + ε := by
  have hq : 0 < 4*r/3 := by positivity
  have hu := (occupiedLower_iff hq.le).mp (occupiedLower_of_signUpper_direct hq hs)
    (ε*r/3) (by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (abs_le.mp (palmCoverageLoss_cubic_error hq h₁ hπ)).2 hq.le
  filter_upwards [hu, eventually_gt_atTop (1:ℝ)] with T hb ht
  rw [model_eq_coverage hq] at hb
  apply le_of_mul_le_mul_right _ hr
  linarith only [hv,hb,short_gap_charge ht (show r < 4*r/3 by linarith)]

private theorem fine_stop_loss {T q : ℝ} (ht : 1 < T) (hq : 0 < q) (n : ℕ) :
    (2:ℝ)^n * potential 1 T 1 (q/2^n) ≤ inclusive T 1 q * q := by
  rw [potential_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht, inclusive,
    ← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  have hd : 0 ≤ distance T 1 j :=
    mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
      (sub_nonneg.mpr (ord_mono (Nat.le_add_right j 1)))
  have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hm := le_mul_of_one_le_left hd hpow
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub,
    mul_div_cancel₀ _ (by positivity)]
  split <;> exact max_le (by linarith) (by linarith)

/-- The exact signed decomposition, including the reference term and
the parity miss. This form only uses the actual first moment. -/
theorem signError_loss_identity {T q : ℝ} (ht : 1 < T)
    (hm : 0 < (Ncount T (2*T) : ℝ)) (hq : 0 < q) (n : ℕ) :
    signError T q n = gridMass (2^n) (q/2^n) - q +
      potential 1 T 1 q + (occupiedMass T q - parityMass T q n) := by
  rw [signError_eq ht hq.le, occupiedMass,
    potential_zeroStrike zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht hm hq.le]
  ring

/-- Uniform in the depth and height. No arithmetic or process hypothesis.
The two errors at right are the whole-window and subcell losses. -/
theorem signError_gap_bounds {T q : ℝ} (ht : 1 < T)
    (hm : 0 < (Ncount T (2*T) : ℝ)) (hq : 0 < q) (hu : q ≤ 1) (n : ℕ) :
    potential 1 T 1 q - 4 * Real.exp 2 * q^2 ≤ signError T q n ∧
      signError T q n ≤ 2 * inclusive T 1 q * q + 4 * Real.exp 2 * q^2 := by
  rw [signError_loss_identity ht hm hq n]
  obtain ⟨ha,hb⟩ := abs_le.mp (gridMass_linear hq hu n)
  obtain ⟨hc,hd⟩ := parity_sandwich ht hq.le n
  have hf := fine_stop_loss ht hq 0
  rw [pow_zero, div_one, one_mul] at hf
  constructor
  · linarith only [ha,hc]
  · linarith only [hb,hd,hf,fine_stop_loss ht hq n]

/-- Only one arbitrarily chosen fixed depth per tolerance. Here the upper
error is measured relative to the width. -/
def SparseSignUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧ q < ε ∧
    ∃ n : ℕ, ∀ᶠ T : ℝ in atTop, signError T q n ≤ ε*q

/-- The inner height limit includes equal-ordinate pairs. -/
def ShortGapSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ᶠ T : ℝ in atTop, inclusive T 1 r ≤ ε

private theorem choose_width {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4 * Real.exp 2 * δ ≤ ε := by
  let C := 4 * Real.exp 2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min 1 (ε / C), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (min_le_right _ _)

/-- Thus the weak, small-width sign problem is already a microscopic
spacing problem. The converse can use every depth simultaneously. -/
theorem sparseSignUpper_iff : SparseSignUpper ↔ ShortGapSmall := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := choose_width (show 0 < ε/4 by linarith)
    obtain ⟨q,hq,hsmall,n,he⟩ := h (min δ (ε/4)) (by positivity)
    have h₁ := (lt_min_iff.mp hsmall).1.le
    have h₂ := (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 4 * Real.exp 2 by positivity)).trans hδ₂
    refine ⟨q/2,half_pos hq,?_⟩
    filter_upwards [he, eventually_gt_atTop (1:ℝ), DyadicAnchoredSinePairs.block_mass_pos]
      with T hT ht hm
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
    have hf := hT.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
    apply le_of_mul_le_mul_right _ hq
    linarith only [short_gap_charge ht (show q/2 < q by linarith),
      (signError_gap_bounds ht hm hq (h₁.trans hδ₁) n).1, hf, mul_le_mul_of_nonneg_right h₂ hq.le]
  · intro h ε hε
    obtain ⟨r,hr,he⟩ := h (ε/4) (by positivity)
    obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := choose_width (half_pos hε)
    let q := min r (min δ (ε/2))
    have hq : 0 < q := by unfold q; positivity
    have hr' : q ≤ r := min_le_left _ _
    have h₁ : q ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ := (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 4 * Real.exp 2 by positivity)).trans hδ₂
    refine ⟨q,hq,lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (half_lt_self hε),0,?_⟩
    filter_upwards [he, eventually_gt_atTop (1:ℝ), DyadicAnchoredSinePairs.block_mass_pos]
      with T hT ht hm
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
    have hi : inclusive T 1 q ≤ inclusive T 1 r := by
      unfold inclusive
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      split_ifs <;> linarith
    linarith only [(signError_gap_bounds ht hm hq (h₁.trans hδ₁) 0).2,
      mul_le_mul_of_nonneg_right (hi.trans hT) hq.le, mul_le_mul_of_nonneg_right h₂ hq.le]

theorem simpleCritical_of_sparseSignUpper (h : SparseSignUpper) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply SignedCoverageRanks.simpleCriticalDensity_of_coverage_budget
    zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
  intro ε hε
  obtain ⟨r,hr,he⟩ := sparseSignUpper_iff.mp h ε hε
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with T hT ht
  refine ⟨r / unfoldingScale T, div_pos hr (DyadicAnchoredSinePairs.scale_pos ht), ?_⟩
  have e : coverageLoss 1 T (2*T) (r / unfoldingScale T) / (Ncount T (2*T) : ℝ) =
      potential 1 T 1 r / r := by
    rw [coverageLoss, potential, Nat.cast_one, div_div_eq_mul_div]
    ring
  have hb := fine_stop_loss ht hr 0
  rw [pow_zero, div_one, one_mul] at hb
  rw [e, div_le_iff₀ hr]
  exact hb.trans (mul_le_mul_of_nonneg_right hT hr.le)

/-- Even restricting the original hypothesis to a set of widths
accumulating at zero suffices. -/
theorem sparse_of_signUpper
    (h : ∀ δ : ℝ, 0 < δ → ∃ q : ℝ, 0 < q ∧ q < δ ∧ SignUpper q) :
    SparseSignUpper := by
  intro ε hε
  obtain ⟨q,hq,hδ,he⟩ := h ε hε
  obtain ⟨n,_,hn⟩ := he (ε*q) (by positivity) 0
  exact ⟨q,hq,hδ,n,hn⟩

theorem simpleCritical_of_signUpper_direct (h : ∀ r : ℚ, 0 < r → SignUpper r) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  simpleCritical_of_occupied (occupied_iff_signUpper_direct.mpr h)

/-- info: 'RiemannResearch.Analysis.FixedRankContour.occupied_iff_signUpper_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupied_iff_signUpper_direct

/-- info: 'RiemannResearch.Analysis.FixedRankContour.signUpper_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signUpper_cubic

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_iff

/-- info: 'RiemannResearch.Analysis.FixedRankContour.simpleCritical_of_sparseSignUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_of_sparseSignUpper

end RiemannResearch.Analysis.FixedRankContour
