import RiemannResearch.Analysis.HardyZFrequencyBins
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult
import RiemannResearch.RH.WeilExplicitFormula.Assembly.SeamMult

/-!
# Arithmetic lower bound for the packed trace

Source for the window and the analytic input is the vendored Zeta23
Theorem D implementation at anthropics/formal-math, commit
fbdc36bbf17d20af3fd0447c6d1a8a02773c9844. For context on the
multiplicity argument see Alpöge and Furman, arXiv:2608.13637.

Apply the trace asymptotics to the zero matrix itself. The rotations
then give a strictly stronger simple critical root bound.
-/
noncomputable section
open MeasureTheory Filter Zeta23 Zeta23.ThmD Real
open scoped Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

open Zeta23.Assembly

theorem arithmetic_score (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (HD P.lam - ε) * (Z.N T (2 * T) : ℝ) ≤ zeroScore Z (P.atD T) T := by
  have hLoc : LocalHypsCoreDEventually P := localHypsCoreD_eventually hP
  have hTr := tracesBoundsD_concrete (Z := Z) hP H hLoc
  have hc := tendsto_cRatio_concrete hP Z
  have hc0 := cStar_pos hP.lam_pos hP.lam_le_one
  have ha : ∀ᶠ T in atTop, 1 / 2 ≤ (concreteDataD P Z).aT T ∧ (concreteDataD P Z).aT T ≤ 1 :=
    (concreteFactsD hP H hLoc).ab_range.mono fun T h => ⟨h.1.trans h.2.1, h.2.2.1⟩
  obtain ⟨θ₀, hTail, hθ₀⟩ := eventually_tailPackageD Z H hP
  obtain ⟨A₀, hA₀, hloc⟩ := H.RvM.local_count
  have hNII := Tail.eventually_NII_le Z hA₀ hloc
  have hGzGp := eventually_GzGpD Z H hP
  have hId : ∀ᶠ T in atTop,
      (P.atD T).trGtilde T = (concreteDataD P Z).trG T ∧
      (P.atD T).trGtildeSq T = (concreteDataD P Z).trG2 T ∧
      (P.atD T).a T = (concreteDataD P Z).aT T :=
    Eventually.of_forall fun T =>
      ⟨Params.atD_trGtilde T hP, Params.atD_trGtildeSq T hP, Params.atD_a T hP⟩
  have hcalE := calE_tendsto_zero P hP.lam_pos hP.lam_le_one (zero_le_one.trans hP.one_le_w)
  have h := thmD_score_abstract Z H P hP hlam _ _ _ _ _ hTr hc0 hc ha θ₀ hTail hθ₀ hNII
    hGzGp hId hcalE
  simpa only [HD,one_div] using h

/-- There are eventually at most 21/40 as many unpaired rows as zeros.
The constants allow room both for the two end strips and for rounding. -/
theorem unmatched_le (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid) :
    ∀ᶠ T in atTop, (unmatchedCap P T : ℝ) ≤ (21 / 40) * (Z.N T (2*T) : ℝ) := by
  have hq : (159 : ℝ) / 1000 < 1/(2*π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d4]
  filter_upwards [eventually_N_ge_log_of_lt Z H.RvM hq, eventually_ge_atTop (4000000:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, (ThmD.tendsto_L hP).eventually_ge_atTop 0]
    with T hN ht hg hL
  have ht' : 0 < T := by linarith
  have hl : P.L T ≤ Real.log T := by
    rw [Params.L]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by positivity : 0 < T / (2*π))
      (div_le_self ht'.le (by linarith [Real.pi_gt_three]))) hP.lam_pos.le).trans ?_
    exact mul_le_of_le_one_left (by linarith) hP.lam_le_one
  have hs : D0 T ≤ T/2000 := by
    unfold D0
    have h := Real.sq_sqrt ht'.le
    nlinarith [Real.sqrt_nonneg T, mul_le_mul_of_nonneg_right ht ht'.le]
  have hp : 0 ≤ T + 2*D0 T := by unfold D0; positivity
  have hb : P.L T * (T + 2*D0 T) ≤ Real.log T * (T + 2*(T/2000)) :=
    mul_le_mul hl (by linarith) hp (by linarith)
  have hf := Nat.floor_le (show 0 ≤ P.L T * (T + 2*D0 T) / 24 by positivity)
  unfold unmatchedCap
  push_cast
  linarith only [hf,hb,hN,ht,mul_le_mul_of_nonneg_left hg ht'.le]

/-- The unmatched rows pay the full cost. All excess simple rows pay less. -/
theorem score_upper (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hl : 99 / 100 ≤ P.lam) :
    ∀ᶠ T in atTop, zeroScore Z (P.atD T) T ≤
      (1 - overlapRate^2) * (Z.N0s T (2*T) : ℝ) +
        overlapRate^2 * (21 / 40) * (Z.N T (2*T) : ℝ) ∧
      zeroScore Z (P.atD T) T ≤ 0.999995725 * (Z.N T (2*T) : ℝ) := by
  filter_upwards [unmatched_le Z H P hP, eventually_ge_atTop (0:ℝ),
    eventually_w8 hP, eventually_w4pi hP, (ThmD.tendsto_L hP).eventually_ge_atTop (86400 * P.w)]
    with T hm ht h8 h4 hL
  obtain ⟨ha,ha'⟩ := aD_range_of hP h8 h4
  have h := packed_zero_score Z hP hl hL (by linarith) ha'
  have hs : (Z.s1 T : ℝ) ≤ (Z.N0s T (2*T) : ℝ) + (NII Z T : ℝ) := by
    exact_mod_cast s1_le Z ht
  have hn : 0 ≤ (NII Z T : ℝ) := Nat.cast_nonneg _
  have hw := ZeroSide.s1_add_two_s2_add_two_p_le_NIprime Z T
  have hs' : (Z.s1 T : ℝ) ≤ (Z.N T (2*T) : ℝ) + (NII Z T : ℝ) := by
    rw [NIprime_eq Z ht] at hw
    have he : Z.s1 T ≤ Z.N T (2*T) + NII Z T := by omega
    exact_mod_cast he
  unfold zeroScore
  dsimp only at h
  unfold overlapRate at h ⊢
  constructor
  · linarith only [h,hs,hn,hm]
  · linarith only [h,hs',hn,hm]

/-- The uncharged part of the upper bound. Its sign comes from the
rotations and the unmatched-row estimate. -/
def packingRemainder (Z : ZeroConfig) (P : Params) (T : ℝ) : ℝ :=
  (1 - overlapRate^2) * (Z.N0s T (2*T) : ℝ) +
    overlapRate^2 * (21 / 40) * (Z.N T (2*T) : ℝ) - zeroScore Z (P.atD T) T

theorem packing_identity (Z : ZeroConfig) (P : Params) (T : ℝ) :
    (1 - overlapRate^2) * ((Z.N T (2*T) : ℝ) - Z.N0s T (2*T)) =
      0.999995725 * (Z.N T (2*T) : ℝ) -
        zeroScore Z (P.atD T) T - packingRemainder Z P T := by
  unfold packingRemainder overlapRate
  ring

/-- Even if every zero is simple and on the line, the scalar trace
alone cannot attain the full count at these bandwidths. -/
theorem zeta_score_gap (P : Params) (hP : P.Valid) (hl : 99 / 100 ≤ P.lam) :
    ∀ᶠ T in atTop, 0 ≤ packingRemainder zetaZeroConfig P T ∧
      zeroScore zetaZeroConfig (P.atD T) T ≤ 0.999995725 * (Ncount T (2*T) : ℝ) := by
  filter_upwards [score_upper zetaZeroConfig paperInputs_zeta P hP hl] with T ht
  exact ⟨sub_nonneg.mpr ht.1,ht.2⟩

def packedFraction := (HD 1 - overlapRate^2 * (21 / 40)) / (1 - overlapRate^2)

private theorem approach_HD {ε : ℝ} (he : 0 < ε) :
    ∃ l : ℝ, 99 / 100 ≤ l ∧ l < 1 ∧ HD 1 - ε ≤ HD l := by
  have hg : ContinuousWithinAt HD (Set.Icc 0 1) 1 := by
    have hc := cStar_continuousOn 1 (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    have h1 : cStar 1 ≠ 0 := (cStar_pos one_pos le_rfl).ne'
    exact continuousWithinAt_const.sub (continuousWithinAt_const.div hc h1)
  obtain ⟨η,hη,hclose⟩ := (Metric.continuousWithinAt_iff.mp hg) ε he
  let a := max (99 / 100:ℝ) (1 - η/2)
  have ha : 99 / 100 ≤ a := le_max_left _ _
  have ha' : a < 1 := max_lt (by norm_num) (by linarith)
  have ha'' : 1 - η/2 ≤ a := le_max_right _ _
  refine ⟨a,ha,ha',?_⟩
  have hd : dist a 1 < η := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hh := hclose (show a ∈ Set.Icc 0 1 from ⟨by linarith,ha'.le⟩) hd
  rw [Real.dist_eq] at hh
  linarith [neg_abs_le (HD a - HD 1)]

/-- Unconditional dyadic gain for the actual zeta zeros, with all copies
in the denominator. The bandwidth is fixed before the height tends to infinity. -/
theorem packed_dyadic :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (packedFraction - ε) * (Ncount T (2*T) : ℝ) ≤ N0simple T (2*T) := by
  intro ε he
  have hp : 0 < 1 - overlapRate^2 := by unfold overlapRate; norm_num
  let η := ε * (1 - overlapRate^2) / 2
  have hη : 0 < η := div_pos (mul_pos he hp) (by norm_num)
  obtain ⟨a,ha,ha',ha₁⟩ := approach_HD hη
  let P := paramsOf stdProfile a
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile (by linarith : 0 < a) ha'.le
  obtain ⟨U,hU⟩ := arithmetic_score zetaZeroConfig paperInputs_zeta P hP ha' η hη
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop U,score_upper zetaZeroConfig paperInputs_zeta P hP ha]
    with T ht hs
  have H : (HD a - η) * (Ncount T (2*T) : ℝ) ≤
      (1 - overlapRate^2) * (N0simple T (2*T) : ℝ) +
        overlapRate^2 * (21 / 40) * (Ncount T (2*T) : ℝ) := (hU T ht).trans hs.1
  have hG := mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg (α := ℝ) (Ncount T (2*T)))
  have heq : (1 - overlapRate^2) * packedFraction =
      HD 1 - overlapRate^2 * (21 / 40) := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_sub, heq]
  dsimp only [η] at H hG
  linarith only [H,hG]

theorem packed_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (packedFraction - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => N0simple_add' zetaSeam)
    packed_dyadic

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.arithmetic_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arithmetic_score

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.score_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_upper

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packing_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packing_identity

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.zeta_score_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeta_score_gap

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_dyadic

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_cumulative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_cumulative

end RiemannResearch.Analysis.CriticalSignDetector
