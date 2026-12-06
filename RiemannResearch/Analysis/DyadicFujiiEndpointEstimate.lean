import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Endpoint estimates in Fujii's dyadic number variance

A unit-interval zero count bounds the two signed boundary strips. At all physical
widths in [0,1] this error tends to zero uniformly as the lower height grows. The
unfolding may be any positive common factor. The final transfer uses Fujii's
unconditional variance asymptotic as an explicit hypothesis on the actual counts.
For its analytic proof see Fujii, Trans. Amer. Math. Soc. 196 (1974), 225–235,
and the formulation in Rodgers, arXiv:1205.0303, Theorem 1.1. -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate OrdinateWindowVariance DyadicPrimeGapZeroMode

private theorem block_le_forward {T h v : ℝ} (hh : 0 ≤ h)
    (hv : v ∈ Ioc 0 (T + h)) (ha : 0 ≤ 2 * T - v) :
    0 ≤ blockCount T h v ∧ blockCount T h v ≤ (Ncount (2 * T - v) (2 * T - v + h) : ℝ) := by
  classical
  let U := 2 * T
  let a := U - v
  let b := U - v + h
  let F := fun i => windowPulse (T + h) h (U + h - cutoffOrdinate U i) v
  have hp (i : ℕ) : 0 ≤ F i := by
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have haU : a ≤ U := by dsimp [a]; linarith [hv.1]
  have hle : a ≤ b := by dsimp [a,b]; linarith
  have hbU (i : ℕ) : cutoffOrdinate U i ≤ b ↔ cutoffOrdinate U i ≤ min U b := by
    exact ⟨fun hi => le_min (cutoffOrdinate_le U i) hi, fun hi => hi.trans (min_le_right _ _)⟩
  have hf (i : ℕ) : F i = (if cutoffOrdinate U i ≤ min U b then (1 : ℝ) else 0) -
      (if cutoffOrdinate U i ≤ a then (1 : ℝ) else 0) := by
    have he := reflected_pulse (A := U) (y := cutoffOrdinate U i) hv hh
    change F i = (if cutoffOrdinate U i ≤ b then (1 : ℝ) else 0) -
      (if cutoffOrdinate U i ≤ a then (1 : ℝ) else 0) at he
    simpa only [← hbU] using he
  change 0 ≤ ∑ i ∈ ranks T, F i ∧ (∑ i ∈ ranks T, F i) ≤ _
  refine ⟨Finset.sum_nonneg (fun i _ => hp i), ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (Ncount 0 U), F i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => hp i)
    _ = (Ncount 0 (min U b) : ℝ) - (Ncount 0 a : ℝ) := by
      simp_rw [hf]
      rw [Finset.sum_sub_distrib, prefix_sum (min_le_left U b), prefix_sum haU]
    _ ≤ (Ncount 0 b : ℝ) - (Ncount 0 a : ℝ) := by
      have H := Ncount_mono (a := 0) (c := 0) le_rfl (min_le_right U b)
      exact sub_le_sub_right (by exact_mod_cast H) _
    _ = _ := by
      have H := congrArg ((↑) : ℕ → ℝ) (Ncount_add (a := 0) (b := a) (c := b) ha hle)
      push_cast at H
      change _ = (Ncount a b : ℝ)
      linarith

/-- The two strips have total length at most twice the physical width. A local
zero count on a unit interval bounds both factorial counts, uniformly in the width. -/
theorem endpointTerm_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ T h : ℝ, 2 ≤ T → 0 ≤ h → h ≤ 1 →
      |endpointTerm T h| ≤
        2 * h * ((2 * A * Real.log (2 * T + 4)) ^ 2 + 2 * A * Real.log (2 * T + 4)) / T := by
  obtain ⟨A, hA, hloc⟩ := exists_shortWindow_count_bound
  refine ⟨A, hA, ?_⟩
  intro T h ht hh hh'
  let M := 2 * A * Real.log (2 * T + 4)
  let K := M ^ 2 + M
  let E := Ioc 0 h ∪ Ioc T (T + h)
  let f := fun v => (count T h v ^ 2 - count T h v) - (blockCount T h v ^ 2 - blockCount T h v)
  let e := E.indicator f
  let g := fun v => K * (pulse 0 h v + pulse T (T + h) v)
  have hT : 0 < T := by linarith
  have hM : 0 ≤ M := by
    have := Real.log_nonneg (show 1 ≤ 2 * T + 4 by linarith)
    dsimp [M]
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfg {c b : ℝ} (hc : 0 ≤ c ∧ c ≤ M) (hb : 0 ≤ b ∧ b ≤ M) :
      |(c ^ 2 - c) - (b ^ 2 - b)| ≤ K := by
    have hc₂ := sq_le_sq' (by linarith [hc.1] : -M ≤ c) hc.2
    have hb₂ := sq_le_sq' (by linarith [hb.1] : -M ≤ b) hb.2
    dsimp [K]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg c, hc.2, hb.1],
      by nlinarith [sq_nonneg b, hb.2, hc.1]⟩
  have hbound (v : ℝ) : |e v| ≤ g v := by
    by_cases hev : v ∈ E
    · have hwide : v ∈ Ioc 0 (T + h) := by
        rcases hev with H | H
        · exact ⟨H.1, by linarith [H.2]⟩
        · exact ⟨by linarith [H.1], H.2⟩
      have hv0 := hwide.1
      have hvT := hwide.2
      have ha : 0 ≤ 2 * T - v := by linarith
      have hb := block_le_forward hh hwide ha
      have hc : (Ncount (2 * T - v) (2 * T - v + h) : ℝ) ≤ M :=
        (hloc _ _ ha (by linarith) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith))
      have hcount : 0 ≤ count T h v ∧ count T h v ≤ M := by
        unfold count
        by_cases H : v ∈ Ioc 0 T
        · rw [Set.indicator_of_mem H]
          exact ⟨by positivity, hc⟩
        · rw [Set.indicator_of_notMem H]
          exact ⟨le_rfl, hM⟩
      have h1 := hfg hcount ⟨hb.1, hb.2.trans hc⟩
      have hg : K ≤ g v := by
        dsimp [g, pulse, Set.indicator]
        rcases hev with H | H
        · rw [if_pos H]
          split_ifs <;> linarith
        · rw [if_pos H]
          split_ifs <;> linarith
      exact (show |e v| = |f v| from congrArg abs (Set.indicator_of_mem hev f)).le.trans
        (h1.trans hg)
    · have h1 : v ∉ Ioc 0 h := fun H => hev (Or.inl H)
      have h2 : v ∉ Ioc T (T + h) := fun H => hev (Or.inr H)
      simp [e, hev, g, pulse, h1, h2]
  have hi : Integrable e := by
    have hc : Integrable (fun t => count T h t ^ 2 - count T h t) := by
      simp_rw [count_eq_window hT.le hh]
      exact (windowCount_sq_integrable _ _ _ _).sub (windowCount_integrable _ _ _ _)
    have hb : Integrable (fun t => blockCount T h t ^ 2 - blockCount T h t) :=
      (windowCount_sq_integrable _ _ _ _).sub (windowCount_integrable _ _ _ _)
    exact (hc.sub hb).indicator (measurableSet_Ioc.union measurableSet_Ioc)
  have hg : Integrable g := ((pulse_integrable 0 h).add (pulse_integrable T (T + h))).const_mul K
  have hm := integral_mono hi hg (fun v => (abs_le.mp (hbound v)).2)
  have hn := integral_mono hg.neg hi (fun v => (abs_le.mp (hbound v)).1)
  have hi' : |∫ v, e v| ≤ ∫ v, g v :=
    abs_le.mpr ⟨by simpa only [Pi.neg_apply, integral_neg] using hn, hm⟩
  have hg' : (∫ v, g v) = 2 * h * K := by
    dsimp only [g]
    rw [integral_const_mul, integral_add (pulse_integrable _ _) (pulse_integrable _ _),
      integral_pulse, integral_pulse, sub_zero, add_sub_cancel_left, max_eq_left hh]
    ring
  change |(∫ v, e v) / T| ≤ 2 * h * K / T
  rw [abs_div, abs_of_pos hT, ← hg']
  exact div_le_div_of_nonneg_right hi' hT.le

/-- A triangular ordered-pair sum per physical starting-height length.
Use any positive unfolding for both ordinates. -/
def unfoldedPairs (T L r : ℝ) :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, tent r
    |L * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)|) / (T * L)

private theorem pairs_scale (T h : ℝ) {L : ℝ} (hL : 0 < L) :
    unfoldedPairs T L (L * h) = unfoldedPairs T 1 h := by
  classical
  have he (x : ℝ) : tent (L * h) |L * x| = L * tent h |x| := by
    rw [tent, tent, abs_mul, abs_of_pos hL, ← mul_sub, mul_max_of_nonneg _ _ hL.le, mul_zero]
  unfold unfoldedPairs
  simp only [he, one_mul, mul_one, ← Finset.mul_sum]
  by_cases ht : T = 0
  · simp [ht]
  · field_simp [ht, hL.ne']

/-- The actual variance equals the physical triangle on the block, plus the
explicit endpoint contribution and the two centering terms. -/
theorem variance_eq_unfolded {T h L : ℝ} (ht : 2 * Real.pi < T) (hh : 0 ≤ h)
    (hL : 0 < L) (hne : (signedRanks T).Nonempty) :
    variance T h = unfoldedPairs T L (L * h) + mean T h - (mean T h) ^ 2 + endpointTerm T h := by
  have hr : (ranks T).Nonempty := signedRanks_eq T ▸ hne
  have hc : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hr).ne'
  have ht0 : T ≠ 0 := by linarith [Real.pi_gt_three]
  have hs := (scale_pos ht).ne'
  rw [pairs_scale T h hL, ← pairs_scale T h (scale_pos ht)]
  have he := variance_triangle_endpoints ht hh
  unfold triangle at he
  have eqs := congrArg (fun z : ℝ => z * ((ranks T).card : ℝ)) he
  simp only [div_mul_cancel₀ _ hc] at eqs
  unfold unfoldedPairs
  rw [eqs]
  field_simp [ht0, hs]
  ring

/-- A height-dependent bound uniform in all physical widths through one,
retaining the linear factor in the width. -/
theorem endpointTerm_uniform_linear :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
      0 ≤ g T ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 → |endpointTerm T w| ≤ w * g T := by
  obtain ⟨A,hA,hb⟩ := endpointTerm_bound
  have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have ha : Tendsto (fun n : ℝ => 2 * n + 4) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [ht.eventually_ge_atTop z, ht.eventually_ge_atTop 0] with n hn hp
    linarith
  have hq : Tendsto (fun n : ℝ => (2 * n + 4) / n) atTop (𝓝 2) := by
    have h : Tendsto (fun n : ℝ => 4 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    have h' : Tendsto (fun n : ℝ => 2 + 4 / n) atTop (𝓝 2) := by simpa using h.const_add 2
    apply h'.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hl (k : ℕ) : Tendsto (fun n : ℝ => Real.log (2 * n + 4) ^ k / n) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => (Real.log x) ^ k / x) atTop (𝓝 0) := by
      apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp Real.tendsto_log_atTop).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_def, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
    have he := (hbase.comp ha).mul hq
    apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [zero_mul] using he).congr'
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def]
    field_simp [hn.ne', show 2 * n + 4 ≠ 0 by linarith]
  let g := fun n => 8 * A ^ 2 * (Real.log (2 * n + 4) ^ 2 / n) +
    4 * A * (Real.log (2 * n + 4) ^ 1 / n)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, g] using
      (((hl 2).const_mul (8 * A ^ 2)).add ((hl 1).const_mul (4 * A)))
  refine ⟨g,hg,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hp : 0 ≤ Real.log (2 * T + 4) := Real.log_nonneg (by linarith)
  have hT0 : 0 < T := by linarith
  have hA0 : 0 ≤ A := by linarith
  constructor
  · dsimp [g]
    positivity
  · intro w hw hw'
    exact (hb T w hT hw hw').trans_eq (by dsimp [g]; ring)

/-- The two endpoint strips vanish along every bounded physical width in [0,1]. -/
theorem endpointTerm_tendsto (T h : ℕ → ℝ) (ht : Tendsto T atTop atTop)
    (hh : ∀ᶠ n in atTop, 0 ≤ h n ∧ h n ≤ 1) :
    Tendsto (fun n => endpointTerm (T n) (h n)) atTop (𝓝 0) := by
  obtain ⟨g,hg,hb⟩ := endpointTerm_uniform_linear
  apply squeeze_zero_norm' _ (hg.comp ht)
  filter_upwards [ht.eventually hb,hh] with n hn hw
  rw [Real.norm_eq_abs]
  exact (hn.2 _ hw.1 hw.2).trans (by simpa using mul_le_mul_of_nonneg_right hw.2 hn.1)

/-- Fujii's external variance limit transfers to the ordinary triangular pair sum
of the actual block at any common positive unfolding. -/
theorem fujii_unfolded_pairs (T h d L : ℕ → ℝ) (ht : Tendsto T atTop atTop)
    (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 0 ≤ h n ∧ h n ≤ 1)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hf : Tendsto (fun n => variance (T n) (h n) / Real.log (d n)) atTop
      (𝓝 (1 / Real.pi ^ 2))) :
    Tendsto (fun n => (unfoldedPairs (T n) (L n) (L n * h n) + mean (T n) (h n) -
      (mean (T n) (h n)) ^ 2) / Real.log (d n)) atTop (𝓝 (1 / Real.pi ^ 2)) := by
  have hr := (endpointTerm_tendsto T h ht hh).div_atTop (Real.tendsto_log_atTop.comp hd)
  apply (show Tendsto _ _ (𝓝 (1 / Real.pi ^ 2)) from
    by simpa only [sub_zero] using hf.sub hr).congr'
  filter_upwards [ht.eventually_gt_atTop (2 * Real.pi), ht.eventually eventually_anchor_nonempty,
    hh, hL] with n hn hne hw hpos
  rw [Function.comp_apply, ← sub_div, variance_eq_unfolded hn hw.1 hpos hne]
  ring

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.endpointTerm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpointTerm_bound

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.fujii_unfolded_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fujii_unfolded_pairs

end RiemannResearch.Analysis.DyadicGapVarianceDuality
