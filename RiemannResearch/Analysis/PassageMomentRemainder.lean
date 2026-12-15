import RiemannResearch.Analysis.PassageMomentSlope
import RiemannResearch.Analysis.PassageMomentSchedule

/-!
# Quantitative error for the record gap

Source: Chapter 04 moment estimate, Sections 2 and 4. Retain the
three-halves power at the bottom of the occupied band. A single visible
minimizer suffices for the other inequality. This avoids an asymptotic
formula for the entire weighted sum. The density and row hypotheses
remain explicit.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine
namespace PassageMoment

private theorem record_count {a k : ℝ} (ha : 0 < a) (hak : a < k) (hS : Slope a)
    (hU : NearEdge) {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ T : ℝ in atTop, 0 < b T) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, k * Real.log T ≤ s →
      ∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ →
        rightInclusiveCount T (1 - gap ρ) ≤ Real.exp
          (A * (Real.log T * (Real.sqrt (b T) * b T) + Real.log (Real.log T)) +
            s * (gap ρ - b T)) := by
  obtain ⟨C,hC,hcount⟩ := hS
  obtain ⟨σ,B,P,hσ,hB,hP,H,hH,hd⟩ := hU
  let M := k / (k-a)
  have hk := ha.trans hak
  have hM : 0 < M := div_pos hk (by linarith)
  have hmul : (k-a)*M = k := mul_div_cancel₀ _ (by linarith : k-a ≠ 0)
  have ht : Tendsto (fun T => M * b T) atTop (𝓝 0) := by simpa using hb.const_mul M
  let A := C + P + 3 + B * Real.sqrt M * M
  have hB' : 0 ≤ B * Real.sqrt M * M := by positivity
  have hA : B * Real.sqrt M * M ≤ A := by unfold A; linarith
  refine ⟨A, by unfold A; linarith, ?_⟩
  filter_upwards [hcount, hd, ht.eventually_le_const (show 0 < 1-σ by linarith), hp,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (Real.log H)]
    with T hco hde hsm hpos hL hHH
  intro s hs ρ hρ hmin
  have ht0 : 0 < T := (mem_cutoff.mp hρ).2.1.trans_le (mem_cutoff.mp hρ).2.2
  have hL0 : 0 < Real.log T := by linarith
  have hll := Real.log_nonneg hL
  change Real.log H ≤ Real.log (Real.log T) at hHH
  have hsf := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hmin)
  have hbase : 0 ≤ A * (Real.log T * (Real.sqrt (b T) * b T)) := by
    have : 0 ≤ A := hB'.trans hA
    positivity
  by_cases hsmall : gap ρ ≤ M * b T
  · have hσ' : 1 - gap ρ ∈ Set.Icc σ 1 := ⟨by linarith, by linarith⟩
    refine (hde _ hσ').trans ?_
    rw [sub_sub_cancel, Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hL0]
    have hx : B * Real.sqrt (gap ρ) * gap ρ ≤ A * (Real.sqrt (b T) * b T) := by
      calc
        _ ≤ B * Real.sqrt (M * b T) * (M * b T) := by gcongr; exact (gap_pos hρ).le
        _ = B * Real.sqrt M * M * (Real.sqrt (b T) * b T) := by rw [Real.sqrt_mul hM.le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
    have hlog := mul_le_mul_of_nonneg_right (show P+1 ≤ A by unfold A; linarith) hll
    calc
      _ = Real.exp (Real.log H + Real.log T * (B * Real.sqrt (gap ρ) * gap ρ) +
          Real.log (Real.log T) * P) := by rw [Real.exp_add, Real.exp_add, Real.exp_log hH]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hx hL0.le,
          mul_nonneg ((mul_pos hk hL0).le.trans hs) (sub_nonneg.mpr hmin)])
  · have hmain : a * gap ρ ≤ k * (gap ρ - b T) := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (sub_pos.mpr hak).le,
        congrArg (fun y => y * b T) hmul]
    refine (hco ρ hρ).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left hmain hL0.le,
      mul_le_mul_of_nonneg_right (show C ≤ A by unfold A; linarith) hll]

/-- A two-sided bound with the moving centering. The constant is uniform
in the moment order subject to the displayed lower bound. -/
theorem record_remainder (o : RowOrder) (b : ℝ → ℝ)
    {a k : ℝ} (ha : 0 < a) (hak : a < k) (hk : 2 < k)
    (hS : Slope a) (hU : NearEdge) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (fastRows T) c.1.1.im) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℝ, k * Real.log T ≤ p * top (fastRows T) →
      |1/2 - Real.log T / (p * top (fastRows T)) - rate o (fastRows T) T p - b T| ≤
        A * (Real.sqrt (b T) * b T + Real.log (Real.log T) / Real.log T) := by
  have hp : ∀ᶠ T : ℝ in atTop, 0 < b T := by
    filter_upwards [hr] with T hh
    obtain ⟨c, he, _⟩ := hh.2
    exact he ▸ gap_pos c.1.2
  obtain ⟨A,hA,hco⟩ := record_count ha hak hS hU hb hp
  let d := (1/2 - 1/k)/2
  have hk0 : 0 < k := by linarith
  have hd : 0 < d := by
    have h : 1/k < 1/2 := (div_lt_iff₀ hk0).mpr (by linarith)
    unfold d
    linarith
  refine ⟨A, by linarith, ?_⟩
  filter_upwards [hr, hp, hco, fastRows_scale, eventually_cost, hb.eventually_le_const hd,
    hb.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    (top_tendsto.comp fastRows_top).eventually_ge_atTop (Real.log 2 / d),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 8]
    with T ⟨hmin,c,he,hv⟩ hbp hc ⟨hn,hl,_⟩ ⟨hN,hNL,hNU,hch⟩ hb' hb4 ht hll hL
  intro p hs
  have hL0 : 0 < Real.log T := by linarith
  have htop := top_pos (fastRows T)
  have hpos := (mul_pos hk0 hL0).trans_le hs
  have hpp := pos_of_mul_pos_left hpos htop.le
  change 1 ≤ Real.log (Real.log T) at hll
  let E := Real.sqrt (b T) * b T + Real.log (Real.log T) / Real.log T
  have heq : Real.log T * E =
      Real.log T * (Real.sqrt (b T) * b T) + Real.log (Real.log T) := by
    unfold E
    rw [mul_add, mul_div_cancel₀ _ hL0.ne']
  have he₁ : Real.log (Real.log T) ≤ Real.log T * E := by
    rw [heq]
    exact le_add_of_nonneg_left (by positivity)
  have hE : 0 < E := pos_of_mul_pos_right (by linarith : 0 < Real.log T * E) hL0.le
  have hAE := mul_pos (by linarith : 0 < A) hE
  have hbig : 3 * Real.log (Real.log T) ≤ Real.log T * (A * E) := by
    linarith [mul_le_mul_of_nonneg_right hA (mul_pos hL0 hE).le]
  have hsp : 2 * Real.log T ≤ p * top (fastRows T) := by nlinarith
  have hdiv : Real.log T / (p * top (fastRows T)) ≤ 1/k := by
    rw [div_le_div_iff₀ hpos hk0]
    linarith
  have ht' := (div_le_iff₀ hd).mp ht
  change Real.log 2 ≤ top (fastRows T) * d at ht'
  have hx : d ≤ 1/2 - Real.log T / (p * top (fastRows T)) - b T + A*E := by
    unfold d at *
    linarith
  have hu : rate o (fastRows T) T p ≤
      1/2 - Real.log T / (p * top (fastRows T)) - b T + A*E := by
    apply rate_of_counts (b := b T) (E := A * (Real.log T * E)) o hn hpp hN
    · linarith [mul_le_mul_of_nonneg_right hx htop.le]
    · intro ρ hρ
      rw [heq]
      exact hc _ hs ρ hρ (hmin ρ hρ)
    · linarith [mul_div_cancel₀ (Real.log T) hpos.ne', mul_le_mul_of_nonneg_right hsp hAE.le]
  have hv' := visible_lower o hn c.1.2 (by linarith) (by linarith) hv
  have hlower := (div_le_iff₀ htop).mp (rate_lower o (fastRows T) hpp hN c hv')
  rw [he] at hlower
  rw [abs_le]
  constructor
  · change -(A * E) ≤ _
    linarith
  · change _ ≤ A * E
    apply (mul_le_mul_iff_right₀ hpos).mp
    have h1 : Real.log (Real.log T) ≤ p * top (fastRows T) * (A*E/3) := by
      linarith [mul_le_mul_of_nonneg_right hsp hAE.le]
    have h2 : 8 ≤ top (fastRows T) * (2*(A*E)/3) := by
      linarith [mul_le_mul_of_nonneg_right hl hAE.le]
    linarith [mul_le_mul_of_nonneg_left hlower hpp.le,
      mul_div_cancel₀ (Real.log T) hpos.ne',
      mul_div_cancel₀ (Real.log (Ncount 0 T : ℝ)) hpp.ne',
      mul_le_mul_of_nonneg_left h2 hpp.le]

theorem remainder_of_limit (o : RowOrder) (p b : ℝ → ℝ)
    (hG : GuthMaynardDensityHypothesis) (hU : NearEdge)
    {κ : ℝ} (hκ : 30 / 13 < κ)
    (hk : Tendsto (fun T => p T * top (fastRows T) / Real.log T) atTop (𝓝 κ))
    (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (fastRows T) c.1.1.im) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      |1/2 - Real.log T / (p T * top (fastRows T)) - rate o (fastRows T) T (p T) - b T| ≤
        A * (Real.sqrt (b T) * b T + Real.log (Real.log T) / Real.log T) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hκ
  obtain ⟨k,hk₀,hk'⟩ := exists_between ha'
  obtain ⟨A,hA,h⟩ := record_remainder o b (by linarith : 0 < a) hk₀ (by linarith)
    (slope_of_counts hG hU ha) hU hb hr
  refine ⟨A,hA,?_⟩
  filter_upwards [hk.eventually (le_mem_nhds hk'), eventually_gt_atTop (1:ℝ), h]
    with T ht hT h'
  exact h' _ ((le_div_iff₀ (Real.log_pos hT)).mp ht)


/-- The input needed for a *relative* conclusion follows from the width
bound alone, with no bounded-count hypothesis. -/
theorem negligible_of_edge (hv : BellottiKorobovVinogradovCount)
    {b : ℝ → ℝ} (hr : ∀ᶠ T : ℝ in atTop, ∃ c : Copies T, gap c.1.1 = b T) :
    NegligibleLogs b := by
  intro C hC
  filter_upwards [hv, hr, width_negligible C hC, eventually_gt_atTop (1:ℝ)]
    with T hz ⟨c,he⟩ hc hT
  have ha := (rightInclusiveCount_eq_zero_iff _ _).mp hz
  have h₁ := ha _ c.1.2
  have h₂ := ha _ (reflect_mem c.1.2)
  rw [reflect_re] at h₂
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_pos hT).le)
  rw [← he]
  unfold gap width bellottiAbscissa
  rw [le_sub_comm, abs_le]
  constructor <;> linarith

/-- From the additive error to the ratio limit for a moving order.
This also applies directly to the internal slope three. -/
theorem record_relative (o : RowOrder) (p b : ℝ → ℝ)
    {a k : ℝ} (ha : 0 < a) (hak : a < k) (hk : 2 < k) (hS : Slope a)
    (hU : NearEdge) (hb : Tendsto b atTop (𝓝 0)) (hl : NegligibleLogs b)
    (hs : ∀ᶠ T : ℝ in atTop, k * Real.log T ≤ p T * top (fastRows T))
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (fastRows T) c.1.1.im) :
    Tendsto (fun T => (1/2 - Real.log T / (p T * top (fastRows T)) -
      rate o (fastRows T) T (p T)) / b T) atTop (𝓝 1) := by
  obtain ⟨A,hA,hu⟩ := record_remainder o b ha hak hk hS hU hb hr
  have hlim : Tendsto (fun T => Real.sqrt (b T)) atTop (𝓝 0) := by simpa using hb.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu, hs, hr, eventually_gt_atTop (1:ℝ),
    hlim.eventually_le_const (show 0 < ε / (3*A) by positivity),
    hl (3*A/ε) (by positivity)] with T hc hsp ⟨_,c,he,_⟩ hT hsmall hlog
  have hbp : 0 < b T := he ▸ gap_pos c.1.2
  have hL := Real.log_pos hT
  have hs' := (le_div_iff₀ (by positivity : 0 < 3*A)).mp hsmall
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hlog
  have hlog' : 3*A * (Real.log (Real.log T) / Real.log T) ≤ ε * b T := by
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith
  have hu' := abs_le.mp (hc _ hsp)
  have hv : A * (Real.sqrt (b T) * b T + Real.log (Real.log T) / Real.log T) < ε * b T := by
    linarith [mul_le_mul_of_nonneg_right hs' hbp.le, mul_pos hε hbp]
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  constructor
  · apply (lt_div_iff₀ hbp).mpr
    linarith [hu'.1]
  · apply (div_lt_iff₀ hbp).mpr
    linarith [hu'.2]

/-- Both the additive error and the leading coefficient one are obtained
for all limiting orders above 30/13 under the indicated inputs. -/
theorem relative_of_limit (o : RowOrder) (p b : ℝ → ℝ)
    (hG : GuthMaynardDensityHypothesis) (hU : NearEdge) (hv : BellottiKorobovVinogradovCount)
    {κ : ℝ} (hκ : 30 / 13 < κ)
    (hk : Tendsto (fun T => p T * top (fastRows T) / Real.log T) atTop (𝓝 κ))
    (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (fastRows T) c.1.1.im) :
    Tendsto (fun T => (1/2 - Real.log T / (p T * top (fastRows T)) -
      rate o (fastRows T) T (p T)) / b T) atTop (𝓝 1) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hκ
  obtain ⟨k,hk₀,hk'⟩ := exists_between ha'
  have hl : NegligibleLogs b := by
    apply negligible_of_edge hv
    filter_upwards [hr] with T ⟨_,c,he,_⟩
    exact ⟨c,he⟩
  refine record_relative o p b (by linarith : 0 < a) hk₀ (by linarith)
    (slope_of_counts hG hU ha) hU hb hl ?_ hr
  filter_upwards [hk.eventually (le_mem_nhds hk'), eventually_gt_atTop (1:ℝ)] with T ht hT
  exact (le_div_iff₀ (Real.log_pos hT)).mp ht

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
