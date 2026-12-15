import RiemannResearch.Analysis.PassageMomentDensity
import RiemannResearch.Analysis.ActualBellottiNearUnityEdge
import RiemannResearch.Analysis.ReflectedPassageOrigin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# First moment at a moving extremal zero

Source: Chapter 04, "Which moments detect a fixed pair", and the December
15 note. The uniform input needs to see just one extremal ordinate, not
every zero. Near-unity density is needed only in a fourfold window at the
current record. Outside it the internal Ingham theorem suffices.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine

namespace PassageMoment

/-- One fully visible row within a bounded log-distance of the top. -/
def Visible (n : ℕ) (γ : ℝ) : Prop :=
  ∃ j : Fin n, ∀ r < 3 * n^3, top n - 1 ≤ logCell (n^3) j r ∧
    (1/2 : ℝ) ≤ Real.cos (γ * logCell (n^3) j r)

/-- No separation or simplicity assumption on the attaining copy. -/
theorem visible_lower (o : RowOrder) {n : ℕ} (hn : 0 < n) {T : ℝ}
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) (hh : gap ρ ≤ 1 / 4)
    (hl : 32 ≤ top n) (hr : Visible n ρ.im) :
    Real.exp ((1/2 - gap ρ) * top n - 8) ≤ excess o n ρ := by
  obtain ⟨j, hj⟩ := hr
  have hv := reflectedOrigin_visible_row o (by positivity : 0 < n^3)
    (ρ.re-1/2) ρ.im (top n - 1) j hj
  have he : 1/2 - gap ρ = |ρ.re-1/2| := by unfold gap; ring
  let x := (1/2 - gap ρ) * top n - 8
  have hx : 0 ≤ x := by unfold x; nlinarith
  have h1 := Real.one_le_exp hx
  have hd := displacement_lt_half hρ
  have ha : x + 6 ≤ |ρ.re-1/2| * (top n - 1) := by
    dsimp [x]
    rw [he]
    linarith
  have hb := Real.exp_le_exp.mpr ha
  have h6 : 16 ≤ Real.exp 6 := by
    rw [show (6:ℝ) = 3 + 3 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 3]
  rw [Real.exp_add] at hb
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hc := (abs_le.mp (reflectedOrigin_critical o hn (by positivity : 0 < n^3) ρ.im)).2
  apply le_trans _ (le_max_right _ _)
  unfold originAt
  rw [← sub_div]
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  change Real.exp x * Real.sqrt 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h6 (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_left hs (Real.exp_pos x).le]

/-- A uniform slope with polylogarithmic loss. Only occupied abscissae
are needed. The slope 3 is available without a density hypothesis. -/
def Slope (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
    rightInclusiveCount T (1 - gap ρ) ≤
      Real.exp (C * Real.log (Real.log T) + a * Real.log T * gap ρ)

theorem slope_three : Slope 3 := ⟨4, by norm_num, ingham_at_gaps⟩

def NegligibleLogs (b : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ T : ℝ in atTop, C * Real.log (Real.log T) ≤ Real.log T * b T

/-- Any near-unity exponent o(u) suffices. Here we use the repository's
existing square-root formulation of that input. -/
def NearEdge : Prop :=
  ∃ σ B P : ℝ, σ < 1 ∧ 0 ≤ B ∧ 0 < P ∧ NearUnityDensityHypothesis σ B P

theorem localized_count {a k : ℝ} (ha : 0 < a) (hak : a < k) (hS : Slope a)
    (hU : NearEdge) {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ T : ℝ in atTop, 0 < b T) (hl : NegligibleLogs b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, k * Real.log T ≤ s →
      ∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ →
        rightInclusiveCount T (1 - gap ρ) ≤
          Real.exp (ε * (Real.log T * b T) + s * (gap ρ - b T)) := by
  obtain ⟨C,hC,hcount⟩ := hS
  obtain ⟨σ,B,P,hσ,hB,hP,H,hH,hd⟩ := hU
  let M := k / (k-a)
  have hk := ha.trans hak
  have hM : 0 < M := div_pos hk (by linarith)
  have hmul : (k-a)*M = k := mul_div_cancel₀ _ (by linarith : k-a ≠ 0)
  have ht : Tendsto (fun T => M * b T) atTop (𝓝 0) := by
    simpa using hb.const_mul M
  have ht' : Tendsto (fun T => B * Real.sqrt (M * b T) * M) atTop (𝓝 0) := by
    simpa using (ht.sqrt.const_mul B).mul_const M
  filter_upwards [hcount, hd, ht.eventually_le_const (show 0 < 1-σ by linarith),
    ht'.eventually_le_const (half_pos hε), hp, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (Real.log H),
    hl ((C+P+1)/(ε/2)) (by positivity)] with T hco hde hsm hsq hpos hL hHH hcost
  intro s hs ρ hρ hmin
  have ht0 : 0 < T := (mem_cutoff.mp hρ).2.1.trans_le (mem_cutoff.mp hρ).2.2
  have hL0 : 0 < Real.log T := by linarith
  have hll := Real.log_nonneg hL
  change Real.log H ≤ Real.log (Real.log T) at hHH
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ε/2)] at hcost
  have hsf := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hmin)
  by_cases hsmall : gap ρ ≤ M * b T
  · have hσ' : 1 - gap ρ ∈ Set.Icc σ 1 := ⟨by linarith, by linarith⟩
    refine (hde _ hσ').trans ?_
    rw [sub_sub_cancel, Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hL0]
    have hx : B * Real.sqrt (gap ρ) * gap ρ ≤ ε/2 * b T :=
      calc
        _ ≤ B * Real.sqrt (M * b T) * (M * b T) := by gcongr; exact (gap_pos hρ).le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq hpos.le
    have hlog : Real.log H + Real.log (Real.log T) * P ≤ ε/2 * (Real.log T * b T) := by
      nlinarith [mul_nonneg hC.le hll]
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
    nlinarith [mul_le_mul_of_nonneg_left hmain hL0.le, mul_nonneg hP.le hll,
      mul_nonneg hε.le (mul_pos hL0 hpos).le]

/-- The visible-copy input concerns the attaining copy only. The first
moment reads its distance to the 1-line to relative error tending to zero. -/
theorem first_moment (o : RowOrder) (n : ℝ → ℕ) (b : ℝ → ℝ)
    (hU : NearEdge)
    (hs : ∀ᶠ T : ℝ in atTop, 0 < n T ∧ 4 * Real.log T ≤ top (n T) ∧
      top (n T) ≤ 4 * Real.log T + 12 * Real.log (Real.log T))
    (hb : Tendsto b atTop (𝓝 0)) (hl : NegligibleLogs b)
    (hr : ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) ∧
      ∃ c : Copies T, gap c.1.1 = b T ∧ Visible (n T) c.1.1.im) :
    Tendsto (fun T => (1/4 - rate o (n T) T 1) / b T) atTop (𝓝 1) := by
  have hp : ∀ᶠ T : ℝ in atTop, 0 < b T := by
    filter_upwards [hr] with T hh
    obtain ⟨c, he, _⟩ := hh.2
    exact he ▸ gap_pos c.1.2
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hco := localized_count (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<4)
    slope_three hU hb hp hl hε
  filter_upwards [hs, hr, eventually_cost, hco, hp, hl (12/ε) (by positivity),
    hb.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 8]
    with T ⟨hn, hlow, hhigh⟩ ⟨hmin, c, he, hv⟩ ⟨hN, hNL, hNU, hcharge⟩
      hc ht hcost hsmall hLL hL
  change 1 ≤ Real.log (Real.log T) at hLL
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hcost
  have heps := mul_pos hε ht
  have hprod := mul_le_mul_of_nonneg_right hlow heps.le
  have htop := top_pos (n T)
  have hpos : 0 < ε * (Real.log T * b T) := mul_pos hε
    (mul_pos (by linarith) ht)
  have hu : rate o (n T) T 1 ≤ 1/4 - b T + (ε/2)*b T := by
    apply rate_of_counts (b := b T) (E := ε * (Real.log T * b T)) o hn one_pos hN
    · have hq : 1/8 ≤ 1/4 - b T + (ε/2) * b T := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hq htop.le, Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ) < 2)]
    · intro ρ hρ
      rw [one_mul]
      exact hc _ hlow ρ hρ (hmin _ hρ)
    · linarith
  have hd := visible_lower o hn c.1.2 (by linarith) (by linarith) hv
  have hd' := rate_lower o (n T) one_pos hN c hd
  rw [he, div_one] at hd'
  have hd'' := (div_le_iff₀ htop).mp hd'
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  constructor
  · apply (lt_div_iff₀ ht).mpr
    linarith
  · apply (div_lt_iff₀ ht).mpr
    apply (mul_lt_mul_iff_left₀ htop).mp
    linarith

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
