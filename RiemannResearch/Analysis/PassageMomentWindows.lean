import RiemannResearch.Analysis.PassageMomentFrontier
import RiemannResearch.Analysis.ActualBellottiCriticalWeight
import RiemannResearch.Analysis.ActualDyadicInghamOccupiedBoundary
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Half of each double-log block

Source: Chapter 04 moment note, December 15. Heights are parametrized by
t = log log T. Each possible witness forbids only a short interval of t.
The bounded edge count and asymptotic zero-free width of Bellotti are
explicit inputs, with the repository's positive-height conventions.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine

open MeasureTheory Set
namespace PassageMoment

def height (t : ℝ) := Real.exp (Real.exp t)

theorem height_mono : StrictMono height := fun _ _ h =>
  Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr h)

theorem height_top : Tendsto height atTop atTop :=
  Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop

def width (T : ℝ) := 1 - bellottiAbscissa T

theorem width_lim : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_bellottiAbscissa

theorem width_pos : ∀ᶠ T : ℝ in atTop, 0 < width T := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hT
  have h₁ := Real.log_pos hT
  have h₂ : 0 < Real.log T := by linarith
  unfold width bellottiAbscissa
  rw [sub_sub_cancel]
  positivity

theorem width_negligible : NegligibleLogs width := by
  intro C hC
  filter_upwards [eventually_loglog_le_bellottiWidth C hC, eventually_gt_atTop (1 : ℝ)]
    with T hT ht
  exact (div_le_iff₀ (Real.log_pos ht)).mp hT |>.trans_eq (mul_comm _ _)

theorem width_clock {t : ℝ} (ht : 0 < t) :
    width (height t) =
      Real.exp (-(t * (2/3) + Real.log t * (1/3))) / (240359/5000) := by
  unfold width bellottiAbscissa height
  rw [sub_sub_cancel, Real.log_exp, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.rpow_def_of_pos ht, Real.log_exp, Real.exp_neg, Real.exp_add]
  field_simp

private theorem width_compare {a t d : ℝ} (ha : 2 ≤ a)
    (ht : t ∈ Icc a (a + Real.log 2)) (hd : d ∈ Ioc (0 : ℝ) 1) :
    Real.exp (2*d/3) * width (height t) ≤ width (height (t-d)) ∧
    Real.exp (2*d/3) * width (height t) ≤ Real.exp 3 * width (height (a + Real.log 2)) := by
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  obtain ⟨ht₁, ht₂⟩ := ht
  have htp : 0 < t := by linarith
  have hdp : 0 < t-d := by linarith [hd.2]
  have hhigh : 0 < a + Real.log 2 := by linarith
  have hs := Real.log_le_log hdp (show t - d ≤ t by linarith [hd.1])
  have hu := Real.log_le_log hhigh (show a + Real.log 2 ≤ 2 * t by linarith)
  rw [Real.log_mul (by norm_num) htp.ne'] at hu
  rw [width_clock htp, width_clock hdp, width_clock hhigh, ← mul_div_assoc (Real.exp (2*d/3)),
    ← mul_div_assoc (Real.exp 3), ← Real.exp_add, ← Real.exp_add]
  constructor
  · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hd.2])) (by norm_num)

private theorem witness_card (T σ : ℝ) :
    (((ActualZeroOrdinate.cutoff T).filter (fun z => σ ≤ z.re)).card : ℝ) ≤
      rightInclusiveCount T σ := by
  classical
  unfold rightInclusiveCount realSum
  calc
    _ = ∑ _ρ ∈ (ActualZeroOrdinate.cutoff T).filter (fun z => σ ≤ z.re), (1:ℝ) := by simp
    _ ≤ _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro ρ hρ
      by_cases h : σ ≤ ρ.re
      · simp only [if_pos h, mul_one]
        exact_mod_cast multiplicity_pos hρ
      · simp [h]

private theorem uncovered (a d : ℝ) (hd : 0 < d) (S : Finset ℂ)
    (hs : (S.card : ℝ) * d ≤ Real.log 2 / 2) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc a (a + Real.log 2) ∧
      Real.log 2 / 2 ≤ volume.real E ∧
      ∀ t ∈ E, ∀ ρ ∈ S, Real.log (Real.log ρ.im) ∉ Ioc (t-d) t := by
  let I := Icc a (a + Real.log 2)
  let f := fun ρ : ℂ => I ∩ Icc (Real.log (Real.log ρ.im)) (Real.log (Real.log ρ.im) + d)
  let U := ⋃ ρ ∈ S, f ρ
  have hm : MeasurableSet U := by
    unfold U f I
    exact S.measurableSet_biUnion (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
  have hsub : U ⊆ I := by
    intro t ht
    obtain ⟨ρ, -, hv⟩ := Set.mem_iUnion₂.mp ht
    exact hv.1
  have hl : volume.real U ≤ Real.log 2 / 2 := by
    refine (measureReal_biUnion_finset_le S f).trans (le_trans ?_ hs)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro ρ _
    refine (measureReal_mono (μ := volume) (Set.inter_subset_right (s := I)
      (t := Icc (Real.log (Real.log ρ.im)) (Real.log (Real.log ρ.im) + d)))
      (by rw [Real.volume_Icc]; finiteness)).trans ?_
    rw [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hd.le]
  refine ⟨I \ U, measurableSet_Icc.diff hm, Set.sdiff_subset, ?_, ?_⟩
  · rw [measureReal_sdiff hsub hm (by unfold I; rw [Real.volume_Icc]; finiteness),
      Real.volume_real_Icc, add_sub_cancel_left,
      max_eq_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    linarith
  · intro t ht ρ hρ hh
    exact ht.2 (Set.mem_iUnion₂.mpr ⟨ρ,hρ,ht.1,hh.2,by linarith [hh.1]⟩)

/-- A measurable set of clocks in every sufficiently late block. -/
theorem many_edges (hv : BellottiKorobovVinogradovCount) (hw : BellottiBoundedEdgeCount) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ a : ℝ in atTop,
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc a (a + Real.log 2) ∧
        Real.log 2 / 2 ≤ volume.real E ∧
        ∀ t ∈ E, ∀ ρ ∈ ActualZeroOrdinate.cutoff (height t), c * width (height t) ≤ gap ρ := by
  classical
  obtain ⟨M, hM, hbound⟩ := hw (Real.exp 3) (Real.exp_pos _)
  let d := min 1 (Real.log 2 / 2 / M)
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity), min_le_left _ _⟩
  have hmd : M * d ≤ Real.log 2 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨Real.exp (2*d/3), Real.one_lt_exp_iff.mpr (by linarith [hd.1]), ?_⟩
  obtain ⟨a₀, h₀⟩ := eventually_atTop.1 (height_top.eventually hv)
  obtain ⟨a₁, h₁⟩ := eventually_atTop.1 (height_top.eventually hbound)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (a₀+1),
    eventually_ge_atTop a₁] with a ha ha₀ ha₁
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  let U := height (a + Real.log 2)
  let σ := 1 - Real.exp 3 * width U
  let S := (ActualZeroOrdinate.cutoff U).filter (fun z => σ ≤ z.re)
  have hS : (S.card : ℝ) ≤ M :=
    (witness_card _ _).trans (h₁ _ (show a₁ ≤ a + Real.log 2 by linarith))
  obtain ⟨E, hE, he, hvol, havoid⟩ :=
    uncovered a d hd.1 S ((mul_le_mul_of_nonneg_right hS hd.1.le).trans hmd)
  refine ⟨E,hE,he,hvol,?_⟩
  intro t ht ρ hρ
  have hitt := he ht
  have hh := width_compare ha hitt hd
  have hz : rightInclusiveCount (height (t-d)) (bellottiAbscissa (height (t-d))) = 0 :=
    h₀ _ (by linarith [hitt.1, hd.2])
  have hr (z : ℂ) (h : z ∈ ActualZeroOrdinate.cutoff (height t)) :
      z.re ≤ 1 - Real.exp (2*d/3) * width (height t) := by
    by_contra! hx
    obtain ⟨hzero,hpos,hle⟩ := mem_cutoff.mp h
    have hgt : height (t-d) < z.im := by
      by_contra! hle'
      have hlt := (rightInclusiveCount_eq_zero_iff _ _).mp hz z
        (mem_cutoff.mpr ⟨hzero,hpos,hle'⟩)
      have hwidth := hh.1
      unfold width at hwidth hx
      linarith
    have hm : z ∈ S := Finset.mem_filter.mpr ⟨mem_cutoff.mpr
      ⟨hzero,hpos,hle.trans (height_mono.monotone hitt.2)⟩, by
        dsimp only [σ, U]
        linarith [hh.2]⟩
    have hlow : Real.exp (t-d) < Real.log z.im := by
      simpa [height] using Real.log_lt_log (Real.exp_pos _) hgt
    have hupper : Real.log z.im ≤ Real.exp t := by
      simpa [height] using Real.log_le_log hpos hle
    apply havoid t ht z hm
    exact ⟨by simpa using Real.log_lt_log (Real.exp_pos _) hlow,
      by simpa using Real.log_le_log ((Real.exp_pos _).trans hlow) hupper⟩
  have hrr := hr (reflect ρ) (reflect_mem hρ)
  rw [reflect_re] at hrr
  unfold gap
  rw [le_sub_comm, abs_le]
  constructor <;> linarith [hr ρ hρ]


theorem top_tendsto : Tendsto top atTop atTop := reflectedTopLog_tendsto_atTop

theorem loglog_small (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * Real.log (Real.log T) ≤ Real.log T := by
  filter_upwards [width_negligible (|C|+1) (by positivity),
    width_lim.eventually_le_const zero_lt_one, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hc hw hL
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1)
    (Real.log_nonneg hL)).trans (hc.trans (mul_le_of_le_one_right (by linarith) hw))

/-- Compare the deficit with the cutoff b. The exponent of the logarithmic
loss at the occupied gaps can be made arbitrarily small. -/
theorem rate_at_cutoff (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    {a k : ℝ} (ha : 0 < a) (hak : a < k) (hk : 2 < k) (hS : Slope a)
    (hU : NearEdge) (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, k * Real.log T ≤ p T * top (n T))
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ᶠ T : ℝ in atTop, 0 < b T) (hl : NegligibleLogs b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, (∀ ρ ∈ ActualZeroOrdinate.cutoff T, b T ≤ gap ρ) →
      rate o (n T) T (p T) ≤
        1/2 - Real.log T / (p T * top (n T)) - b T + δ*b T := by
  let d := (1/2 - 1/k)/2
  have hk0 : 0 < k := by linarith
  have hd : 0 < d := by
    have h : 1/k < 1/2 := (div_lt_iff₀ hk0).mpr (by linarith)
    unfold d
    linarith
  filter_upwards [localized_count ha hak hS hU hb hp hl hδ, hp, hs, hn.eventually_gt_atTop 0,
    (top_tendsto.comp hn).eventually_ge_atTop (Real.log 2 / d), hb.eventually_le_const hd,
    eventually_cost, hl (2/δ) (by positivity), eventually_gt_atTop (1:ℝ)]
    with T hc hbp hsp hn' ht hb' ⟨hN,hNL,_,hch⟩ hlog hT
  intro hmin
  have hL := Real.log_pos hT
  have htop := top_pos (n T)
  have hpos := (mul_pos hk0 hL).trans_le hsp
  have hpp := pos_of_mul_pos_left hpos htop.le
  have hdiv : Real.log T / (p T * top (n T)) ≤ 1/k := by
    rw [div_le_div_iff₀ hpos hk0]
    linarith
  have ht' := (div_le_iff₀ hd).mp ht
  change Real.log 2 ≤ top (n T) * d at ht'
  have hx : d ≤ 1/2 - Real.log T / (p T * top (n T)) - b T + δ*b T := by
    unfold d at *
    linarith [mul_pos hδ hbp]
  apply rate_of_counts (b := b T) (E := δ * (Real.log T * b T)) o hn' hpp hN
  · nlinarith [mul_le_mul_of_nonneg_right hx htop.le]
  · exact fun ρ hρ => hc _ hsp ρ hρ (hmin ρ hρ)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hlog
    have hx' := mul_le_mul_of_nonneg_right (show 2 * Real.log T ≤ p T * top (n T) by
      nlinarith) (mul_pos hδ hbp).le
    linarith [mul_div_cancel₀ (Real.log T) hpos.ne']

/-- Half of every block in log log height, with one improvement factor
independent of the block. Uses the two named edge inputs and near density. -/
theorem many_moment_bounds (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    {a k : ℝ} (ha : 0 < a) (hak : a < k) (hk : 2 < k) (hS : Slope a)
    (hU : NearEdge) (hv : BellottiKorobovVinogradovCount) (hw : BellottiBoundedEdgeCount)
    (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, k * Real.log T ≤ p T * top (n T)) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ a : ℝ in atTop,
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc a (a + Real.log 2) ∧
        Real.log 2 / 2 ≤ volume.real E ∧
        ∀ t ∈ E, let T := height t
                 rate o (n T) T (p T) ≤
                   1/2 - Real.log T / (p T * top (n T)) - c * width T := by
  obtain ⟨c,hc,he⟩ := many_edges hv hw
  have hc0 : 0 < c := by linarith
  let b := fun T => c * width T
  have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using width_lim.const_mul c
  have hp : ∀ᶠ T in atTop, 0 < b T := width_pos.mono (fun _ h => mul_pos hc0 h)
  have hl : NegligibleLogs b := by
    intro C hC
    filter_upwards [width_negligible C hC, width_pos, eventually_gt_atTop (1:ℝ)] with T ht h hT
    exact ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.le hc.le)
      (Real.log_pos hT).le)
  let δ := (c - 1) / 2 / c
  have hd : 0 < δ := div_pos (by linarith) hc0
  have hdc : δ*c = (c-1)/2 := div_mul_cancel₀ _ hc0.ne'
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (height_top.eventually
    (rate_at_cutoff o n p ha hak hk hS hU hn hs hb hp hl hd))
  refine ⟨(c+1)/2, by linarith, ?_⟩
  filter_upwards [he, eventually_ge_atTop t₀] with a ⟨E,hm,he',hvol,hE⟩ ha'
  refine ⟨E,hm,he',hvol,?_⟩
  intro t ht
  refine (h₀ t (ha'.trans (he' ht).1) (hE t ht)).trans_eq ?_
  dsimp [b]
  linear_combination width (height t) * hdc


/-- The factor one half in the cell bound alone beats any fixed multiple
of the width when the prime mesh grows slowly enough. No edge or density
input from outside the development is needed. -/
theorem slow_schedule (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, 3 * Real.log T ≤ p T * top (n T))
    (hw : Tendsto (fun T => top (n T) * width T) atTop (𝓝 0))
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ T : ℝ in atTop, rate o (n T) T (p T) ≤
      1/2 - Real.log T / (p T * top (n T)) - C * width T := by
  have h₁ := Real.log_pos (show (1:ℝ) < 4/3 by norm_num)
  have h₂ := Real.log_pos (show (1:ℝ) < 6/5 by norm_num)
  filter_upwards [moving_saving o, hn.eventually_gt_atTop 0, hs, width_negligible 2
    (by norm_num), (top_tendsto.comp hn).eventually_ge_atTop (6 * Real.log 6),
    hw.eventually_le_const h₁, hw.eventually_le_const (div_pos h₂ hC),
    eventually_gt_atTop (1:ℝ)] with T hm hn' hsp hcost ht hw₁ hw₂ hT
  have hL := Real.log_pos hT
  have ht' := top_pos (n T)
  have hpos : 0 < p T * top (n T) := by linarith
  have hp := pos_of_mul_pos_left hpos ht'.le
  change 6 * Real.log 6 ≤ top (n T) at ht
  have hlog : 6 * Real.log (Real.log T) ≤ p T * Real.log (4/3) := by
    apply (mul_le_mul_iff_left₀ ht').mp
    nlinarith [mul_le_mul_of_nonneg_right hcost ht'.le,
      mul_le_mul_of_nonneg_left hw₁ hL.le, mul_le_mul_of_nonneg_right hsp h₁.le]
  have hx : Real.log T / p T ≤ top (n T) / 3 := (div_le_iff₀ hp).mpr (by linarith)
  refine (hm _ hn' _ hp hsp hlog (by linarith)).trans ?_
  rw [div_le_iff₀ ht']
  have hb := (le_div_iff₀ hC).mp hw₂
  have hh : Real.log T / (p T * top (n T)) * top (n T) = Real.log T / p T := by
    field_simp
  linarith

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
