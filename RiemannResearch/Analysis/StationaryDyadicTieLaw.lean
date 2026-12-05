/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CoarseDyadicAnchorLoss
import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Stationary limits from actual dyadic occurrence anchors

In each physical block choose a label uniformly, record the absolute
unfolded gap capped at one, and retain a separate exact tie mark.
The two-sided sequence is indexed relative to the anchor. Negative absolute
indices are padded with rank zero. The actual sequence continues through the
end of each block. Compactness yields subsequential weak limits of the joint
laws and the boundary estimate for a uniform label makes every such limit
stationary under index shift. Neither the construction nor stationarity
assumes a limiting spacing law. Capping is used solely for compactness.

The projection to the exact tie mark is continuous in the marked space.
Its expectation survives passage to the limit even when small positive
gaps collapse to zero. Density one of simple critical zeros holds exactly
when every stationary subsequential limit has zero mean tie mark at its
origin. A positive mark can obstruct the desired conclusion even in a
stationary process. The first sine–Palm gap marginal is a separate
sufficient input. See Arias de Reyna and Rodgers, arXiv:2311.13441,
Theorem 2, for the distinction between height sampling and occurrence
sampling, and `UniformLabelLimits` for the shift argument.
-/

noncomputable section
open Filter Set Topology MeasureTheory Zeta23
open scoped BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.AnchoredPrimeStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate

theorem size_top : Tendsto size atTop atTop := by
  obtain ⟨c,_,hc,_,hb⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [hpow.eventually hb, hpow.eventually (eventually_ge_atTop ((m:ℝ)/c)),
    (Real.tendsto_log_atTop.comp hpow).eventually (eventually_ge_atTop 1)] with k hb hm hl
  have hpos : 0 ≤ c * (2:ℝ)^k := by positivity
  have he : DyadicZeroWasserstein.mass ((2:ℝ)^k) = (size k:ℝ) := by
    simp [DyadicZeroWasserstein.mass, size, pow_succ, mul_comm]
  have hm' : (m:ℝ) ≤ c*(2:ℝ)^k := by linarith [(div_le_iff₀ hc).mp hm]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [← he]
  exact hm'.trans ((le_mul_of_one_le_right hpos hl).trans hb.1)

abbrev Coord := Icc (0:ℝ) 1
abbrev View := ℤ → Coord × Coord

local instance : MetricSpace View := TopologicalSpace.metrizableSpaceMetric View

def sample (u : ℕ → ℝ → ℝ) (k j : ℕ) : Coord × Coord :=
  (⟨min 1 |gapAt u k j|,le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩,
   ⟨mark j, Nat.cast_nonneg _, by exact_mod_cast mark_le_one j⟩)

def view (u : ℕ → ℝ → ℝ) (k j : ℕ) : View :=
  fun i => sample u k ((↑(start k+j):ℤ) + i).toNat

def shift (x : View) : View := fun i => x (i+1)

theorem continuous_shift : Continuous shift := continuous_pi fun _ => continuous_apply _

theorem shift_view (u : ℕ → ℝ → ℝ) (k j : ℕ) : shift (view u k j) = view u k (j+1) := by
  funext i
  unfold shift view
  have he : (↑(start k+j):ℤ) + (i+1) = (↑(start k+(j+1)):ℤ) + i := by omega
  rw [he]

def rooted (u : ℕ → ℝ → ℝ) (k : ℕ) : ProbabilityMeasure View :=
  UniformLabels.law (size k) (view u k)

def Stationary (μ : ProbabilityMeasure View) := μ.map continuous_shift.measurable.aemeasurable = μ

def LimitOf (u : ℕ → ℝ → ℝ) (μ : ProbabilityMeasure View) :=
  ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (fun n => rooted u (φ n)) atTop (𝓝 μ)

theorem limit_stationary {u : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure View} (h : LimitOf u μ) :
    Stationary μ := by
  obtain ⟨φ,hφ,hlim⟩ := h
  have hnext := UniformLabels.next (fun n => view u (φ n)) (size_top.comp hφ) hlim
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_shift
  simp only [rooted, UniformLabels.map_law _ _ continuous_shift.measurable, shift_view] at hmap
  exact tendsto_nhds_unique hmap hnext

theorem stationary_limit_exists (u : ℕ → ℝ → ℝ) :
    ∃ μ, LimitOf u μ ∧ Stationary μ := by
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (rooted u)
  have h : LimitOf u μ := ⟨φ,hφ.tendsto_atTop,hlim⟩
  exact ⟨μ,h,limit_stationary h⟩

def origin : View →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun x : View => ((x 0).2 : ℝ), by fun_prop⟩ : C(View,ℝ)) 1 (by
      intro x y
      change |((x 0).2:ℝ) - ((y 0).2:ℝ)| ≤ 1
      rw [abs_le]
      have hx := (x 0).2.property
      have hy := (y 0).2.property
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])

def tieMean (μ : ProbabilityMeasure View) := ∫ x, origin x ∂μ

theorem tieMean_rooted (u : ℕ → ℝ → ℝ) {k : ℕ} (hk : 0 < size k) :
    tieMean (rooted u k) = (ties k : ℝ) / size k := by
  unfold tieMean rooted
  rw [UniformLabels.integral_law _ hk _ _ origin.continuous.measurable]
  have h (j : ℕ) : origin (view u k j) = (mark (start k+j):ℝ) := by
    change (mark ((↑(start k+j):ℤ) + 0).toNat:ℝ) = _
    rw [add_zero, Int.toNat_natCast]
  simp only [h, ties, block, Nat.cast_sum]

theorem limit_tieMean {u : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure View} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun n => rooted u (φ n)) atTop (𝓝 μ)) :
    Tendsto (fun n => (ties (φ n) : ℝ) / size (φ n)) atTop (𝓝 (tieMean μ)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hlim origin
  apply h.congr'
  filter_upwards [(size_top.comp hφ).eventually_gt_atTop 0] with n hn
  exact tieMean_rooted u hn

theorem stationary_obstruction (u : ℕ → ℝ → ℝ) (h : ¬CoarseTieBudget) :
    ∃ μ, LimitOf u μ ∧ Stationary μ ∧ 0 < tieMean μ := by
  classical
  unfold CoarseTieBudget at h
  push Not at h
  obtain ⟨ε,he,hbad⟩ := h
  have freq : ∀ n : ℕ, ∃ k ≥ n, ε * (size k:ℝ) < ties k := frequently_atTop.mp hbad
  choose f hf hb using freq
  have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨μ,ψ,hψ,hw⟩ := CompactSpace.tendsto_subseq (fun n => rooted u (f n))
  have ht : Tendsto (fun n => f (ψ n)) atTop atTop := hf'.comp hψ.tendsto_atTop
  have hlimit : LimitOf u μ := ⟨_,ht,hw⟩
  refine ⟨μ,hlimit,limit_stationary hlimit,he.trans_le ?_⟩
  apply ge_of_tendsto (limit_tieMean ht hw)
  filter_upwards [(size_top.comp ht).eventually_gt_atTop 0] with j hj
  apply (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr
  exact (hb (ψ j)).le

def ZeroStationaryMark (u : ℕ → ℝ → ℝ) :=
  ∀ μ, LimitOf u μ → Stationary μ → tieMean μ = 0

theorem zero_stationary_iff_ties (u : ℕ → ℝ → ℝ) : ZeroStationaryMark u ↔ CoarseTieBudget := by
  constructor
  · intro h
    by_contra! hf
    obtain ⟨μ,hl,hs,hm⟩ := stationary_obstruction u hf
    exact hm.ne' (h μ hl hs)
  · intro h μ hl _
    obtain ⟨φ,hφ,hw⟩ := hl
    have ht := limit_tieMean hφ hw
    have hz : Tendsto (fun k => (ties k:ℝ) / size k) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      constructor
      · intro a ha
        exact Eventually.of_forall (fun k => ha.trans_le (by positivity))
      · intro b hb
        filter_upwards [h (b/2) (half_pos hb),size_top.eventually_gt_atTop 0] with k hk hn
        exact ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hk).trans_lt (half_lt_self hb)
    exact tendsto_nhds_unique ht (hz.comp hφ)

/-- Unconditional bound on every stationary subsequential mean, inherited
from the independently proved dyadic Montgomery–Taylor proportion. -/
theorem stationary_mean_bound {u : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure View}
    (hl : LimitOf u μ) : 0 ≤ tieMean μ ∧ tieMean μ ≤ 1 - ThmD.HD 1 := by
  obtain ⟨φ,hφ,hlim⟩ := hl
  have hh := limit_tieMean hφ hlim
  constructor
  · exact ge_of_tendsto hh (Eventually.of_forall fun n => by positivity)
  · apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto hh
    filter_upwards [hφ.eventually (eventual_dyadic_bound he),
      (size_top.comp hφ).eventually_gt_atTop 0] with k hk hp
    exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr hk

theorem zero_stationary_of_sine_anchor {u : ℕ → ℝ → ℝ} {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : AriasRodgersSpacing.SinePalmForwardLaw P)
    (hw : Tendsto (anchorLaw u) atTop (𝓝 (ThreePrimeFirstGap.firstPalmLaw P).toFiniteMeasure)) :
    ZeroStationaryMark u := by
  apply (zero_stationary_iff_ties u).mpr
  apply coarse_probe_iff_ties.mp
  apply coarse_probe_of_anchored_law hw
  have hsub : ({0} : Set ℝ) ⊆ Set.Iic (0:ℝ) := by simp
  exact measure_mono_null hsub (AriasRodgersSpacing.firstPalmLaw_Iic_zero hp)

theorem stationary_criterion (u : ℕ → ℝ → ℝ) :
    ZeroStationaryMark u ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  (zero_stationary_iff_ties u).trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

theorem stationary_criterion_band (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    ZeroStationaryMark u ↔
      Tendsto (fun T : ℝ => (bandTies T (g T):ℝ) / Ncount 0 T) atTop (𝓝 0) :=
  (zero_stationary_iff_ties u).trans (coarse_ties_iff_loss.trans (anchoredLoss_zero_iff_band g hg))

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.stationary_limit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_limit_exists

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.stationary_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_obstruction

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.stationary_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_criterion

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.stationary_criterion_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_criterion_band

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.stationary_mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_mean_bound

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.zero_stationary_of_sine_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_stationary_of_sine_anchor

end RiemannResearch.Analysis.AnchoredPrimeStopLoss
