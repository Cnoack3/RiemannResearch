import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunEdgeCoshBudget
import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.RunEdgePrefactorSecant
import RiemannResearch.Analysis.RunEdgeQuantitative
import RiemannResearch.Analysis.RunEdgeRate
import RiemannResearch.Analysis.RunEdgeSecant
import RiemannResearch.Analysis.RunPrimeEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper-tilt control and cofinal marked secants

The cost of a finite secant is bounded by log N divided by the upper
tilt alone, for any nonnegative lower tilt. The remainder identity keeps
both entropy terms. One common survivor suffices, and the cofinal strip
test allows the levels and both tilts to be chosen after the height.
No Airy or Selberg hypothesis is used in the equivalence.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Exact pressure decomposition. For 0 ≤ a < b both remainders
on the right are nonnegative. -/
theorem edgeSecant_pressure_identity (order : RowOrder) {n : ℕ} {T a b s : ℝ}
    (hn : 0 < n) (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0)
    (ha : 0 ≤ a) (hab : a < b) :
    b * edgeSecant order n T a b s =
      Real.log (edgePartition order n T b) - Real.log (Ncount 0 T) +
      edgeEntropySlack order n T a / edgePartition order n T a +
      a * (edgeSecant order n T a b s - edgeTiltMean order n T a) := by
  have hdiff : (b-a) * edgeSecant order n T a b s =
      Real.log (edgePartition order n T b) - Real.log (edgePartition order n T a) := by
    rw [edgeSecant_eq order hn hN hs, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  linarith only [hdiff, edgeTiltMean_entropy order n hN ha]

theorem edgeSecant_pressure_le (order : RowOrder) {n : ℕ} {T a b s : ℝ}
    (hn : 0 < n) (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0)
    (ha : 0 ≤ a) (hab : a < b) :
    Real.log (edgePartition order n T b) - Real.log (Ncount 0 T) ≤
      b * edgeSecant order n T a b s := by
  rw [edgeSecant_pressure_identity order hn hN hs ha hab]
  have hz := (Nat.cast_nonneg (α := ℝ) (Ncount 0 T)).trans (count_le_edgePartition order n T ha)
  exact (le_add_of_nonneg_right (div_nonneg (edgeEntropySlack_nonneg order n hN ha) hz)).trans
    (le_add_of_nonneg_right (mul_nonneg ha
      (sub_nonneg.mpr (edgeSecant_bounds order hn hN hs hab).1)))

/-- The upper endpoint pays the whole entropy cost. There is no
inverse-spacing loss and the lower endpoint can be zero. -/
theorem edgeSecant_upper_error (order : RowOrder) {n : ℕ} {T a b s : ℝ}
    (hn : 0 < n) (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0)
    (ha : 0 ≤ a) (hab : a < b) :
    0 ≤ edgeTiltMean order n T b - edgeSecant order n T a b s ∧
    edgeTiltMean order n T b - edgeSecant order n T a b s ≤ Real.log (Ncount 0 T) / b := by
  have hb := ha.trans_lt hab
  refine ⟨sub_nonneg.mpr (edgeSecant_bounds order hn hN hs hab).2, (le_div_iff₀ hb).mpr ?_⟩
  linarith only [edgeSecant_pressure_le order hn hN hs ha hab,
    (edgeTiltMean_logPartition_bounds order n hN hb.le).1]

/-- The upper tilt alone may be superlogarithmic. -/
theorem edgeSecant_upper_prime_limit (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {a s : ℝ → ℝ}
    (ha : ∀ᶠ T : ℝ in atTop, 0 ≤ a T ∧ a T < u T * Real.log (Ncount 0 T))
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => edgeSecant order (n T) T (a T) (u T * Real.log (Ncount 0 T)) (s T))
      atTop (𝓝 PrimeRuns.primeTailExponent) := by
  rw [PrimeRuns.primeTailExponent_eq]
  have hm := edgeTiltMean_maximal order hn hu
  have hl := hm.sub (hu.const_div_atTop (1:ℝ))
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hm
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, ha, hs,
      hu.eventually_gt_atTop 0] with T hi hN h hcap hU
    have hb := h.1.trans_lt h.2
    have hlog : Real.log (Ncount 0 T) ≠ 0 := right_ne_zero_of_mul hb.ne'
    have he := (edgeSecant_upper_error order hi hN hcap h.1 h.2).2
    rw [show Real.log (Ncount 0 T) / (u T * Real.log (Ncount 0 T)) = 1 / u T by
      field_simp] at he
    linarith only [he]
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, ha, hs]
      with T hi hN h hcap
    exact (edgeSecant_bounds order hi hN hcap h.2).2

/-- Strict one-sided mass at the lower neighbor suffices. This uses
neither a reference distribution nor a relative error hypothesis. -/
theorem markedEdgeCDF_pos_of_lower_neighbor {T s δ : ℝ} (hn : 0 < rows T)
    (h : strictTail T δ / (Ncount 0 T : ℝ) <
      occurrenceCDF T (s - coshFieldBudget (rows T) δ)) :
    0 < markedEdgeCDF T s := by
  have hl := (markedEdgeCDF_sandwich (markedOriginScore_close_cosh (δ := δ) hn) s).1
  linarith only [h,hl]

/-- A raw secant limit from one lower ordinary reading at each height.
Neither endpoint of the tilt interval needs an Airy approximation. -/
theorem rawEdgeSecant_upper_prime_limit {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {a s δ : ℝ → ℝ}
    (ha : ∀ᶠ T : ℝ in atTop, 0 ≤ a T ∧ a T < u T * Real.log (Ncount 0 T))
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hb : ∀ᶠ T : ℝ in atTop, strictTail T (δ T) / (Ncount 0 T : ℝ) <
      occurrenceCDF T (s T - coshFieldBudget (rows T) (δ T))) :
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T
      (a T) (u T * Real.log (Ncount 0 T)) (s T)) atTop (𝓝 PrimeRuns.primeTailExponent) := by
  apply (edgeSecant_upper_prime_limit .decreasing cubic_schedule_limits.rows_atTop hu ha hs).congr'
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, hs, hb] with T hn hN hcap h
  exact (rawEdgeSecant_eq_edgeSecant hn hN hcap (markedEdgeCDF_pos_of_lower_neighbor hn h) _ _).symm

/-- Existence, at this height, of a nonempty event and a one-sided
secant estimate. The width κ controls log N / b. -/
def HasSmallEdgeSecant (T κ c : ℝ) : Prop :=
  ∃ a b s : ℝ, 0 ≤ a ∧ a < b ∧ Real.log (Ncount 0 T) ≤ κ * b ∧
    s ≤ passageEdgeThreshold (rows T) 0 ∧ 0 < markedEdgeCDF T s ∧
    rawEdgeSecant .decreasing (rows T) T a b s ≤ c

theorem HasSmallEdgeSecant.displacement_le {T κ c : ℝ}
    (h : HasSmallEdgeSecant T κ c) (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    passageDisplacement .decreasing (rows T) ρ ≤ κ + c := by
  obtain ⟨a,b,s,ha,hab,hk,hs,hp,hc⟩ := h
  rw [rawEdgeSecant_eq_edgeSecant hn hN hs hp] at hc
  have hb := ha.trans_lt hab
  have hlog := Real.log_le_log (Real.exp_pos _)
    (edgePartition_ge_weight .decreasing (rows T) b hρ)
  rw [Real.log_exp] at hlog
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [hlog,hk,edgeSecant_pressure_le .decreasing hn hN hs ha hab,
    mul_le_mul_of_nonneg_left hc hb.le]

/-- A single fixed tolerance and logarithmic slope yield a quantitative
zero strip. Only cofinally many heights are tested. -/
theorem primeTailExponent_le_of_cofinal_secants {κ c : ℝ} (hkc : 0 ≤ κ+c)
    (h : ∃ᶠ T : ℝ in atTop, HasSmallEdgeSecant T κ c) :
    PrimeRuns.primeTailExponent ≤ κ + c := by
  rw [PrimeRuns.primeTailExponent_eq]
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl | ⟨H,ρ,hρ,rfl⟩)
  · exact hkc
  obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
  by_contra! hd
  have hn := cubic_schedule_limits.rows_atTop
  have hl := (passageDisplacement_tendsto .decreasing ρ hγ).comp hn
  obtain ⟨T,ht,hi,hN,hT,hdT⟩ := (h.and_eventually
    ((hn.eventually_gt_atTop 0).and (eventually_count_pos.and
      ((eventually_ge_atTop H).and (hl.eventually_const_lt hd))))).exists
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans hT⟩
  exact hdT.not_ge (ht.displacement_le hi hN hρT)

/-- No convergence assumption, prescribed common level or positive share
of surviving occurrences is required in this formulation. -/
theorem cofinal_raw_secants_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop, HasSmallEdgeSecant T ε ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply PrimeRuns.primeTailExponent_zero_iff_RH.mp
    have hn : 0 ≤ PrimeRuns.primeTailExponent := by
      rw [PrimeRuns.primeTailExponent_eq]
      exact maximalDisplacement_nonneg
    apply le_antisymm _ hn
    by_contra! hpos
    have hε : 0 < PrimeRuns.primeTailExponent / 3 := by positivity
    have hle := primeTailExponent_le_of_cofinal_secants (by positivity) (h _ hε)
    linarith only [hpos,hle]
  · intro hr ε hε
    apply Eventually.frequently
    filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
      eventually_count_pos] with T hn hN
    let b := Real.log (Ncount 0 T) / ε + 1
    let s := passageEdgeThreshold (rows T) 0
    have h1 : (1 : ℝ) ≤ Ncount 0 T := by exact_mod_cast (show 1 ≤ Ncount 0 T from hN)
    have hb : 0 < b := add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg h1) hε.le) one_pos
    have hk : Real.log (Ncount 0 T) ≤ ε * b := by
      rw [show ε * b = Real.log (Ncount 0 T) + ε by
        unfold b
        field_simp
        <;> ring]
      exact le_add_of_nonneg_right hε.le
    have hc (τ : ℝ) : tiltedOriginCDF .decreasing (rows T) T τ s = 1 :=
      tiltedOriginCDF_at_cap_of_RH .decreasing hn hN τ hr
    refine ⟨0,b,s,le_rfl,hb,hk,le_rfl,?_,?_⟩
    · rw [← tiltedOriginCDF_prefactor_eq hn hN (le_refl s) 0, hc, mul_one]
      have hN' : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
      exact div_pos (hN'.trans_le (count_le_edgePartition .decreasing (rows T) T le_rfl)) hN'
    · rw [rawEdgeSecant, hc, hc, sub_self, zero_div]
      exact hε.le

#print axioms edgeSecant_pressure_identity
#print axioms edgeSecant_upper_error
#print axioms rawEdgeSecant_upper_prime_limit
#print axioms primeTailExponent_le_of_cofinal_secants
#print axioms cofinal_raw_secants_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
