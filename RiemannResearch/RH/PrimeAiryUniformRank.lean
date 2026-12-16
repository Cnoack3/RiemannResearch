import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.WienerPassageEnvelope
import RiemannResearch.RH.PrimeAiryBrownianClock
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.RH.PrimeAiryDisplacement
import RiemannResearch.RH.PrimeAiryFiniteBounds
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAiryJointRank
import RiemannResearch.RH.PrimeAiryQuiet
import RiemannResearch.RH.PrimeAiryWienerReturn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two scalar readings suffice for a uniform zero-level grid criterion

A continuation of length seven times the original rank has total scale two.
The exact rational bounds below separate the scalar thresholds -2 and
-401/200. An eventual positive gap suffices for the direction from RH.
The opposite implication uses a growing-rank schedule and no scalar law.
For the external scalar top-line limit, see Dauvergne, Ortmann and Virág,
*The directed landscape*, arXiv:1812.00309, Theorem 2.1. It is not imported.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def reading (r : ℕ) (y : ℝ) := law.real {ω | chi r ω ≤ y}

/-- Exact slopes at the two block lengths. -/
theorem slope_zero {r l : ℕ} (hr : 0 < r) (hl : 0 < l) :
    slope r l 0 ^ 3 = ratio r l := by
  have hd : 0 < ratio r l := by unfold ratio; positivity
  have he : 0 < Real.sqrt (ratio r l) := by positivity
  simp only [slope, duration, offset, zero_div, mul_zero, add_zero, div_pow, sixth_cube hd.le]
  rw [div_eq_iff he.ne', pow_succ, Real.sq_sqrt hd.le]

theorem seven_calibration {r : ℕ} (hr : 0 < r) (ho : offset r 1 ≤ 1 / 8) :
    slope r (r + 7 * r) 0 = 2 ∧
    slope r (7 * r) 0 ≤ 383 / 200 ∧
    correction r (7 * r) (-1) ≤ 3 / 20 := by
  have he : ratio r (7 * r) = 7 := by
    unfold ratio
    push_cast
    field_simp
  have ht := slope_zero hr (show 0 < r + 7 * r by omega)
  rw [ratio_add hr, he] at ht
  have hl := slope_zero hr (show 0 < 7 * r by omega)
  rw [he] at hl
  refine ⟨?_,?_,?_⟩
  · let z := slope r (r + 7 * r) 0
    have hfac : (z - 2) * ((z + 1) ^ 2 + 3) = 0 := by
      change z ^ 3 = 1 + 7 at ht
      linarith only [ht]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by positivity))
  · by_contra! h
    have hl' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 383 / 200) h.le 3
    linarith
  · have hz : offset r (-1) = -offset r 1 := neg_div _ _
    have hd : 13 / 2 ≤ duration r (7 * r) (-1) := by
      rw [duration, hz, he]
      linarith
    have ha : 13 / 2 ≤ Real.sqrt 7 * Real.sqrt (duration r (7 * r) (-1)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
      linarith
    rw [correction, he, hz]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith

/-- At any mesh with maximum reward at most 1/100, two scalar readings
at nearby, distinctly separated thresholds give a lower bound. -/
theorem two_readings {s n r : ℕ} (hr : 0 < r) (ho : offset r 1 ≤ 1 / 8)
    (hb : barrier s n ≤ 1 / 100) :
    reading (8 * r) (-2) ≤ finiteCDF s n r +
      (1 - finiteCDF s n r) * reading (7 * r) (-(401 / 200)) := by
  have hl : 0 < 7 * r := by omega
  have he : ratio r (7 * r) = 7 := by unfold ratio; push_cast; field_simp
  obtain ⟨hw,hs,hc⟩ := seven_calibration hr ho
  have h := one_return_bound s n hr hl (by linarith)
    (a := 399 / 100) (by linarith)
  have ha : 0 < duration r (r + 7 * r) 0 := by
    simp only [duration, ratio_add hr, he, offset, zero_div, mul_zero]
    norm_num
  unfold whole at h
  rw [centered_cdf hr (by omega) 0 le_rfl ha, hw] at h
  have hv : 0 < slope r (7 * r) 0 := by
    unfold slope sixth
    rw [duration, he]
    simp only [offset, zero_div, mul_zero, add_zero]
    positivity
  have hp : 0 ≤ 1 - finiteCDF s n r := sub_nonneg.mpr measureReal_le_one
  refine le_trans ?_ (le_trans h (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)))
  · unfold reading
    rw [show 8 * r = r + 7 * r by omega]
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show correction r (r + 7 * r) 0 = 0 by simp [correction]]
    linarith
  · unfold reading
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans ((div_le_iff₀ hv).mpr (by linarith))

/-- The only calibration needed for the lower bound. No joint law,
continuity of the scalar CDF or tail asymptotics appear in the type. -/
def ScalarGap : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
    δ ≤ reading (8 * r) (-2) - reading (7 * r) (-(401 / 200))

theorem scalarGap_of_two_limits {M q : ℝ} (hg : q < M)
    (hm : Tendsto (fun r => reading r (-2)) atTop (𝓝 M))
    (hq : Tendsto (fun r => reading r (-(401 / 200))) atTop (𝓝 q)) :
    ScalarGap := by
  have h8 : Tendsto (fun r : ℕ => 8 * r) atTop atTop :=
    tendsto_atTop_mono (f := fun r => r) (fun r => by omega) tendsto_id
  have h7 : Tendsto (fun r : ℕ => 7 * r) atTop atTop :=
    tendsto_atTop_mono (f := fun r => r) (fun r => by omega) tendsto_id
  exact ⟨(M - q) / 2, by linarith,
    (((hm.comp h8).sub (hq.comp h7)).eventually
      (lt_mem_nhds (show (M - q) / 2 < M - q by linarith))).mono
        fun _ h => h.le⟩

/-- This condition imposes no relation between how fast the two parameters
grow. The price and the rank cutoff are common to all the chosen centers. -/
def UniformSurvival : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℕ, ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧
    ∀ᶠ n : ℕ in atTop, ∀ r ≥ R, δ ≤ finiteCDF s n r

theorem uniformSurvival_of_RH (hg : ScalarGap) (hRH : RiemannHypothesis) :
    UniformSurvival := by
  obtain ⟨δ,hd,hu⟩ := hg
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((hu.and (eventually_gt_atTop 0)).and
      ((offset_limit 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
  refine ⟨δ,hd,R,?_⟩
  intro M
  obtain ⟨s,hm,hs,hq⟩ := quiet_iff_RH.mpr hRH M
  have hp := grid_pinned (signal_upper hs (by decide : 0 < 1)
    ((height_tail_iff_blocks hs).mp hq)) (A := fun x => x ^ 2) (by fun_prop)
  have hb : Tendsto (barrier s) atTop (𝓝 0) := by
    have he (n : ℕ) : grid s n (fun x => x ^ 2) = barrier s n := by
      have eq : score s n (fun x => x ^ 2) = fun i => height s i / Real.sqrt n := by
        funext i
        simp [score]
      rw [grid,barrier,eq]
    simpa only [he,zero_pow (by decide : 2 ≠ 0)] using hp
  refine ⟨s,hm,hs,?_⟩
  filter_upwards [hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))]
    with n hn r hr
  obtain ⟨⟨hu',hr'⟩,ho⟩ := hR r hr
  have ht := two_readings hr' ho.le hn.le
  have hf : 0 ≤ finiteCDF s n r := measureReal_nonneg
  have hq' : 0 ≤ reading (7 * r) (-(401 / 200)) := measureReal_nonneg
  linarith only [ht,hu',mul_nonneg hf hq']

/-- The direction that could prove RH requires no scalar input. -/
theorem survival_vanishes {s : ℕ} (hs : 3 ≤ s) (hg : 0 < Real.log (growth s))
    {ρ N : ℕ → ℕ} (hfit : Fits ρ N) :
    Tendsto (fun k => finiteCDF s (N k) (ρ k)) atTop (𝓝 0) := by
  let E (k : ℕ) : Set Stack := {ω | grid s (N k) (first (ρ k) ω) ≤ 0}
  have hm (k : ℕ) : MeasurableSet (E k) := grid_meas _ _ _
  let f (k : ℕ) := (E k).indicator (1 : Stack → ℝ)
  have ht : Tendsto (fun k => ∫ ω, f k ω ∂law) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun k => (measurable_one.indicator (hm k) : Measurable (f k)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact ae_of_all law fun ω => by by_cases hw : ω ∈ E k <;> simp [f,hw]
    · filter_upwards [joint_rank_limit] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [(hω ρ N hfit s hs).eventually (lt_mem_nhds hg)] with k hk
      have hne : ω ∉ E k := fun h =>
        hk.not_ge (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))
      simp [f,hne]
  have hi (k : ℕ) : (∫ ω, f k ω ∂law) = finiteCDF s (N k) (ρ k) :=
    integral_indicator_one (hm k)
  simpa only [hi,integral_zero] using ht

/-- A single diagonal suffices. Every price and the successful meshes may
depend on the center. Arbitrarily sparse sets of passing meshes are allowed. -/
theorem rh_of_recurring_survival {ρ N : ℕ → ℕ} (hfit : Fits ρ N)
    (h : ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ k in atTop, δ ≤ finiteCDF s (N k) (ρ k)) : RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  apply le_antisymm _ maximalDisplacement_nonneg
  by_contra! hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp (outer_limit.eventually (lt_mem_nhds hd))
  obtain ⟨s,hm,hs,δ,hδ,hf⟩ := h M
  have hg := pos_of_mul_pos_right (hM s hm) (Nat.cast_nonneg _)
  exact hf (((survival_vanishes hs hg hfit).eventually (gt_mem_nhds hδ)).mono
    fun _ hk => not_le.mpr hk)

theorem rh_of_uniformSurvival (h : UniformSurvival) : RiemannHypothesis := by
  obtain ⟨δ,hd,R,h⟩ := h
  apply rh_of_recurring_survival fits_square
  intro M
  obtain ⟨s,hm,hs,hn⟩ := h M
  refine ⟨s,hm,hs,δ,hd,Eventually.frequently ?_⟩
  filter_upwards [fits_square.2.1.eventually hn, eventually_ge_atTop R] with k hk hk'
  exact hk k hk'

theorem uniformSurvival_iff_RH (hg : ScalarGap) :
    UniformSurvival ↔ RiemannHypothesis :=
  ⟨rh_of_uniformSurvival,uniformSurvival_of_RH hg⟩

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.two_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_readings
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.scalarGap_of_two_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarGap_of_two_limits
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.uniformSurvival_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformSurvival_of_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.survival_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms survival_vanishes
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.rh_of_recurring_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_recurring_survival
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.rh_of_uniformSurvival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_uniformSurvival
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.uniformSurvival_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformSurvival_iff_RH

end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
