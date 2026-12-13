import RiemannResearch.Analysis.RunEdgeQuadraticWindow
import RiemannResearch.Analysis.RunEdgeSecant
import RiemannResearch.Analysis.RunPrimeEdge
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The outer tail left by the Ingham estimate

Parameterize the logarithmic tilt by the width of its controlled strip.
The discarded exterior alone gives a cofinal criterion. An occurrence
beyond the larger forced strip violates the budget at every large height.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- The uncontracted rate meets the quadratic exponent at the endpoint u. -/
def outerSlope (u : ℝ) := (1 + edgeRate u) / u

theorem outerSlope_spec {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < outerSlope u ∧ outerSlope u * u = 1 + edgeRate u ∧
    1 ≤ outerSlope u * u ∧ outerSlope u * u ≤ 2 := by
  have hu0 := hu.1
  have hd : 0 < 3/2-u := by linarith [hu.2]
  have hr : 0 ≤ edgeRate u := by unfold edgeRate; positivity
  have hr' : edgeRate u ≤ 1 :=
    (div_le_iff₀ hd).mpr (by linarith [hu.2])
  have he : outerSlope u * u = 1 + edgeRate u := div_mul_cancel₀ _ hu0.ne'
  exact ⟨div_pos (by linarith) hu0,he,by linarith,by linarith⟩

theorem eventually_outerSlope_inner :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Ioc (0 : ℝ) (1 / 2),
      let y := Real.log (Ncount 0 T)
      let b := outerSlope u*y
      edgePartition .decreasing (rows T) T b ≤ exceptionalPartition T u b +
        (Ncount 0 T : ℝ)^2 * Real.exp (-(y/(4*(lastLog (rows T)+1)))) := by
  filter_upwards [eventually_edgePartition_localized, eventually_edge_log_count]
    with T h hc u hu
  obtain ⟨hk,he,h1,_⟩ := outerSlope_spec hu
  let y := Real.log (Ncount 0 T)
  let H := lastLog (rows T)
  have hy : 0 < y := Real.log_pos hc.1
  have hcap : outerSlope u*y*H*u ≤ ((1+edgeRate u)*(H+1)-1/2)*y := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right h1 hy.le,hy]
  have hbound := h u ⟨hu.1.le,hu.2⟩ (outerSlope u*y) (mul_pos hk hy).le hcap
  exact (sub_le_iff_le_add'.mp hbound)

/-- An individual persistent occurrence forces a strict violation. The
quantifier over cuts is uniform and does not require the cuts to shrink. -/
theorem eventually_exceptionalPartition_violation {k : ℝ} (hk : 0 < k)
    (hd : 2/k < PrimeRuns.primeTailExponent) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≤ 2/k →
      (Ncount 0 T : ℝ)^2 < exceptionalPartition T u (k * Real.log (Ncount 0 T)) := by
  rw [PrimeRuns.primeTailExponent_eq] at hd
  have ha : ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, 2/k < |ρ.re-1/2| := by
    by_contra! h
    apply hd.not_ge
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨H,ρ,hρ,rfl⟩)
    · positivity
    · exact h H ρ hρ
  obtain ⟨H,ρ,hρ,hr⟩ := ha
  obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
  have hv := (passageDisplacement_tendsto .decreasing ρ hγ).comp cubic_schedule_limits.rows_atTop
  filter_upwards [eventually_ge_atTop H, eventually_edge_log_count,
    hv.eventually_const_lt hr] with T hT hc hvT u hu
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans hT⟩
  apply lt_of_lt_of_le _ (exceptionalPartition_anchor hρT (hu.trans_lt hr))
  have hN := zero_lt_one.trans hc.1
  have he : (Ncount 0 T : ℝ)^2 = Real.exp (2*Real.log (Ncount 0 T)) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN]
  rw [he]
  apply Real.exp_lt_exp.mpr
  change 2/k < passageDisplacement .decreasing (rows T) ρ at hvT
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hk).mp hvT) (Real.log_pos hc.1)]

/-- Only a coinitial set of fixed exterior widths is needed. The heights
for the quadratic test may depend on the width. -/
theorem cofinal_outerSlope_iff_RH :
    (∀ η : ℝ, 0 < η → ∃ u ∈ Ioc (0 : ℝ) (1 / 2), u < η ∧ ∃ᶠ T : ℝ in atTop,
      exceptionalPartition T u (outerSlope u * Real.log (Ncount 0 T)) ≤
        (Ncount 0 T : ℝ)^2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply PrimeRuns.primeTailExponent_zero_iff_RH.mp
    have hn : 0 ≤ PrimeRuns.primeTailExponent := by
      rw [PrimeRuns.primeTailExponent_eq]
      exact maximalDisplacement_nonneg
    apply le_antisymm _ hn
    by_contra! hd
    obtain ⟨u,hu,hsmall,hfreq⟩ := h (PrimeRuns.primeTailExponent/2) (by positivity)
    obtain ⟨hk,_,h1,h2⟩ := outerSlope_spec hu
    have hle : u ≤ 2/outerSlope u := (le_div_iff₀ hk).mpr (by linarith)
    have hlt : 2/outerSlope u < PrimeRuns.primeTailExponent := by
      apply lt_of_le_of_lt (b := 2*u) _ (by linarith)
      exact (div_le_iff₀ hk).mpr (by linarith)
    obtain ⟨T,hT,hbad⟩ := (hfreq.and_eventually
      (eventually_exceptionalPartition_violation hk hlt)).exists
    exact (hbad u hle).not_ge hT
  · intro hr η hη
    let u := min (η/2) (1/2)
    have hu : 0 < u := lt_min (by positivity) (by norm_num)
    refine ⟨u,⟨hu,min_le_right _ _⟩,(min_le_left _ _).trans_lt (by linarith),?_⟩
    apply Eventually.frequently
    filter_upwards with T
    have hno (i : Copies T) : ¬ u < |i.1.1.re - 1/2| := not_lt.mpr
      (((displacement_le_maximal i.1.2).trans_eq
        (maximalDisplacement_eq_zero_iff_RH.mpr hr)).trans hu.le)
    simp only [exceptionalPartition,hno,if_false,Finset.sum_const_zero]
    exact sq_nonneg _

/-- The zero-to-b secant is floored, so a survivor is unnecessary.
At a surviving level the same estimate holds for the raw log ratio. -/
theorem eventually_edgeSecant_quadratic_window :
    ∀ᶠ T : ℝ in atTop, ∀ b s : ℝ, 0 < b →
      s ≤ passageEdgeThreshold (rows T) 0 →
      b ≤ (4 + 3 / lastLog (rows T)) * Real.log (Ncount 0 T) →
      b * edgeSecant .decreasing (rows T) T 0 b s ≤
        Real.log (Ncount 0 T) - Real.log (Ncount 0 T) / (4*(lastLog (rows T)+1)) := by
  filter_upwards [eventually_edgePartition_quadratic_window, eventually_edge_log_count,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hw hc hn b s hb hs hcap
  have hN := zero_lt_one.trans hc.1
  have hn' : 0 < Ncount 0 T := by exact_mod_cast hN
  have hZ := hN.trans_le (count_le_edgePartition .decreasing (rows T) T hb.le)
  have hlog := Real.log_le_log hZ (hw b hb.le hcap)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  have hz : edgePartition .decreasing (rows T) T 0 = (Ncount 0 T : ℝ) := by
    rw [edgePartition]
    simp only [zero_mul,Real.exp_zero,edge_copy_sum_one]
  rw [edgeSecant_eq _ hn hn' hs,hz,sub_zero,mul_div_cancel₀ _ hb.ne']
  norm_num at hlog
  linarith only [hlog]

#print axioms eventually_outerSlope_inner
#print axioms eventually_exceptionalPartition_violation
#print axioms cofinal_outerSlope_iff_RH
#print axioms eventually_edgeSecant_quadratic_window

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
