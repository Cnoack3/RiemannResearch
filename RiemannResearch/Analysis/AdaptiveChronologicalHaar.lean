/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualPrimeChronologicalHaar
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Adaptive families of chronological Haar samples

Source: the marked start law and the chronological lag estimate. The uniform
flow argument treats a compact cube of choices, including infinite products.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactGaugeOrbitLaw

local instance adaptiveRankTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance adaptiveRankTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩

variable {ι : Type} [Countable ι]

/-- A uniform choice of a valid starting occurrence, with any family of offsets
selected after observing that occurrence. The bound on the offsets is a
hypothesis of the limit theorem. -/
def adaptiveRankLaw (T : ℝ) (lag : ℕ) (pick : ℕ → ι → ℕ) :
    ProbabilityMeasure (ℝ × (ι → PrimeTorus)) :=
  rankLaw (Ncount 0 T - lag) fun j =>
    (rankBeta T j, fun i => phasePoint (cutoffOrdinate T (j + pick j i)))

def markedDiagonal (ι : Type) [Countable ι] :
    ProbabilityMeasure (ℝ × (ι → PrimeTorus)) :=
  primeHaar.map (show Continuous (fun z : PrimeTorus => ((1/2:ℝ), fun _ : ι => z))
    from continuous_const.prodMk (continuous_pi fun _ => continuous_id)).measurable.aemeasurable

omit [Countable ι] in
/-- Compactness of the entire cube of relative positions gives a single
modulus for all simultaneous choices of points in the time interval. -/
private theorem adaptive_modulus (f : (ℝ × (ι → PrimeTorus)) →ᵇ ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PrimeTorus) (β g : ℝ) (u : ι → ℝ),
      0 ≤ g → (∀ i, u i ∈ Set.Icc 0 g) →
      ‖f (β, fun i => z * phasePoint (u i)) - f (1/2, fun _ => z)‖ ≤
        ε + C * (|β-1/2| + g) := by
  let X := PrimeTorus × (ι → Set.Icc (0:ℝ) 1)
  let H : C((ℝ × ℝ) × X, ℂ) :=
    ⟨fun x => f (x.1.1 + 1/2, fun i => x.2.1 * phasePoint (x.1.2 * (x.2.2 i).val)) -
      f (1/2, fun _ => x.2.1), by
        refine Continuous.sub (f.continuous.comp (Continuous.prodMk ?_ (continuous_pi ?_)))
          (f.continuous.comp (continuous_const.prodMk (continuous_pi fun _ => continuous_snd.fst)))
        · exact continuous_fst.fst.add continuous_const
        · intro i
          exact continuous_snd.fst.mul (continuous_phasePoint.comp (continuous_fst.snd.mul
            (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd))))⟩
  have h0 : H.curry 0 = 0 := by ext z; simp [H]
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp
    (H.curry.continuous.continuousAt (x := (0 : ℝ × ℝ)))) ε he
  let C := 2 * ‖f‖ / δ
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro z β g u hg hu
  by_cases h : |β-1/2| + g < δ
  · have hr (i : ι) : u i / g ∈ Set.Icc (0:ℝ) 1 := by
      rcases hg.eq_or_lt with h|h
      · simp [← h]
      exact ⟨div_nonneg (hu i).1 hg, (div_le_one h).mpr (hu i).2⟩
    let r : ι → Set.Icc (0:ℝ) 1 := fun i => ⟨_,hr i⟩
    have hr' (i : ι) : g * (r i).val = u i := by
      rcases hg.eq_or_lt with h|h
      · rw [← h, zero_mul]
        exact le_antisymm (hu i).1 ((hu i).2.trans h.symm.le)
      exact mul_div_cancel₀ _ h.ne'
    have hv := hd (show dist (β-1/2,g) 0 < δ by
      simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_nonneg hg]
      exact max_lt (by linarith) (by linarith [abs_nonneg (β-1/2)]))
    rw [h0,dist_zero_right] at hv
    have hz := (H.curry (β-1/2,g)).norm_coe_le_norm (z,r)
    change ‖f (β-1/2+1/2, fun i => z * phasePoint (g * (r i).val)) - f (1/2, fun _ => z)‖ ≤ _ at hz
    simp only [sub_add_cancel,hr'] at hz
    exact (hz.trans hv.le).trans (le_add_of_nonneg_right (by positivity))
  · have hm := mul_le_mul_of_nonneg_left (le_of_not_gt h) hc
    have hd' : C * δ = 2 * ‖f‖ := div_mul_cancel₀ _ hδ.ne'
    exact ((norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _)
      (f.norm_coe_le_norm _))).trans (by linarith only [he,hd',hm])

/-- Simultaneous convergence for arbitrary countable families of adaptive
offsets. There is no continuity or measurability restriction on the choices. -/
theorem tendsto_adaptiveRankLaw (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0))
    (pick : ℝ → ℕ → ι → ℕ) (hp : ∀ T j i, pick T j i ≤ ell T) :
    Tendsto (fun T => adaptiveRankLaw T (ell T) (pick T)) atTop (𝓝 (markedDiagonal ι)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  let F : C(PrimeTorus × PrimeTorus, ℂ) :=
    ⟨fun x => f (1/2,fun _ => x.1),
      f.continuous.comp (continuous_const.prodMk (continuous_pi fun _ => continuous_fst))⟩
  let a (T : ℝ) (j : ℕ) :=
    f (rankBeta T j, fun i => phasePoint (cutoffOrdinate T (j + pick T j i)))
  let A (T : ℝ) :=
    (∑ j ∈ Finset.range (Ncount 0 T - ell T), a T j) / (Ncount 0 T : ℂ)
  have herr : Tendsto (fun T => A T - chronologicalPairAverage T (ell T) F)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨C,hc,hm⟩ := adaptive_modulus f (half_pos he)
    have hv := ((tendsto_displacementMoment 0).add (tendsto_lag_height_div_count ell h)).const_mul C
    simp only [zero_add,mul_zero] at hv
    filter_upwards [hv.eventually_lt_const (half_pos he), eventually_count_pos] with T hv' hn
    let m := Ncount 0 T - ell T
    let γ := cutoffOrdinate T
    let g := fun j => γ (j + ell T) - γ j
    let b := fun j => f (1/2, fun _ => phasePoint (γ j))
    have hg (j : ℕ) : 0 ≤ g j :=
      sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_add_right _ _))
    have hgap : (∑ j ∈ Finset.range m, g j) ≤ (ell T : ℝ) * T :=
      (OrdinateLagPhase.lag_gap_sum_le γ (cutoffOrdinate_monotone T) m (ell T)).trans
        (mul_le_mul_of_nonneg_left (by
          have hx := (cutoffOrdinate_bounds hn).1
          dsimp [γ]
          linarith only [cutoffOrdinate_le T (m + ell T),hx]) (Nat.cast_nonneg _))
    have hs : ‖∑ j ∈ Finset.range m, (a T j - b j)‖ ≤
        (Ncount 0 T : ℝ) * (ε/2) +
        C * ((∑ c : Copies T, copyDisplacement T c) + (ell T : ℝ) * T) := by
      apply (_root_.norm_sum_le _ _).trans
      calc
        _ ≤ ∑ j ∈ Finset.range m, (ε/2 + C * (|rankBeta T j - 1/2| + g j)) := by
          apply Finset.sum_le_sum
          intro j _
          have hx := hm (phasePoint (γ j)) (rankBeta T j) (g j)
            (fun i => γ (j + pick T j i) - γ j) (hg j) (fun i =>
              ⟨sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_add_right _ _)),
                sub_le_sub (cutoffOrdinate_monotone T (Nat.add_le_add_left (hp T j i) j)) le_rfl⟩)
          simp only [← phasePoint_add,add_sub_cancel] at hx
          exact hx
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib]
          exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
            (half_pos he).le) (mul_le_mul_of_nonneg_left
              (add_le_add (rank_displacement_sum T (ell T)) hgap) hc)
    have hnr : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
    rw [dist_zero_right]
    change ‖(∑ j ∈ Finset.range m, a T j) / (Ncount 0 T : ℂ) -
      (∑ j ∈ Finset.range m, b j) / (Ncount 0 T : ℂ)‖ < ε
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right hs hnr.le).trans_lt
    rw [add_div,mul_div_cancel_left₀ _ hnr.ne',mul_div_assoc,add_div]
    simp only [displacementMoment,pow_one] at hv'
    linarith only [hv']
  have hi := herr.add (tendsto_chronologicalPairAverage ell h F)
  simp only [sub_add_cancel, zero_add] at hi
  rw [diagonalHaar_integral] at hi
  have hv := validFraction_tendsto ell h
  have hz := hi.div ((Complex.continuous_ofReal.tendsto 1).comp hv) (by norm_num)
  simp only [Complex.ofReal_one, div_one] at hz
  unfold markedDiagonal
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (show Continuous (fun z : PrimeTorus => ((1/2:ℝ), fun _ : ι => z)) from
      continuous_const.prodMk (continuous_pi fun _ => continuous_id)).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  apply hz.congr'
  filter_upwards [valid_eventually ell hv, eventually_count_pos] with T hm hn
  unfold adaptiveRankLaw
  rw [integral_rankLaw hm]
  simp only [Pi.div_apply, Function.comp_apply, validFraction, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.real_smul, Complex.ofReal_inv]
  have hmc : ((Ncount 0 T - ell T : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnc : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let S := ∑ j ∈ Finset.range (Ncount 0 T - ell T), a T j
  change (S / (Ncount 0 T : ℂ)) / (((Ncount 0 T - ell T : ℕ) : ℂ) / (Ncount 0 T : ℂ)) =
    ((Ncount 0 T - ell T : ℕ) : ℂ)⁻¹ * S
  field_simp [hmc,hnc]

/-- Include a further independent sample from the full list. -/
theorem tendsto_adaptiveIndependentLaw (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0))
    (pick : ℝ → ℕ → ι → ℕ) (hp : ∀ T j i, pick T j i ≤ ell T) :
    Tendsto (fun T => (adaptiveRankLaw T (ell T) (pick T)).prod (empiricalProbability T))
      atTop (𝓝 ((markedDiagonal ι).prod primeHaar)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((tendsto_adaptiveRankLaw ell h pick hp).prodMk_nhds tendsto_primeHaar)

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_adaptiveRankLaw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_adaptiveRankLaw

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_adaptiveIndependentLaw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_adaptiveIndependentLaw

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
