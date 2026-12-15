import RiemannResearch.Analysis.MontgomeryShrinkingQuintic
import RiemannResearch.Analysis.MontgomeryPrimeQuinticContrast
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Why the signed shell inequality is a fixed-width problem

At every finite height the positive differences have a gap at zero.
Choose the test below the first difference. The arithmetic term survives
at fifth order. A uniform relative error all the way to zero would
therefore give a false strengthening, regardless of the rank cutoff.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter Zeta23 MontgomeryPositiveGap ActualZeroOrdinate
open scoped Topology

private theorem positive_floor (s : Finset ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ s, 0 < x → a ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases hb : 0 < b
    · refine ⟨min a b,lt_min ha hb,?_⟩
      intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (h x hx hx')
    refine ⟨a,ha,?_⟩
    intro x hx hx'
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hb hx').elim
    exact h x hx hx'

theorem finite_positive_gap_floor (T : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : ℝ, u < a → positiveGapMass T u = 0 := by
  classical
  let d (ij : Copies T × Copies T) :=
    Real.log T / (2*Real.pi) * (copyOrdinate T ij.2 - copyOrdinate T ij.1)
  obtain ⟨a,ha,h⟩ := positive_floor (Finset.univ.image d)
  refine ⟨a,ha,?_⟩
  intro u hu
  unfold positiveGapMass
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hn : ¬ (0 < d (i,j) ∧ d (i,j) ≤ u) := by
    rintro ⟨hp,hle⟩
    exact (hu.not_ge ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))) hp).trans hle))
  exact if_neg hn

theorem shellShortfall_below_first_gap :
    ∃ r : ℝ → ℝ, (∀ T, 0 < r T) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ T, positiveGapMass T (4*r T) = 0) ∧
      Tendsto (fun T => shellShortfall T (r T) / (r T)^5) atTop
        (𝓝 (448 * Real.pi^4 / 75)) := by
  choose a ha h using finite_positive_gap_floor
  let r (T : ℝ) := min (a T / 8) (1 / (|T|+1))
  have hp (T : ℝ) : 0 < r T := lt_min (by have := ha T; positivity) (by positivity)
  have hb (T : ℝ) : 4*r T < a T := by
    have hr : r T ≤ a T / 8 := min_le_left _ _
    linarith only [ha T,hr]
  have hz : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun T => (hp T).le) _
      (tendsto_id.const_div_atTop (1:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    change r T ≤ 1/T
    exact (show r T ≤ 1/(|T|+1) from min_le_right _ _).trans
      (one_div_le_one_div_of_le ht (by linarith [le_abs_self T]))
  refine ⟨r,hp,hz,fun T => h T _ (hb T),?_⟩
  apply (shrinking_quintic_limit (Eventually.of_forall hp) hz).congr
  intro T
  rw [shellShortfall, h T _ (hb T), h T _ (show 2*r T < a T by linarith [hb T,hp T]),
    h T _ (show r T < a T by linarith [hb T,hp T])]
  ring

theorem no_uniform_fifth_upper :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 →
      shellShortfall T r ≤ ε * r^5) := by
  intro h
  obtain ⟨r,hp,hz,_,hu⟩ := shellShortfall_below_first_gap
  have hc : 0 < 448 * Real.pi^4 / 75 := by positivity
  obtain ⟨T,ht,hb,hl⟩ := ((h _ (half_pos hc)).and
    ((hz.eventually_le_const zero_lt_one).and
      (hu.eventually_const_lt (half_lt_self hc)))).exists
  exact hl.not_ge ((div_le_iff₀ (pow_pos (hp T) 5)).mpr (ht _ (hp T) hb))

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.no_uniform_fifth_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_uniform_fifth_upper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
