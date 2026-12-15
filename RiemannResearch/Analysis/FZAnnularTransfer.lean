import RiemannResearch.Analysis.FZAnnularCover
import RiemannResearch.Analysis.FZShiftedTransfer
import Mathlib.Tactic

/-!
# An aggregate alternative to the pointwise shifted comparison

Clipping at exp(thinMark) is justified by the unit interval bound.
The excess is zero at high shifted levels. There is no smallness or
pointwise exclusion requirement at the remaining nodes.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def annularExcess (α c T z : ℝ) (m : ℕ) (j : ℤ) :=
  max 0 (min (annularRow T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T))
      (Real.exp (thinMark c T)) - Real.exp (2 * Real.log (shiftedLevel α T z m j)))

theorem annularExcess_high {α c T z : ℝ} {m : ℕ} {j : ℤ}
    (h : thinMark c T / 2 ≤ Real.log (shiftedLevel α T z m j)) :
    annularExcess α c T z m j = 0 := by
  refine max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)))
  linarith

theorem annularExcess_bound (α c T z : ℝ) (m : ℕ) (j : ℤ) :
    annularExcess α c T z m j ≤ Real.exp (thinMark c T) :=
  max_le (Real.exp_nonneg _) ((sub_le_self _ (Real.exp_nonneg _)).trans (min_le_right _ _))

def AnnularComparison (α c : ℝ) : Prop :=
  ∃ᶠ H : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0:ℝ) 1,
    ∃ m : ℕ, blockRange H T m ∧ blockTop T m < H ∧
      ∑ j ∈ nodes α T z, annularExcess α c T z m j ≤ C * T

theorem clipped_cost {x y v q B : ℝ} (hb : 0 ≤ B) (hq : 0 ≤ q)
    (hy : x ≤ y) (hv : x ≤ B * v) :
    x ≤ (B + 1) * (q + max 0 (min y v - q)) := by
  let w := q + max 0 (min y v - q)
  have hw : 0 ≤ w := add_nonneg hq (le_max_left _ _)
  have h : min y v ≤ w := by
    unfold w
    linarith [le_max_right (0:ℝ) (min y v - q)]
  rcases le_total y v with h'|h'
  · rw [min_eq_left h'] at h
    exact (hy.trans h).trans (le_mul_of_one_le_left hw (by linarith))
  rw [min_eq_right h'] at h
  exact hv.trans (mul_le_mul_of_nonneg_left h hb |>.trans
    (mul_le_mul_of_nonneg_right (by linarith) hw))

theorem localMass_of_annularComparison {α c : ℝ} (ha : 0 < α)
    (hc : 0 ≤ c) (hc' : c < 1) (hp : AnnularComparison α c) :
    ∃ A : ℝ, LocalMass α c A := by
  obtain ⟨H₀, B, h₀, hB, hb⟩ := shiftedLevel_sum ha
  obtain ⟨H, ⟨C, hC, he⟩, hH⟩ := (hp.and_eventually (eventually_ge_atTop H₀)).exists
  obtain ⟨D, hD, hd⟩ := thinTube_uniform
  apply (localMass_iff_thin_core hc hc').mpr
  refine ⟨(D + 1) * (B + C), by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (4:ℝ),
    (thinRadius_tendsto c).eventually_le_const (by norm_num : (0:ℝ) < 1 / 8),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 32 (16 / α)))] with T ht hT hδ hl
  have ht' : 1 < T := by linarith
  have hL := (le_max_left _ _).trans_lt hl
  have hL' : 1 < Real.log T := by linarith
  have hl' := zero_lt_one.trans hL'
  have hq := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hl)
  have hv : halfWidth α T < 1 / 32 := by
    rw [halfWidth, div_lt_iff₀ (by positivity)]
    linarith
  have hw : halfWidth α T < 1 / 2 := by linarith
  have hsmall : 1 / Real.log T < 1 / 32 := by rw [div_lt_iff₀ hl']; linarith
  intro y
  let z := Int.fract y
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨m, hm, _, hs⟩ := ht z hz
  have hm' : blockRange H₀ T m := fun i hi => hH.trans (hm i hi)
  have hrestr : coreArc α T c (radiusCut 1 1 c T 0) y =
      coreArc α T c (radiusCut 1 1 c T 0) z := by
    simp only [z, coreArc, cell, offset_fract]
  change coreArc α T c (radiusCut 1 1 c T 0) y ≤ _
  rw [hrestr, arc_eq_lattice ha hL' hw c _ hz, mul_assoc, add_mul B C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hb T ht' m hm' z) hs)
    (by positivity : 0 ≤ D + 1))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact clipped_cost hD.le (Real.exp_nonneg _)
    (tubeMass_le_annularRow ht' hc (by unfold halfWidth; positivity) (by linarith))
    (hd T hT hL'.le c hc hc' _ _ (Finset.mem_filter.mp hj).2 hw)

theorem log_of_annularComparison {α c : ℝ} (ha : 0 < α)
    (hc : 0 < c) (hc' : c < 1) (hp : AnnularComparison α c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_, h⟩ := localMass_of_annularComparison ha hc.le hc' hp
  exact log_of_localMass ha hc h

theorem ac_of_annularComparison {α c : ℝ} (ha : 0 < α)
    (hc : 0 < c) (hc' : c < 1) (hp : AnnularComparison α c)
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨_, hm⟩ := localMass_of_annularComparison ha hc.le hc' hp
  exact ac_of_localMass ha hc hm h hG h0 h1 hf he

#print axioms log_of_annularComparison
#print axioms ac_of_annularComparison

end RiemannResearch.Analysis.FZInterval
