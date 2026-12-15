import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower comparisons for normalized arrays of tests

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §3. The argument works for arrays indexed by any type.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ModeArray

variable {ι : Type*}

def Mass (w : ι → ℝ) := (∀ i, 0 ≤ w i) ∧ HasSum w 1

def Lower (v : ℝ → ι → ℝ) (w : ι → ℝ) :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, w i - ε ≤ v T i

theorem lower_iff_total_variation {v : ℝ → ι → ℝ} {w : ι → ℝ}
    (hv : ∀ᶠ T in atTop, Mass (v T)) (hw : Mass w) :
    Lower v w ↔ Tendsto (fun T => ∑' i, |v T i - w i|) atTop (𝓝 0) := by
  classical
  have hi (T : ℝ) (ht : Mass (v T)) :
      HasSum (fun i => |v T i - w i|) (2 - 2 * ∑' i, min (v T i) (w i)) := by
    have hm : Summable (fun i => min (v T i) (w i)) :=
      Summable.of_nonneg_of_le (fun i => le_min (ht.1 i) (hw.1 i))
        (fun _ => min_le_right _ _) hw.2.summable
    rw [show (2:ℝ) = 1 + 1 by norm_num]
    have ha := (ht.2.add hw.2).sub (hm.hasSum.mul_left (1+1))
    apply ha.congr_fun
    intro i
    rcases le_total (v T i) (w i) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  constructor
  · intro h
    have ha (i : ι) : Tendsto (fun T => min (v T i) (w i)) atTop (𝓝 (w i)) := by
      apply tendsto_order.mpr
      constructor
      · intro b hb
        filter_upwards [h i _ (half_pos (sub_pos.mpr hb))] with t ht
        exact lt_min (by linarith) hb
      · intro b hb
        exact Eventually.of_forall fun _ => (min_le_right _ _).trans_lt hb
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨s,hs⟩ := (hw.2.eventually_const_lt (show 1-ε/2 < 1 by linarith)).exists
    have hh := tendsto_finsetSum s (fun i _ => ha i)
    filter_upwards [hv,hh.eventually_const_lt hs] with T ht hb
    have hm : Summable (fun i => min (v T i) (w i)) :=
      Summable.of_nonneg_of_le (fun i => le_min (ht.1 i) (hw.1 i))
        (fun _ => min_le_right _ _) hw.2.summable
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (fun _ => abs_nonneg _)),
      (hi T ht).tsum_eq]
    have hc := hm.sum_le_tsum s (fun i _ => le_min (ht.1 i) (hw.1 i))
    linarith
  intro h i ε he
  filter_upwards [hv,h.eventually_lt_const he] with T ht hh
  have ha := (hi T ht).summable.le_tsum i (fun _ _ => abs_nonneg _)
  linarith [(abs_le.mp ha).1]

end RiemannResearch.Analysis.ModeArray

namespace RiemannResearch.Analysis.ModeArray

variable {ι : Type*}

theorem Mass.finite_le {w : ι → ℝ} (hw : Mass w) (s : Finset ι) :
    ∑ i ∈ s, w i ≤ 1 :=
  (hw.2.summable.sum_le_tsum s fun i _ => hw.1 i).trans_eq hw.2.tsum_eq

theorem tensor {d : ℕ} (p : Fin d → ι → ℝ) (hp : ∀ i, Mass (p i)) :
    Mass (fun k : Fin d → ι => ∏ i, p i (k i)) := by
  classical
  let v (k : Fin d → ι) := ∏ i, p i (k i)
  have hv (k) : 0 ≤ v k := Finset.prod_nonneg fun _ _ => (hp _).1 _
  refine ⟨hv, ?_⟩
  have hbox (s : Fin d → Finset ι) : ∑ k ∈ Fintype.piFinset s, v k = ∏ i, ∑ j ∈ s i, p i j :=
    (Finset.prod_univ_sum s p).symm
  have htop (s : Finset (Fin d → ι)) : ∑ k ∈ s, v k ≤ 1 := by
    let t (i : Fin d) := s.image (fun k => k i)
    have hsub : s ⊆ Fintype.piFinset t := by
      intro k hk
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hk
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hv k)).trans
    rw [hbox]
    exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg fun _ _ => (hp i).1 _)
      (fun i _ => (hp i).finite_le _)
  have hh : Tendsto (fun s : Finset ι => ∏ i, ∑ j ∈ s, p i j) atTop (𝓝 1) := by
    simpa using (tendsto_finsetProd Finset.univ fun i _ =>
      (show Tendsto (fun s : Finset ι => ∑ j ∈ s, p i j) atTop (𝓝 1) from (hp i).2))
  change Tendsto (fun s : Finset (Fin d → ι) => ∑ k ∈ s, v k) atTop (𝓝 1)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨s,hs⟩ := (hh.eventually_const_lt hb).exists
    filter_upwards [eventually_ge_atTop (Fintype.piFinset fun _ : Fin d => s)] with t ht
    apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => hv k))
    rw [hbox]
    exact hs
  · intro b hb
    exact Eventually.of_forall fun s => (htop s).trans_lt hb

theorem mixture [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → ι → ℝ)
    (hm : ∀ i, Measurable (fun x => p x i)) (hp : ∀ᵐ x ∂μ, Mass (p x)) :
    Mass (fun i => ∫ x, p x i ∂μ) := by
  have hi (i : ι) : Integrable (fun x => p x i) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (hm i).aestronglyMeasurable
    filter_upwards [hp] with x hx
    rw [Real.norm_of_nonneg (hx.1 i)]
    simpa using hx.finite_le {i}
  refine ⟨fun i => integral_nonneg_of_ae (hp.mono fun _ hx => hx.1 i), ?_⟩
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := (atTop : Filter (Finset ι))) (F := fun s x => ∑ i ∈ s, p x i)
    (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun s => (integrable_finsetSum s (fun i _ => hi i)).aestronglyMeasurable)
    (Eventually.of_forall fun s => hp.mono fun x hx => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => hx.1 _)]
      exact hx.finite_le s)
    (integrable_const _) (hp.mono fun x hx => hx.2)
  rw [integral_const,probReal_univ,one_smul] at hd
  exact hd.congr' (Eventually.of_forall fun s => integral_finsetSum s (fun i _ => hi i))

end RiemannResearch.Analysis.ModeArray
