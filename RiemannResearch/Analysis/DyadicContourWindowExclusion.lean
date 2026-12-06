import RiemannResearch.Analysis.ContourWindowExclusion
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.OrdinateWindowVariance

/-!
# How many dyadic sliding windows exclude a tuple?

Windows are sampled uniformly in physical starting height. We keep every
occurrence of every zero, with its analytic multiplicity. For a fixed
unfolded width r, the observed first moment tends to r. The first-moment
inequality gives a positive fraction of windows with at most k occurrences
whenever r < k+1. The cutoff-two stop-loss reads that event exactly at each
start. These conclusions do not concern the law seen from a sampled zero.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode OrdinateWindowVariance

/-- The parameter v corresponds to the physical window (2T-v,2T-v+h].
The two possible choices of endpoint in the starting-height average have
identical Lebesgue measure. -/
def excludedStarts (k : ℕ) (T h : ℝ) : Set ℝ :=
  Ioc 0 T ∩ {v | count T h v < (k : ℝ) + 1}

def excludedFraction (k : ℕ) (T h : ℝ) : ℝ := volume.real (excludedStarts k T h) / T

theorem mem_excludedStarts_iff_test_zero {k : ℕ} {T h v : ℝ} (ht : 1 ≤ T)
    (hh : 0 ≤ h) (hv : v ∈ Ioc 0 T) :
    v ∈ excludedStarts k T h ↔ test k (2*T-v) (2*T-v+h) = 0 := by
  have ha : 1 ≤ 2*T-v := by linarith [hv.2]
  have hb : 2*T-v ≤ 2*T-v+h := by linarith
  simp only [excludedStarts, mem_inter_iff, hv, true_and, mem_setOf_eq, count,
    indicator_of_mem hv, test_eq ha hb]
  by_cases hn : k < Ncount (2*T-v) (2*T-v+h)
  · have hle : (k:ℝ) + 1 ≤ Ncount (2*T-v) (2*T-v+h) := by
      exact_mod_cast (show k + 1 ≤ _ by omega)
    simp [hn, not_lt_of_ge hle]
  · have hlt : (Ncount (2*T-v) (2*T-v+h):ℝ) < k+1 := by
      exact_mod_cast (show Ncount (2*T-v) (2*T-v+h) < k+1 by omega)
    simp [hn, hlt]

theorem measurable_dyadicCount {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    Measurable (count T h) := by
  rw [show count T h = windowCount (labels T h) (coord T h) T h from
    funext (count_eq_window ht hh)]
  unfold windowCount
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.indicator measurableSet_Ioc

/-- Finite-height bound for the actual Lebesgue fraction of all starting heights. -/
theorem excludedFraction_ge {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (k : ℕ) :
    1 - mean T h / ((k:ℝ)+1) ≤ excludedFraction k T h := by
  classical
  let d : ℝ := (k : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let S := excludedStarts k T h
  have hmeas : MeasurableSet S :=
    measurableSet_Ioc.inter (measurableSet_lt (measurable_dyadicCount ht.le hh) measurable_const)
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show S ⊆ Ioc 0 T from fun _ hv => hv.1))
  let g : ℝ → ℝ := S.indicator (fun _ : ℝ => (1 : ℝ))
  have hg : Integrable g := (integrable_indicator_iff hmeas).mpr (integrableOn_const hfin)
  have hc : Integrable (count T h) := by
    rw [show count T h = windowCount (labels T h) (coord T h) T h from
      funext (count_eq_window ht.le hh)]
    exact windowCount_integrable _ _ _ _
  have hineq (v : ℝ) : d * pulse 0 T v ≤ count T h v + d * g v := by
    by_cases hv : v ∈ Ioc 0 T
    · rw [pulse, indicator_of_mem hv]
      by_cases hs : count T h v < d
      · have hm : v ∈ S := ⟨hv, hs⟩
        have h0 : 0 ≤ count T h v := by simp [count, hv]
        simpa [g,hm] using h0
      · have hm : v ∉ S := fun hv' => hs hv'.2
        simpa [g,hm] using (le_of_not_gt hs)
    · have hm : v ∉ S := fun hv' => hv hv'.1
      simp [g,hm,pulse,count,hv]
  have hi : d*T ≤ (∫ v, count T h v) + d * volume.real S := by
    calc
      d*T = ∫ v : ℝ, d * pulse 0 T v := by
        rw [integral_const_mul, integral_pulse, sub_zero, max_eq_left ht.le]
      _ ≤ ∫ v : ℝ, count T h v + d * g v :=
        integral_mono ((pulse_integrable 0 T).const_mul d) (hc.add (hg.const_mul d)) hineq
      _ = (∫ v, count T h v) + d * volume.real S := by
        rw [integral_add hc (hg.const_mul d), integral_const_mul]
        simp [g, integral_indicator_const (1 : ℝ) hmeas]
  change 1 - (∫ v, count T h v) / T / d ≤ volume.real S / T
  field_simp [ht.ne', hd.ne'] <;> nlinarith only [hi]

/-- For each fixed unfolded width and tolerance, the same assertion holds for
every sufficiently large dyadic height. -/
theorem eventually_excludedFraction_ge {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, 1 - r/((k:ℝ)+1) - ε ≤ excludedFraction k T (r/scale T) := by
  let d : ℝ := (k:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hlim := (fixedWidth_mean hr).eventually_lt_const (lt_add_of_pos_right r (mul_pos he hd))
  filter_upwards [hlim, eventually_gt_atTop (2 * Real.pi)] with T hm ht
  have hT : 0 < T := by linarith [Real.pi_gt_three]
  have hf := excludedFraction_ge hT (div_nonneg hr (scale_pos ht).le) k
  have hupper : mean T (r/scale T) / d ≤ r/d + ε := by
    apply (div_le_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    exact hm.le
  change 1 - mean T (r/scale T) / d ≤ _ at hf
  change 1 - r/d - ε ≤ _
  linarith only [hf, hupper]

/-- A window with zero cutoff-test output exists in every sufficiently high
dyadic block when the unfolded width is smaller than the tuple size. -/
theorem eventually_exists_excluding_window {r : ℝ} (hr : 0 ≤ r) (k : ℕ)
    (hrk : r < (k:ℝ)+1) :
    ∀ᶠ T : ℝ in atTop, ∃ a : ℝ, T ≤ a ∧ a < 2*T ∧ test k a (a+r/scale T) = 0 := by
  let d : ℝ := (k:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hr' : r/d < 1 := (div_lt_one hd).mpr hrk
  let e := (1-r/d)/2
  have he : 0 < e := by dsimp [e]; linarith
  filter_upwards [eventually_excludedFraction_ge hr he k, eventually_gt_atTop (2*Real.pi)]
    with T hfrac ht
  have hpos : 0 < excludedFraction k T (r/scale T) := by
    change 1-r/d-e ≤ _ at hfrac
    dsimp [e] at hfrac
    linarith
  have hne : excludedStarts k T (r/scale T) ≠ ∅ := by
    intro hz
    simp [excludedFraction, hz] at hpos
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hv' : v ∈ Ioc 0 T := hv.1
  refine ⟨2*T-v, by linarith [hv'.2], by linarith [hv'.1], ?_⟩
  exact (mem_excludedStarts_iff_test_zero (by linarith [Real.pi_gt_three] : 1 ≤ T)
    (div_nonneg hr (scale_pos ht).le) hv').mp hv

#print axioms eventually_excludedFraction_ge
#print axioms eventually_exists_excluding_window
end RiemannResearch.Analysis.ContourWindowExclusion
