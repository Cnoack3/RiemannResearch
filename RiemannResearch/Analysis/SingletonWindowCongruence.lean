import RiemannResearch.Analysis.SingletonWindowDensity

/-! First-moment bounds for singleton windows from one congruence class.
The estimates hold for each positive width and count all occurrence labels. -/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SingletonWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate

def classOne (k n : ℕ) : ℝ := if n % k = 1 then 1 else 0

def classScan (T h : ℝ) (k : ℕ) : ℝ :=
  (∫ t : ℝ, classOne k (hits T h t).card) / h

private def massAt (T h t : ℝ) : ℝ := (hits T h t).card

private theorem expand_mass (T h : ℝ) :
    massAt T h = fun t => ∑ c : Copies T,
      (Ico (copyOrdinate T c - h) (copyOrdinate T c)).indicator (fun _ => (1:ℝ)) t := by
  classical
  funext t
  unfold massAt hits
  simp only [Set.indicator, ← Finset.sum_filter]
  simp

private theorem mass_integrable (T h : ℝ) : Integrable (massAt T h) := by
  rw [expand_mass]
  apply integrable_finsetSum
  intro c _
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem total_mass (T : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, massAt T h t) = (Ncount 0 T : ℝ) * h := by
  rw [expand_mass, integral_finsetSum]
  · rw [← card_copies]
    simp [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
      smul_eq_mul, max_eq_left hh.le]
  · intro c _
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem test_integrable (T h : ℝ) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ)) :
    Integrable (fun t => f (hits T h t).card) := by
  have hm : Measurable (massAt T h) := by
    rw [expand_mass]
    exact Finset.measurable_fun_sum _ fun c _ =>
      measurable_const.indicator measurableSet_Ico
  have he : (fun t => f (hits T h t).card) = fun t => f ⌊massAt T h t⌋₊ := by
    funext t
    simp [massAt]
  apply (mass_integrable T h).mono'
  · rw [he]
    exact ((measurable_of_countable f).comp hm.nat_floor).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, massAt] using hf (hits T h t).card

private theorem class_integrable (T h : ℝ) (k : ℕ) :
    Integrable (fun t => classOne k (hits T h t).card) := by
  apply test_integrable
  intro n
  unfold classOne
  split
  · rename_i he
    have hn : n ≠ 0 := by rintro rfl; simp at he
    rw [abs_one]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  · simp

private theorem single_integrable (T h : ℝ) : Integrable (single T h) := by
  apply test_integrable T h (fun n => if n = 1 then 1 else 0)
  intro n
  split
  · rename_i he
    simp [he]
  · simp

/-- Equality occurs at 0, 1 and k+1. At k=2 this tests only parity. -/
theorem class_minorant (k n : ℕ) :
    ((k:ℝ)+1) * classOne k n ≤ (n:ℝ) + k * (if n = 1 then (1:ℝ) else 0) := by
  unfold classOne
  split
  · rename_i hr
    by_cases hn : n = 1
    · simp [hn,add_comm]
    rw [if_neg hn, mul_zero, add_zero, mul_one]
    have hkn : k ≤ n := le_of_not_gt fun h => hn ((Nat.mod_eq_of_lt h).symm.trans hr)
    have hne : k ≠ n := by rintro rfl; simp at hr
    exact_mod_cast (show k + 1 ≤ n by omega)
  · rw [mul_zero]
    split <;> positivity

theorem scan_lower (T : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ((k:ℝ)+1) * classScan T h k ≤ (Ncount 0 T : ℝ) + k * scan T h := by
  have hi := integral_mono ((class_integrable T h k).const_mul ((k:ℝ)+1))
    ((mass_integrable T h).add ((single_integrable T h).const_mul (k:ℝ)))
    (fun t => class_minorant k (hits T h t).card)
  simp only [Pi.add_apply] at hi
  rw [integral_add (mass_integrable T h) ((single_integrable T h).const_mul (k:ℝ)),
    integral_const_mul, integral_const_mul, total_mass T hh] at hi
  unfold classScan scan
  field_simp
  linarith only [hi]

theorem scan_le_class (T : ℝ) {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 2 ≤ k) :
    scan T h ≤ classScan T h k := by
  apply div_le_div_of_nonneg_right _ hh.le
  apply integral_mono (single_integrable T h) (class_integrable T h k)
  intro t
  change single T h t ≤ classOne k (hits T h t).card
  unfold single classOne
  split
  · rename_i he
    simp [he,Nat.mod_eq_of_lt (show 1 < k from hk)]
  · split <;> norm_num

theorem class_le_count (T : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    classScan T h k ≤ Ncount 0 T := by
  have hs : scan T h ≤ Ncount 0 T := (scan_le T hh).trans (by
    exact_mod_cast (simpleCriticalCount_le_criticalLineCount T).trans
      (criticalLineCount_le_count T))
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  linarith only [scan_lower T hh k, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- The modulus may grow with the cutoff. No uniform moment or spacing
assumption is required for the transfer. -/
theorem density_of_class_limit (w : ℝ → ℝ) (hw : ∀ᶠ T in atTop, 0 < w T)
    (k : ℝ → ℕ) (hk : ∀ᶠ T in atTop, 2 ≤ k T)
    (hc : Tendsto (fun T => classScan T (w T) (k T) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hl := ((hc.const_mul 3).sub_const 1).div_const 2
  norm_num at hl
  refine density_of_singleton_lower w hw _ hl ?_
  filter_upwards [hw,hk,eventually_count_pos] with T ht hK hn
  have hp : (0:ℝ) < Ncount 0 T := Nat.cast_pos.mpr hn
  have ha := scan_lower T ht (k T)
  have hb := class_le_count T ht (k T)
  have hkr : (2:ℝ) ≤ k T := by exact_mod_cast hK
  have he : 3 * classScan T (w T) (k T) ≤ (Ncount 0 T:ℝ) + 2 * scan T (w T) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k T by linarith)
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hkr) (sub_nonneg.mpr hb)]
  field_simp
  linarith only [he]

theorem density_iff_parity_RH (rh : RiemannHypothesis) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∃ w : ℝ → ℝ, (∀ T, 0 < w T) ∧
      Tendsto (fun T => classScan T (w T) 2 / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  constructor
  · intro hl
    obtain ⟨w,hw,hs⟩ := (density_iff_scan_RH rh).mp hl
    refine ⟨w,hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds ?_ ?_⟩
    · exact Eventually.of_forall fun T =>
        div_le_div_of_nonneg_right (scan_le_class T (hw T) le_rfl) (Nat.cast_nonneg _)
    · filter_upwards [eventually_count_pos] with T hn
      exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (class_le_count T (hw T) 2)
  · rintro ⟨w,hw,hl⟩
    exact density_of_class_limit w (Eventually.of_forall hw) (fun _ => 2)
      (Eventually.of_forall fun _ => le_rfl) hl

#print axioms scan_lower
#print axioms density_iff_parity_RH

end RiemannResearch.Analysis.SingletonWindowDensity
