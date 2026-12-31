import RiemannResearch.Probability.SineProcessExistence
import RiemannResearch.Probability.SineJanossyPrefix
import RiemannResearch.Probability.SineJanossyFiniteVolume
import RiemannResearch.Probability.JanossyInsertion
import RiemannResearch.Analysis.SineVoidInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local domination and exponential moments for the ordinary sine law

Adding a constant to the signed Janossy density gives a positive measure.
The void identities identify the difference of these measures with the
clipped ordinary law, so the positive measure dominates every local event.
-/
noncomputable section
open Set MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
namespace RiemannResearch.Analysis.MellinSampleTails
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Probability.JanossyInsertion
open DysonFourPoint

def clippedLaw (W : Window) (S : PointSet) :=
  (ordinarySine : Measure Config).map (clipped W S ∘ Config.pointSet)

open Classical in
theorem clipped_void (W U : Window) (S : PointSet) :
    (clippedLaw W S).real (PointSet.avoids U.carrier) =
      if Disjoint (S.points \ W.carrier) U.carrier then
        windowSeries (intersectWindow W U).uniform (intersectWindow W U).length else 0 := by
  rw [clippedLaw, map_measureReal_apply ((measurable_clipped W S).comp measurable_pointSet)
    (measurableSet_avoids U), preimage_comp, clipped_preimage]
  split
  · have he (A : Window) : Config.pointSet ⁻¹' PointSet.avoids A.carrier = void A.carrier := by
      ext z
      change Disjoint (range (pos z)) A.carrier ↔ ∀ j, pos z j ∉ A.carrier
      simp [Set.disjoint_left]
    rw [he, ordinarySine_spec.1.single]
  · simp

theorem clipped_domination (W : Window) (S : PointSet) :
    ∃ f : Tests, clippedLaw W S ≤ localLaw W f S := by
  classical
  let F := janossyTest W
  let G : Tests := BoundedContinuousFunction.const _ ‖F‖
  have g₀ (s : Bag) : 0 ≤ G s := by change 0 ≤ ‖F‖; exact norm_nonneg _
  have g₁ (s : Bag) : 0 ≤ (F+G) s := by
    change 0 ≤ F s + ‖F‖
    linarith [F.neg_norm_le_apply s]
  let _ := localLaw_finite W G g₀ S
  let _ := localLaw_finite W (F+G) g₁ S
  let _ : IsProbabilityMeasure (clippedLaw W S) :=
    Measure.isProbabilityMeasure_map
      ((measurable_clipped W S).comp measurable_pointSet).aemeasurable
  have hval (U : Window) :
      (clippedLaw W S + localLaw W G S) (PointSet.avoids U.carrier) =
        localLaw W (F+G) S (PointSet.avoids U.carrier) := by
    rw [← measureReal_eq_measureReal_iff
      (measure_ne_top _ _) (measure_ne_top _ _)]
    have hv := clipped_void W U S
    have hp := measureReal_nonneg (μ := clippedLaw W S) (s := PointSet.avoids U.carrier)
    unfold Measure.real at *
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      localLaw_void W U _ g₁,localLaw_void W U _ g₀]
    rw [hv] at hp ⊢
    split <;> rename_i h
    · rw [if_pos h] at hp
      let A := intersectWindow W U
      let D := diffWindow W A
      have hF : mass D F = windowSeries A.uniform A.length :=
        mass_restrict A D W Set.disjoint_sdiff_right (Set.union_sdiff_cancel inter_subset_left)
      have hsum : mass D (F+G) = mass D F + mass D G := by simp [mass]
      have hn : 0 ≤ mass D G := by
        have hd : 0 ≤ D.length := ENNReal.toReal_nonneg
        rw [mass_series]
        exact tsum_nonneg fun k => mul_nonneg (by positivity) (integral_nonneg fun _ => g₀ _)
      have hf : 0 ≤ mass D F := hF.symm ▸ hp
      rw [hsum, ENNReal.toReal_ofReal (add_nonneg hf hn), ENNReal.toReal_ofReal hn, hF]
    · simp
  have he : clippedLaw W S + localLaw W G S = localLaw W (F+G) S := by
    apply ext_of_generate_finite _ rfl void_system
    · rintro _ ⟨U,rfl⟩
      exact hval U
    · simpa [PointSet.avoids] using hval ⟨∅,MeasurableSet.empty,0,0,empty_subset _⟩
  refine ⟨F+G, ?_⟩
  rw [← he]
  exact Measure.le_iff.mpr fun E _ => by rw [Measure.add_apply]; exact le_self_add

def unitWindow := intervalWindow 0 1

theorem count_clipped (S : PointSet) (z : Config) :
    count (clipped unitWindow S z.pointSet).enumerate = count z := by
  have hinv : z.pointSet.enumerate = z := by
    apply code_injective
    funext i
    apply decide_eq_decide.mpr
    rw [position_le_iff_cut_count,position_le_iff_cut_count,PointSet.range_enumerate]
    rfl
  rw [PointSet.count_enumerate, show count z = (z.pointSet.points ∩ Ioc 0 1).ncard by
    simpa only [hinv] using z.pointSet.count_enumerate]
  change (((z.pointSet.points ∩ Ioc 0 1) ∪ (S.points \ Ioc 0 1)) ∩ Ioc 0 1).ncard = _
  congr 1
  ext t
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  tauto

theorem count_placed (S : PointSet) {k : ℕ} (x : Fin k → ℝ) :
    count (placed unitWindow S x).enumerate ≤ k := by
  rw [PointSet.count_enumerate]
  have h : (placed unitWindow S x).points ∩ Ioc 0 1 ⊆ range x := by
    change (((range x ∩ Ioc 0 1) ∪ (S.points \ Ioc 0 1)) ∩ Ioc 0 1) ⊆ _
    rintro t ⟨h|h,ht⟩
    · exact h.1
    · exact (h.2 ht).elim
  apply (ncard_le_ncard h (finite_range x)).trans
  rw [← image_univ]
  exact (ncard_image_le (s := univ) (f := x)).trans (by simp)


def sector (f : Tests) (k : ℕ) : Measure (Fin k → ℝ) :=
  ((k.factorial : ℝ≥0∞)⁻¹) •
    (Measure.pi (fun _ : Fin k => volume.restrict unitWindow.carrier)).withDensity
      (fun x => ENNReal.ofReal (f (pack x)))

theorem sector_mass (f : Tests) (k : ℕ) :
    sector f k univ ≤ (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ‖f‖ := by
  rw [sector, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal ‖f‖)
    fun x => ENNReal.ofReal_le_ofReal (f.apply_le_norm (pack x)))
  rw [lintegral_const]
  simp [Measure.pi_univ, unitWindow, intervalWindow, Real.volume_Ioc]

def tilt (s : ℝ) (S : PointSet) := ENNReal.ofReal (Real.exp (s * count S.enumerate))

theorem tilt_measurable (s : ℝ) : Measurable (tilt s) :=
  (measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal (Real.exp (s*n)))).comp
    (measurable_count.comp measurable_enumerate)

theorem sector_tilt (S : PointSet) (f : Tests) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ T, tilt s T ∂(sector f k).map (@placed unitWindow S k) ≤
      ENNReal.ofReal ((Real.exp s)^k / (k.factorial:ℝ) * ‖f‖) := by
  rw [lintegral_map (tilt_measurable s) (measurable_placed _ _ _)]
  have he (x : Fin k → ℝ) :
      tilt s (placed unitWindow S x) ≤ ENNReal.ofReal ((Real.exp s)^k) := by
    rw [tilt, ← Real.exp_nat_mul, mul_comm (k:ℝ)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_placed S x)) hs.le))
  apply (lintegral_mono he).trans
  rw [lintegral_const]
  apply (mul_le_mul_of_nonneg_left (sector_mass f k) (by positivity)).trans
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]


theorem ordinary_count_mgf :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      (∫⁻ z, ENNReal.ofReal (Real.exp (s * count z)) ∂(ordinarySine : Measure Config)) ≤
        ENNReal.ofReal (A * Real.exp (Real.exp s)) := by
  let S := (Classical.choice (nonempty_of_isProbabilityMeasure
    (ordinarySine : Measure Config))).pointSet
  obtain ⟨f,hf⟩ := clipped_domination unitWindow S
  refine ⟨‖f‖,norm_nonneg _,?_⟩
  intro s hs
  have hi : (∫⁻ T, tilt s T ∂clippedLaw unitWindow S) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (s * count z)) ∂(ordinarySine : Measure Config) := by
    rw [clippedLaw, lintegral_map (tilt_measurable s)
      ((measurable_clipped unitWindow S).comp measurable_pointSet)]
    simp only [tilt, Function.comp_apply, count_clipped]
  rw [← hi]
  apply (lintegral_mono' hf le_rfl).trans
  change (∫⁻ T, tilt s T ∂Measure.sum (fun k => (sector f k).map (@placed unitWindow S k))) ≤ _
  rw [lintegral_sum_measure]
  have hh : HasSum (fun k : ℕ => Real.exp s ^ k / (k.factorial : ℝ)) (Real.exp (Real.exp s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [mul_comm, ← (hh.mul_right ‖f‖).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hh.mul_right ‖f‖).summable]
  exact ENNReal.tsum_le_tsum (fun k => sector_tilt S f k hs)
end RiemannResearch.Analysis.MellinSampleTails
