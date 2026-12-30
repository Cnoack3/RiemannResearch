import RiemannResearch.Probability.VoidLimitPositivity
import RiemannResearch.Probability.SineHermiteWindows
import RiemannResearch.Probability.SineJanossyPrefix

/-! # Positive finite sine laws from signed Janossy expansions

A common constant shift gives two finite positive measures. Their difference
agrees with the limit of clipped Hermite probabilities on all void events.
The generating-algebra argument proves positivity before subtraction.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Probability.JanossyInsertion
open RiemannResearch.Analysis.DysonFourPoint

def joinWindows (A B : Window) : Window :=
  ⟨A.carrier ∪ B.carrier,A.measurable.union B.measurable,by
    obtain ⟨a,b,ha⟩ := A.bounded
    obtain ⟨c,d,hb⟩ := B.bounded
    refine ⟨min a c,max b d,?_⟩
    rintro t (ht|ht)
    · exact ⟨(min_le_left ..).trans (ha ht).1,(ha ht).2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans (hb ht).1,(hb ht).2.trans (le_max_right ..)⟩⟩

private theorem univ_void :
    univ ∈ range (fun U : Window => PointSet.avoids U.carrier) :=
  ⟨⟨∅,MeasurableSet.empty,0,0,empty_subset _⟩,by ext; simp [PointSet.avoids]⟩

private theorem signed_limit (Q : ℕ → Measure PointSet) [∀ n, IsProbabilityMeasure (Q n)]
    (H G : Measure PointSet) [IsFiniteMeasure H] [IsFiniteMeasure G]
    (h : ∀ U : Window, Tendsto (fun n => (Q n).real (PointSet.avoids U.carrier)) atTop
      (𝓝 (H.real (PointSet.avoids U.carrier) - G.real (PointSet.avoids U.carrier)))) :
    ∃ P : ProbabilityMeasure PointSet, ∀ U : Window,
      Tendsto (fun n => (Q n).real (PointSet.avoids U.carrier)) atTop
        (𝓝 ((P : Measure PointSet).real (PointSet.avoids U.carrier))) := by
  have le : G ≤ H := by
    apply le_of_limit_on_generator H G Q _ rfl univ_void
    · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
      exact ⟨joinWindows A B,by ext; simp [joinWindows,PointSet.avoids,disjoint_union_right]⟩
    · rintro _ ⟨U,rfl⟩
      exact h U
  have eq (E : Set PointSet) : (H-G).real E = H.real E - G.real E := by
    have he := congrArg (fun M : Measure PointSet => M E) (Measure.sub_add_cancel_of_le le)
    apply eq_sub_iff_add_eq.mpr
    unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact congrArg ENNReal.toReal he
  have hu : (H-G).real univ = 1 := by
    obtain ⟨U,hu⟩ := univ_void
    have ht := h U
    change PointSet.avoids U.carrier = univ at hu
    rw [hu, ← eq] at ht
    exact tendsto_nhds_unique ht (by simp)
  have hp : IsProbabilityMeasure (H-G) := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top (H-G) univ)]
    exact (congrArg ENNReal.ofReal hu).trans ENNReal.ofReal_one
  refine ⟨⟨H-G,hp⟩, fun U => ?_⟩
  change Tendsto _ _ (𝓝 ((H-G).real _))
  rw [eq]
  exact h U

open Classical in
def localSpec (W : Window) (S₀ : PointSet) (P : ProbabilityMeasure PointSet) : Prop :=
  ∀ U : Window, (P : Measure PointSet).real (PointSet.avoids U.carrier) =
    if Disjoint (S₀.points \ W.carrier) U.carrier then
      windowSeries (intersectWindow W U).uniform (intersectWindow W U).length else 0

theorem exists_localSpec (W : Window) (S₀ : PointSet) :
    ∃ P : ProbabilityMeasure PointSet, localSpec W S₀ P := by
  classical
  obtain ⟨R,hR⟩ := exists_void_approximation W
  let Q (n : ℕ) := (R n : Measure PointSet).map (clipped W S₀)
  let hQ (n : ℕ) : IsProbabilityMeasure (Q n) :=
    Measure.isProbabilityMeasure_map (measurable_clipped W S₀).aemeasurable
  let v (U : Window) := if Disjoint (S₀.points \ W.carrier) U.carrier then
      windowSeries (intersectWindow W U).uniform (intersectWindow W U).length else 0
  have lim (U : Window) : Tendsto (fun n => (Q n).real (PointSet.avoids U.carrier))
      atTop (𝓝 (v U)) := by
    simp only [Q,map_measureReal_apply (measurable_clipped W S₀) (measurableSet_avoids U),
      clipped_preimage,v]
    split
    · exact hR _ inter_subset_left
    · simp
  let F := janossyTest W
  let G : Tests := BoundedContinuousFunction.const _ ‖F‖
  have g₀ (s : Bag) : 0 ≤ G s := by change 0 ≤ ‖F‖; exact norm_nonneg _
  have g₁ (s : Bag) : 0 ≤ (F+G) s := by
    change 0 ≤ F s + ‖F‖
    linarith [F.neg_norm_le_apply s]
  let _ := localLaw_finite W G g₀ S₀
  let _ := localLaw_finite W (F+G) g₁ S₀
  have val (U : Window) : (localLaw W (F+G) S₀).real (PointSet.avoids U.carrier) -
      (localLaw W G S₀).real (PointSet.avoids U.carrier) = v U := by
    have hv : 0 ≤ v U := ge_of_tendsto' (lim U) fun n => measureReal_nonneg
    unfold Measure.real
    rw [localLaw_void W U _ g₁,localLaw_void W U _ g₀]
    unfold v at hv ⊢
    split
    · rename_i hdis
      rw [if_pos hdis] at hv
      let A := intersectWindow W U
      let D := diffWindow W A
      have hF : mass D F = windowSeries A.uniform A.length :=
        mass_restrict A D W Set.disjoint_sdiff_right (Set.union_sdiff_cancel inter_subset_left)
      have hsum : mass D (F+G) = mass D F + mass D G := by simp [mass]
      have hn : 0 ≤ mass D G := by
        have hd : 0 ≤ D.length := ENNReal.toReal_nonneg
        rw [mass_series]
        exact tsum_nonneg fun k => mul_nonneg (by positivity) (integral_nonneg fun _ => g₀ _)
      have hf : 0 ≤ mass D F := hF.symm ▸ hv
      rw [hsum, ENNReal.toReal_ofReal (add_nonneg hf hn), ENNReal.toReal_ofReal hn,
        add_sub_cancel_right, hF]
    · simp
  obtain ⟨P,hP⟩ := signed_limit Q (localLaw W (F+G) S₀) (localLaw W G S₀)
    (fun U => by rw [val]; exact lim U)
  exact ⟨P, fun U => tendsto_nhds_unique (hP U) (lim U)⟩

theorem localSpec.inside {W : Window} {S₀ : PointSet} {P : ProbabilityMeasure PointSet}
    (h : localSpec W S₀ P) (U : Window) (hu : U.carrier ⊆ W.carrier) :
    (P : Measure PointSet).real (PointSet.avoids U.carrier) = windowSeries U.uniform U.length := by
  have hd : Disjoint (S₀.points \ W.carrier) U.carrier :=
    Set.disjoint_left.2 fun _ hx ht => hx.2 (hu ht)
  have he : intersectWindow W U = U := by
    have extW {X Y : Window} (e : X.carrier = Y.carrier) : X = Y := by
      cases X; cases Y; congr
    exact extW (Set.inter_eq_right.2 hu)
  rw [h U,if_pos hd,he]

theorem localSpec.clip {A B : Window} {S₀ : PointSet} {P Q : ProbabilityMeasure PointSet}
    (hp : localSpec A S₀ P) (hq : localSpec B S₀ Q) (hab : A.carrier ⊆ B.carrier) :
    (Q : Measure PointSet).map (clipped A S₀) = (P : Measure PointSet) := by
  let _ : IsProbabilityMeasure ((Q : Measure PointSet).map (clipped A S₀)) :=
    Measure.isProbabilityMeasure_map (measurable_clipped A S₀).aemeasurable
  apply ext_of_generate_finite _ rfl void_system _ (by simp)
  rintro _ ⟨U,rfl⟩
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
    map_measureReal_apply (measurable_clipped A S₀) (measurableSet_avoids U),clipped_preimage,hp U]
  split
  · exact hq.inside _ (inter_subset_left.trans hab)
  · simp

end RiemannResearch.Probability.OrderedPalm.Janossy
