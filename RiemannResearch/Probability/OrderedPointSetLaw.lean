import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Data.Set.Card

/-! # Ordering a simple locally finite field on the line

The ordinary sine process is first constructed on unlabelled point sets.
This file constructs the measurable map to the integer-indexed positions
with the last nonpositive point labelled zero. See Arias de Reyna and Rodgers,
Proposition 6, https://arxiv.org/html/2311.13441v2.
-/

noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal

namespace RiemannResearch.Probability.OrderedPalm

/-- A simple locally finite subset of the line, unbounded in both directions. -/
structure PointSet where
  points : Set ℝ
  locallyFinite (a b : ℝ) : (points ∩ Icc a b).Finite
  above (a : ℝ) : ∃ x ∈ points, a < x
  below (a : ℝ) : ∃ x ∈ points, x < a

def PointSet.avoids (W : Set ℝ) : Set PointSet := {S | Disjoint S.points W}

instance : MeasurableSpace PointSet :=
  MeasurableSpace.generateFrom (Set.range (fun W : Window => PointSet.avoids W.carrier))

theorem measurableSet_avoids (W : Window) : MeasurableSet (PointSet.avoids W.carrier) :=
  MeasurableSpace.measurableSet_generateFrom ⟨W,rfl⟩

private theorem PointSet.exists_labels (S : PointSet) :
    ∃ z : Config, range (pos z) = S.points := by
  classical
  let : LocallyFiniteOrder S.points := LocallyFiniteOrder.ofFiniteIcc fun a b => by
    have h := (S.locallyFinite a b).preimage (f := (Subtype.val : S.points → ℝ))
      Subtype.val_injective.injOn
    exact h.subset fun x hx => ⟨x.property,hx⟩
  let : SuccOrder S.points := LinearLocallyFiniteOrder.succOrder S.points
  let : PredOrder S.points := LinearLocallyFiniteOrder.predOrder S.points
  let : NoMaxOrder S.points := ⟨fun x => by
    obtain ⟨y,hy,hxy⟩ := S.above x
    exact ⟨⟨y,hy⟩,hxy⟩⟩
  let : NoMinOrder S.points := ⟨fun x => by
    obtain ⟨y,hy,hyx⟩ := S.below x
    exact ⟨⟨y,hy⟩,hyx⟩⟩
  obtain ⟨u,hu,hu0⟩ := S.above 0
  obtain ⟨v,hv,hv0⟩ := S.below 0
  let : Nonempty S.points := ⟨⟨u,hu⟩⟩
  let e : S.points ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let f (i : ℤ) : ℝ := (e.symm i).val
  have hf : StrictMono f := fun _ _ h => e.symm.strictMono h
  let A := {i | f i ≤ 0}
  have hu' : f (e ⟨u,hu⟩) = u := by simp [f]
  have hv' : f (e ⟨v,hv⟩) = v := by simp [f]
  have hb : BddAbove A := ⟨e ⟨u,hu⟩, fun _ hi =>
    (hf.lt_iff_lt.mp ((show f _ ≤ 0 from hi).trans_lt (hu'.symm ▸ hu0))).le⟩
  obtain ⟨c,hc⟩ := hb.exists_isGreatest_of_nonempty
    ⟨e ⟨v,hv⟩, (show f (e ⟨v,hv⟩) ≤ 0 by rw [hv']; exact hv0.le)⟩
  have hnext : 0 < f (c+1) := lt_of_not_ge fun h => by
    have hh := hc.2 (show c+1 ∈ A from h)
    omega
  let g (i : ℤ) := f (c+i)
  have hg (y : ℝ) (hy : y ∈ S.points) : g (e ⟨y,hy⟩ - c) = y := by simp [g,f]
  refine ⟨⟨g,fun i j hij => hf (show c+i < c+j by omega),
    by simpa [g] using (show f c ≤ 0 from hc.1), hnext, ?_, ?_⟩,?_⟩
  · intro a
    obtain ⟨y,hy,hay⟩ := S.above a
    exact ⟨_, (hg y hy).symm ▸ hay⟩
  · intro a
    obtain ⟨y,hy,hya⟩ := S.below a
    exact ⟨_, (hg y hy).symm ▸ hya⟩
  · ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact (e.symm (c+k)).property
    · exact fun hy => ⟨_, hg y hy⟩

/-- Increasing enumeration, anchored at the last nonpositive particle. -/
def PointSet.enumerate (S : PointSet) : Config := S.exists_labels.choose

theorem PointSet.range_enumerate (S : PointSet) : range (pos S.enumerate) = S.points :=
  S.exists_labels.choose_spec

theorem PointSet.preimage_void (W : Set ℝ) :
    PointSet.enumerate ⁻¹' void W = PointSet.avoids W := by
  ext S
  change (∀ i, pos S.enumerate i ∉ W) ↔ Disjoint S.points W
  rw [← S.range_enumerate, Set.disjoint_left]
  exact ⟨fun h _ ⟨i,hi⟩ => hi ▸ h i, fun h i => h ⟨i,rfl⟩⟩

theorem measurable_enumerate : Measurable PointSet.enumerate := by
  change @Measurable PointSet Config _ (inferInstance : MeasurableSpace Config) PointSet.enumerate
  rw [generate_void]
  apply measurable_generateFrom
  rintro _ ⟨W,rfl⟩
  rw [PointSet.preimage_void]
  exact measurableSet_avoids W

/-- The ordinary ordered-position law of an unlabelled continuum point field. -/
def orderedFieldLaw (μ : ProbabilityMeasure PointSet) : ProbabilityMeasure Config :=
  μ.map measurable_enumerate.aemeasurable

theorem orderedFieldLaw_void (μ : ProbabilityMeasure PointSet) (W : Window) :
    (orderedFieldLaw μ : Measure Config).real (void W.carrier) =
      (μ : Measure PointSet).real (PointSet.avoids W.carrier) := by
  change (Measure.map PointSet.enumerate (μ : Measure _)).real _ = _
  rw [map_measureReal_apply measurable_enumerate (measurableSet_void W.measurable),
    PointSet.preimage_void]

theorem range_advance (x : Config) :
    range (pos (advance x)) = (fun t : ℝ => t + 1) ⁻¹' range (pos x) := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(count x : ℤ)+i, by simp [pos, advance]⟩
  · rintro ⟨i,hi⟩
    refine ⟨i-count x, ?_⟩
    change pos x ((count x : ℤ)+(i-count x)) - 1 = y
    rw [show (count x : ℤ)+(i-count x) = i by omega, hi]
    ring

theorem range_advance_iterate (x : Config) (n : ℕ) :
    range (pos (advance^[n] x)) = (fun t : ℝ => t+n) ⁻¹' range (pos x) := by
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', range_advance, ih]
    ext y
    change y + 1 + (n : ℝ) ∈ range (pos x) ↔ y + (↑(n+1) : ℝ) ∈ range (pos x)
    rw [show y + 1 + (n : ℝ) = y + (↑(n+1) : ℝ) by push_cast; ring]

/-- Physical translate of a bounded Borel window. -/
def Window.translated (W : Window) (t : ℝ) : Window where
  carrier := (fun x : ℝ => x-t) ⁻¹' W.carrier
  measurable := (measurable_id.sub_const t) W.measurable
  bounded := by
    obtain ⟨l,u,hw⟩ := W.bounded
    refine ⟨l+t,u+t,?_⟩
    intro x hx
    obtain ⟨hl,hr⟩ := hw hx
    exact ⟨by linarith, by linarith⟩

theorem preimage_void_iterate (W : Window) (n : ℕ) :
    advance^[n] ⁻¹' void W.carrier = void (W.translated n).carrier := by
  ext x
  have eq' (z : Config) (B : Set ℝ) : z ∈ void B ↔ Disjoint (range (pos z)) B := by
    rw [Set.disjoint_left]
    exact ⟨fun h _ ⟨i,hi⟩ => hi ▸ h i, fun h i => h ⟨i,rfl⟩⟩
  change advance^[n] x ∈ void W.carrier ↔ x ∈ void (W.translated n).carrier
  rw [eq',eq',range_advance_iterate,Set.disjoint_left,Set.disjoint_left]
  constructor
  · intro h t ht hw
    apply h (a := t-n) _ hw
    change t - n + n ∈ range (pos x)
    simpa using ht
  · intro h t ht hw
    apply h (a := t+n) ht
    change t+n-n ∈ W.carrier
    simpa using hw

theorem orderedFieldLaw_pair (μ : ProbabilityMeasure PointSet) (U V : Window) (n : ℕ) :
    (orderedFieldLaw μ : Measure Config).real (void U.carrier ∩ advance^[n] ⁻¹' void V.carrier) =
      (μ : Measure PointSet).real (PointSet.avoids U.carrier ∩ PointSet.avoids (V.translated n).carrier) := by
  rw [preimage_void_iterate]
  change (Measure.map PointSet.enumerate (μ : Measure _)).real _ = _
  rw [map_measureReal_apply measurable_enumerate ((measurableSet_void U.measurable).inter
    (measurableSet_void (V.translated n).measurable)), preimage_inter,
    PointSet.preimage_void, PointSet.preimage_void]

theorem PointSet.count_enumerate (S : PointSet) :
    count S.enumerate = (S.points ∩ Ioc 0 1).ncard := by
  classical
  let z := S.enumerate
  let g (j : Fin (count z)) : ℝ := pos z ((j.val : ℤ)+1)
  have hg : Injective g := by
    intro i j hij
    have he : (i.val : ℤ)+1 = (j.val : ℤ)+1 := z.property.1.injective hij
    exact Fin.ext (by omega)
  have he : range g = S.points ∩ Ioc 0 1 := by
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨?_, (mem_window_iff z j.val).2 j.isLt⟩
      rw [← S.range_enumerate]
      exact ⟨_,rfl⟩
    · rintro ⟨ht,hw⟩
      rw [← S.range_enumerate] at ht
      obtain ⟨i,rfl⟩ := ht
      have hi : 0 < i := z.property.1.lt_iff_lt.mp (z.property.2.1.trans_lt hw.1)
      let j := (i-1).toNat
      have hj : (j : ℤ)+1 = i := by dsimp [j]; omega
      have hmem : j < count z := (mem_window_iff z j).1 (hj.symm ▸ hw)
      exact ⟨⟨j,hmem⟩, show pos z ((j : ℤ)+1) = pos z i from congrArg (pos z) hj⟩
  rw [← he, ncard_range_of_injective hg]
  simp [z]

theorem orderedFieldLaw_intensity (μ : ProbabilityMeasure PointSet) :
    ∫⁻ z, (count z : ℝ≥0∞) ∂(orderedFieldLaw μ : Measure Config) =
      ∫⁻ S, ((S.points ∩ Ioc 0 1).ncard : ℝ≥0∞) ∂(μ : Measure PointSet) := by
  change ∫⁻ z, (count z : ℝ≥0∞) ∂Measure.map PointSet.enumerate (μ : Measure _) = _
  have hm : Measurable (fun z : Config => (count z : ℝ≥0∞)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp measurable_count
  rw [lintegral_map hm measurable_enumerate]
  exact lintegral_congr fun S => congrArg (fun n : ℕ => (n : ℝ≥0∞)) S.count_enumerate

end RiemannResearch.Probability.OrderedPalm
