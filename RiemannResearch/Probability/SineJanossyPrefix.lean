import RiemannResearch.Probability.SineJanossyFiniteVolume

/-! # The rational-cut laws of the sine Janossy trajectory

A common positive shift turns the signed inclusion–exclusion functional into
a difference of finite measures. The one-window void probabilities determine
this difference on every event. The resulting prefix identity holds even
before proving positivity of the individual Fredholm minors independently.
-/
noncomputable section
open Set MeasureTheory Function
open scoped Classical Topology BigOperators BoundedContinuousFunction ENNReal NNReal
namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Probability.JanossyInsertion
open RiemannResearch.Analysis.DysonFourPoint

/-- Unnormalized Lebesgue product measure in the coordinates used by the
Janossy series, including degree zero and windows of measure zero. -/
theorem tuple_volume (W : Window) (k : ℕ) :
    Measure.pi (fun _ : Fin k => volume.restrict W.carrier) =
    (ENNReal.ofReal W.length)^k • Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ)) := by
  let M : FiniteMeasure ℝ := ⟨volume.restrict W.carrier, ⟨by
    rw [Measure.restrict_apply_univ]
    obtain ⟨l,u,hw⟩ := W.bounded
    exact (measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))⟩⟩
  have hm : (M.mass : ℝ) = W.length := by
    change ((volume.restrict W.carrier) univ).toReal = volume.real W.carrier
    rw [Measure.restrict_apply_univ]; rfl
  have h (s : Set ℝ) : (volume.restrict W.carrier) s = ENNReal.ofReal W.length * (W.uniform : Measure ℝ) s := by
    rw [← hm, ENNReal.ofReal_coe_nnreal]
    change (M : Measure ℝ) s = (M.mass : ℝ≥0∞) * (M.normalize : Measure ℝ) s
    have he := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (M.self_eq_mass_mul_normalize s)
    simpa only [ENNReal.coe_mul,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using he
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,h,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]


/-- Restriction in ordinary Lebesgue coordinates, with the shell the exterior window D. -/
theorem density_restrict_volume (A D B : Window) (hd : Disjoint A.carrier D.carrier)
    (hu : A.carrier ∪ D.carrier = B.carrier) {k : ℕ} (x : Fin k → ℝ) :
    density A x = ∑' l : ℕ, (l.factorial : ℝ)⁻¹ *
      ∫ y : Fin l → ℝ, density B (Fin.append x y)
        ∂Measure.pi (fun _ : Fin l => volume.restrict D.carrier) := by
  rw [density_restrict A D B hd hu]
  apply tsum_congr
  intro l
  rw [tuple_volume,integral_smul_measure]
  have hl : 0 ≤ D.length := ENNReal.toReal_nonneg
  simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal hl,smul_eq_mul]
  ring

private def weightedSector (W : Window) (f : Tests) (k : ℕ) : Measure (Fin k → ℝ) :=
  ((k.factorial : ℝ≥0∞)⁻¹) •
    (Measure.pi (fun _ : Fin k => volume.restrict W.carrier)).withDensity
      (fun x => ENNReal.ofReal (f (pack x)))

private def VolumePositive (W : Window) (f : Tests) : Prop := ∀ k : ℕ,
  ∀ᵐ x : Fin k → ℝ ∂Measure.pi (fun _ => volume.restrict W.carrier), 0 ≤ f (pack x)

private theorem volumePositive_mono {A B : Window} (hab : A.carrier ⊆ B.carrier) {f : Tests}
    (h : VolumePositive B f) : VolumePositive A f := by
  intro k
  let E : Set (Fin k → ℝ) := univ.pi fun _ => A.carrier
  have he : (Measure.pi fun _ : Fin k => volume.restrict B.carrier).restrict E =
      Measure.pi (fun _ : Fin k => volume.restrict A.carrier) := by
    dsimp only [E]
    rw [Measure.restrict_pi_pi]
    simp only [Measure.restrict_restrict A.measurable,Set.inter_eq_left.2 hab]
  rw [← he]
  exact ae_restrict_of_ae (h k)

private theorem volumePositive_resolvent {W : Window} (h : ResolventFormula W) :
    VolumePositive W (janossyTest W) := by
  intro k
  rw [tuple_volume]
  apply Measure.ae_smul_measure
  simpa only [janossyTest_pack] using h.density_nonnegative k

private theorem weightedSector_apply_of_volume (W : Window) (f : Tests)
    (k : ℕ) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) (hf : VolumePositive W f) :
    weightedSector W f k A = ENNReal.ofReal ((W.length^k / k.factorial) *
      ∫ x in A, f (pack x) ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) := by
  have hi : Integrable (fun x : Fin k → ℝ => f (pack x))
      (Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp (continuous_pack k)).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  by_cases hz : W.length^k = 0
  · have hz' : (ENNReal.ofReal W.length)^k = 0 := by rw [← ENNReal.ofReal_pow hl,hz]; simp
    simp [weightedSector,tuple_volume,hz,hz']
  have hz' : (ENNReal.ofReal W.length)^k ≠ 0 := by
    rw [← ENNReal.ofReal_pow hl]
    exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))).ne'
  have hp := hf k
  rw [tuple_volume,Measure.ae_ennreal_smul_measure_iff hz'] at hp
  rw [weightedSector,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hA,tuple_volume,
    Measure.restrict_smul, lintegral_smul_measure, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hl, ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hp)]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ac_rfl

private theorem weightedSector_apply (W : Window) (f : Tests) (hf : ∀ s, 0 ≤ f s)
    (k : ℕ) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) :
    weightedSector W f k A = ENNReal.ofReal ((W.length^k / k.factorial) *
      ∫ x in A, f (pack x) ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) :=
  weightedSector_apply_of_volume W f k A hA (fun _ => ae_of_all _ fun _ => hf _)

private theorem summable_observation (W : Window) (f : Tests)
    (E : ∀ k : ℕ, Set (Fin k → ℝ)) :
    Summable (fun k : ℕ => (W.length^k / k.factorial) *
        ∫ x in E k, f (pack x) ∂Measure.pi (fun _ => (W.uniform : Measure ℝ))) := by
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial W.length).mul_right ‖f‖)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ W.length^k / (k.factorial : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_integral_le_of_norm_le (integrable_const ‖f‖)
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans
  rw [integral_const,smul_eq_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Measure.real,Measure.restrict_apply_univ]
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (prob_le_one (μ := Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) (s := E k))

/-- Integrating a nonnegative tuple weight over the sectors gives its
positive insertion exponential. -/
private theorem weightedSector_total_of_volume (W : Window) (f : Tests) (hf : VolumePositive W f) :
    (∑' k, weightedSector W f k univ) = ENNReal.ofReal (mass W f) := by
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  rw [mass_series]
  simp_rw [weightedSector_apply_of_volume W f _ univ MeasurableSet.univ hf, Measure.restrict_univ]
  have pos (n : ℕ) : 0 ≤ W.length^n / n.factorial *
      ∫ x : Fin n → ℝ, f (pack x) ∂Measure.pi (fun _ => (W.uniform : Measure ℝ)) := by
    by_cases hz : W.length^n = 0
    · simp [hz]
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    have hh := hf n
    rw [tuple_volume,Measure.ae_ennreal_smul_measure_iff] at hh
    · exact hh
    · rw [← ENNReal.ofReal_pow hl]
      exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))).ne'
  apply (ENNReal.ofReal_tsum_of_nonneg pos _).symm
  simpa only [Measure.restrict_univ] using summable_observation W f (fun _ => univ)

private theorem weightedSector_void_of_volume (A D B : Window) (hd : Disjoint A.carrier D.carrier)
    (hu : A.carrier ∪ D.carrier = B.carrier) (f : Tests) (hf : VolumePositive D f) :
    (∑' k, weightedSector B f k (univ.pi fun _ => A.carrierᶜ)) = ENNReal.ofReal (mass D f) := by
  rw [← weightedSector_total_of_volume D f hf]
  apply tsum_congr
  intro k
  have hdiff : A.carrierᶜ ∩ B.carrier = D.carrier := by
    rw [← hu]
    ext t
    simp only [mem_inter_iff,mem_compl_iff,mem_union]
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨fun hA => Set.disjoint_left.1 hd hA h,Or.inr h⟩⟩
  simp only [weightedSector,Measure.smul_apply,smul_eq_mul,withDensity_apply _ (MeasurableSet.univ_pi fun _ => A.measurable.compl),
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.restrict_pi_pi,
    Measure.restrict_restrict A.measurable.compl,hdiff]

/-- Replace the interior of a window by a finite set and keep the exterior
of a reference configuration. Only the interior varies. -/
private def patchPoints (W : Window) (S₀ : PointSet) (F : Set ℝ) (hF : F.Finite) : PointSet where
  points := F ∪ (S₀.points \ W.carrier)
  locallyFinite a b := (hF.union (S₀.locallyFinite a b)).subset (by
    intro t ht
    rcases ht.1 with ht' | ht'
    · exact Or.inl ht'
    · exact Or.inr ⟨ht'.1,ht.2⟩)
  above t := by
    obtain ⟨a,b,hab⟩ := W.bounded
    obtain ⟨x,hx,h⟩ := S₀.above (max t b)
    refine ⟨x,Or.inr ⟨hx,fun hW => (not_le_of_gt ((le_max_right t b).trans_lt h)) (hab hW).2⟩,
      (le_max_left t b).trans_lt h⟩
  below t := by
    obtain ⟨a,b,hab⟩ := W.bounded
    obtain ⟨x,hx,h⟩ := S₀.below (min t a)
    refine ⟨x,Or.inr ⟨hx,fun hW => (not_le_of_gt (h.trans_le (min_le_right t a))) (hab hW).1⟩,
      h.trans_le (min_le_left t a)⟩

def clipped (W : Window) (S₀ S : PointSet) : PointSet :=
  patchPoints W S₀ (S.points ∩ W.carrier) (by
    obtain ⟨l,u,hu⟩ := W.bounded
    exact (S.locallyFinite l u).subset (inter_subset_inter_right _ hu))

private def placed (W : Window) (S₀ : PointSet) {k : ℕ} (x : Fin k → ℝ) : PointSet :=
  patchPoints W S₀ (range x ∩ W.carrier) ((finite_range x).subset inter_subset_left)

private def intersectWindow (A B : Window) : Window :=
  ⟨A.carrier ∩ B.carrier,A.measurable.inter B.measurable,by
    obtain ⟨l,u,hw⟩ := A.bounded
    exact ⟨l,u,inter_subset_left.trans hw⟩⟩

private def diffWindow (B A : Window) : Window :=
  ⟨B.carrier \ A.carrier,B.measurable.diff A.measurable,by
    obtain ⟨l,u,hw⟩ := B.bounded
    exact ⟨l,u,sdiff_subset.trans hw⟩⟩

private theorem subset_void {s w u : Set ℝ} : Disjoint (s ∩ w) u ↔ Disjoint s (w ∩ u) := by
  simp only [Set.disjoint_left]
  grind

theorem measurable_clipped (W : Window) (S₀ : PointSet) : Measurable (clipped W S₀) := by
  apply measurable_generateFrom
  rintro _ ⟨U,rfl⟩
  by_cases he : Disjoint (S₀.points \ W.carrier) U.carrier
  · have h : clipped W S₀ ⁻¹' PointSet.avoids U.carrier = PointSet.avoids (intersectWindow W U).carrier := by
      ext z
      simp [clipped,he,subset_void,PointSet.avoids,intersectWindow,patchPoints,disjoint_union_left]
    rw [h]
    exact measurableSet_avoids _
  · have h : clipped W S₀ ⁻¹' PointSet.avoids U.carrier = ∅ := by
      ext z
      simp [clipped,patchPoints,PointSet.avoids,disjoint_union_left,he]
    rw [h]
    exact MeasurableSet.empty

private theorem placed_preimage (W U : Window) (S₀ : PointSet) (k : ℕ) :
    (@placed W S₀ k) ⁻¹' PointSet.avoids U.carrier =
      if Disjoint (S₀.points \ W.carrier) U.carrier then univ.pi (fun _ => (W.carrier ∩ U.carrier)ᶜ)
      else ∅ := by
  classical
  split <;> rename_i he <;> ext x
  · change (Disjoint ((range x ∩ W.carrier) ∪ (S₀.points \ W.carrier)) U.carrier) ↔ _
    simp only [disjoint_union_left,he,and_true,subset_void,Set.disjoint_left,Set.mem_range,
      Set.mem_univ_pi,Set.mem_compl_iff]
    grind
  · change (Disjoint ((range x ∩ W.carrier) ∪ (S₀.points \ W.carrier)) U.carrier) ↔ False
    simp [disjoint_union_left,he]

private theorem measurable_placed (W : Window) (S₀ : PointSet) (k : ℕ) : Measurable (@placed W S₀ k) := by
  apply measurable_generateFrom
  rintro _ ⟨U,rfl⟩
  rw [placed_preimage]
  split
  · exact MeasurableSet.univ_pi fun _ => (W.measurable.inter U.measurable).compl
  · exact MeasurableSet.empty


private def localLaw (W : Window) (f : Tests) (S₀ : PointSet) : Measure PointSet :=
  Measure.sum fun k => (weightedSector W f k).map (@placed W S₀ k)

private theorem localLaw_apply (W : Window) (f : Tests) (hf : ∀ s, 0 ≤ f s) (S₀ : PointSet)
    {E : Set PointSet} (hE : MeasurableSet E) :
    localLaw W f S₀ E = ENNReal.ofReal (∑' k : ℕ, W.length^k / k.factorial *
      ∫ x in placed W S₀ ⁻¹' E, f (pack x) ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) := by
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  simp only [localLaw,Measure.sum_apply _ hE,Measure.map_apply (measurable_placed W S₀ _) hE,
    weightedSector_apply W f hf _ _ ((measurable_placed W S₀ _) hE)]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (by positivity) (integral_nonneg fun _ => hf _)) (summable_observation ..)).symm

private theorem localLaw_finite (W : Window) (f : Tests) (hf : ∀ s, 0 ≤ f s) (S₀ : PointSet) :
    IsFiniteMeasure (localLaw W f S₀) := ⟨by rw [localLaw_apply W f hf _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

private theorem localLaw_real (W : Window) (f : Tests) (hf : ∀ s, 0 ≤ f s) (S₀ : PointSet)
    {E : Set PointSet} (hE : MeasurableSet E) :
    (localLaw W f S₀).real E = ∑' k : ℕ, W.length^k / k.factorial *
      ∫ x in placed W S₀ ⁻¹' E, f (pack x) ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ)) := by
  have hl : 0 ≤ W.length := ENNReal.toReal_nonneg
  rw [Measure.real,localLaw_apply W f hf _ hE, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (integral_nonneg fun _ => hf _)

private theorem localLaw_void_of_volume (W U : Window) (f : Tests) (hf : VolumePositive W f) (S₀ : PointSet) :
    localLaw W f S₀ (PointSet.avoids U.carrier) = if Disjoint (S₀.points \ W.carrier) U.carrier
      then ENNReal.ofReal (mass (diffWindow W (intersectWindow W U)) f) else 0 := by
  classical
  let A := intersectWindow W U
  let D := diffWindow W A
  have hd : Disjoint A.carrier D.carrier := Set.disjoint_sdiff_right
  have hu : A.carrier ∪ D.carrier = W.carrier := Set.union_sdiff_cancel (show A.carrier ⊆ W.carrier from inter_subset_left)
  rw [localLaw, Measure.sum_apply _ (measurableSet_avoids U)]
  simp_rw [Measure.map_apply (measurable_placed W S₀ _) (measurableSet_avoids U),placed_preimage]
  split <;> rename_i h
  · exact weightedSector_void_of_volume A D W hd hu f (volumePositive_mono sdiff_subset hf)
  · simp [h]

private theorem localLaw_void (W U : Window) (f : Tests) (hf : ∀ s, 0 ≤ f s) (S₀ : PointSet) :
    localLaw W f S₀ (PointSet.avoids U.carrier) = if Disjoint (S₀.points \ W.carrier) U.carrier
      then ENNReal.ofReal (mass (diffWindow W (intersectWindow W U)) f) else 0 :=
  localLaw_void_of_volume W U f (fun _ => ae_of_all _ fun _ => hf _) S₀

/-- Bounded-window law from the local resolvent minors. The fixed exterior
only supplies labels and does not enter observations inside the window. -/
def finiteWindowLaw (W : Window) (h : ResolventFormula W) (S₀ : PointSet) :
    ProbabilityMeasure PointSet := by
  refine ⟨localLaw W (janossyTest W) S₀,⟨?_⟩⟩
  rw [localLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (measurable_placed W S₀ _) MeasurableSet.univ,preimage_univ]
  rw [weightedSector_total_of_volume W _ (volumePositive_resolvent h),mass_series]
  simp only [janossyTest_pack,density_normalization,ENNReal.ofReal_one]

theorem finiteWindowLaw_void (W : Window) (h : ResolventFormula W) (S₀ : PointSet)
    (U : Window) (hU : U.carrier ⊆ W.carrier) :
    (finiteWindowLaw W h S₀ : Measure PointSet).real (PointSet.avoids U.carrier) =
      windowSeries U.uniform U.length := by
  have hd : Disjoint (S₀.points \ W.carrier) U.carrier :=
    Set.disjoint_left.2 fun _ hx ht => hx.2 (hU ht)
  have eqA : intersectWindow W U = U := by
    have extW {X Y : Window} (h : X.carrier = Y.carrier) : X = Y := by
      cases X; cases Y; congr
    exact extW (Set.inter_eq_right.2 hU)
  let D := diffWindow W U
  have dis : Disjoint U.carrier D.carrier := Set.disjoint_sdiff_right
  have un : U.carrier ∪ D.carrier = W.carrier := Set.union_sdiff_cancel hU
  have hh := localLaw_void_of_volume W U (janossyTest W) (volumePositive_resolvent h) S₀
  rw [if_pos hd,eqA,mass_restrict U D W dis un] at hh
  change (localLaw W (janossyTest W) S₀ (PointSet.avoids U.carrier)).toReal = _
  rw [hh,ENNReal.toReal_ofReal]
  rw [← mass_restrict U D W dis un,mass_series]
  apply tsum_nonneg
  intro k
  have hv := volumePositive_mono (A := D) (B := W) sdiff_subset (volumePositive_resolvent h) k
  have hl : 0 ≤ D.length := ENNReal.toReal_nonneg
  by_cases hz : D.length^k = 0
  · simp [hz]
  have hscalar : (ENNReal.ofReal D.length)^k ≠ 0 := by
    rw [← ENNReal.ofReal_pow hl]
    exact (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))).ne'
  rw [tuple_volume,Measure.ae_ennreal_smul_measure_iff hscalar] at hv
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae hv)

private theorem clipped_preimage (W U : Window) (S₀ : PointSet) :
    clipped W S₀ ⁻¹' PointSet.avoids U.carrier = if Disjoint (S₀.points \ W.carrier) U.carrier
      then PointSet.avoids (intersectWindow W U).carrier else ∅ := by
  classical
  split <;> rename_i he <;> ext z <;>
    simp [clipped,patchPoints,PointSet.avoids,disjoint_union_left,he,subset_void,intersectWindow]

private theorem void_system :
    IsPiSystem (range (fun U : Window => PointSet.avoids U.carrier)) := by
  rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _
  obtain ⟨a,b,ha⟩ := A.bounded
  obtain ⟨c,d,hb⟩ := B.bounded
  refine ⟨⟨A.carrier ∪ B.carrier,A.measurable.union B.measurable,min a c,max b d,?_⟩,?_⟩
  · rintro t (ht|ht)
    · exact ⟨(min_le_left ..).trans (ha ht).1,(ha ht).2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans (hb ht).1,(hb ht).2.trans (le_max_right ..)⟩
  · ext S; simp [PointSet.avoids,disjoint_union_right]

/-- These local probability measures are themselves projectively consistent.
The same deterministic exterior is used on both sides. -/
theorem finiteWindowLaw_clip {A B : Window} (hAB : A.carrier ⊆ B.carrier)
    (hA : ResolventFormula A) (hB : ResolventFormula B) (S₀ : PointSet) :
    (finiteWindowLaw B hB S₀ : Measure PointSet).map (clipped A S₀) =
      (finiteWindowLaw A hA S₀ : Measure PointSet) := by
  let M := finiteWindowLaw B hB S₀
  letI : IsProbabilityMeasure ((M : Measure PointSet).map (clipped A S₀)) :=
    Measure.isProbabilityMeasure_map (measurable_clipped A S₀).aemeasurable
  change (M : Measure PointSet).map (clipped A S₀) = _
  apply ext_of_generate_finite _ rfl void_system _ (by simp)
  rintro _ ⟨U,rfl⟩
  rw [Measure.map_apply (measurable_clipped A S₀) (measurableSet_avoids U),clipped_preimage]
  change _ = localLaw A (janossyTest A) S₀ _
  rw [localLaw_void_of_volume A U _ (volumePositive_resolvent hA)]
  split <;> rename_i he
  · let C := intersectWindow A U
    let D := diffWindow A C
    have hc : C.carrier ⊆ A.carrier := inter_subset_left
    have h := finiteWindowLaw_void B hB S₀ C (hc.trans hAB)
    rw [mass_restrict C D A Set.disjoint_sdiff_right (Set.union_sdiff_cancel hc),← h]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · simp

/-- Identify a signed box integral on every measurable event from the void
probabilities alone. Adding a common constant to the density allows the
uniqueness argument to use ordinary finite positive measures. -/
private theorem local_observation {ν : ProbabilityMeasure PointSet} (W : Window)
    (hm : ∀ A : Window, A.carrier ⊆ W.carrier →
      (ν : Measure PointSet).real (PointSet.avoids A.carrier) = windowSeries A.uniform A.length) (S₀ : PointSet) {E : Set PointSet} (hE : MeasurableSet E) :
    ((ν : Measure PointSet).map (clipped W S₀)).real E = ∑' k : ℕ, W.length^k / k.factorial *
      ∫ x in placed W S₀ ⁻¹' E, density W x ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ)) := by
  classical
  let F := janossyTest W
  let G : Tests := BoundedContinuousFunction.const _ ‖F‖
  have g₀ (s : Bag) : 0 ≤ G s := by change 0 ≤ ‖F‖; exact norm_nonneg _
  have g₁ (s : Bag) : 0 ≤ (F+G) s := by
    change 0 ≤ F s + ‖F‖
    linarith [F.neg_norm_le_apply s]
  letI := localLaw_finite W G g₀ S₀
  letI := localLaw_finite W (F+G) g₁ S₀
  let P := (ν : Measure PointSet).map (clipped W S₀)
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map (measurable_clipped W S₀).aemeasurable
  have eqU (U : Window) : localLaw W (F+G) S₀ (PointSet.avoids U.carrier) =
      (P + localLaw W G S₀) (PointSet.avoids U.carrier) := by
    rw [Measure.add_apply, localLaw_void W U _ g₁,localLaw_void W U _ g₀]
    change _ = (Measure.map (clipped W S₀) (ν : Measure PointSet)) _ + _
    rw [Measure.map_apply (measurable_clipped W S₀) (measurableSet_avoids U),clipped_preimage]
    split <;> rename_i he
    · try simp only [if_pos he]
      let A := intersectWindow W U
      let D := diffWindow W A
      have hd : Disjoint A.carrier D.carrier := Set.disjoint_sdiff_right
      have hu : A.carrier ∪ D.carrier = W.carrier := Set.union_sdiff_cancel (show A.carrier ⊆ _ from inter_subset_left)
      have hA : (ν : Measure PointSet).real (PointSet.avoids A.carrier) = windowSeries A.uniform A.length :=
        hm A inter_subset_left
      have hF : mass D F = (ν : Measure PointSet).real (PointSet.avoids A.carrier) :=
        (mass_restrict A D W hd hu).trans hA.symm
      have hsum : mass D (F+G) = mass D F + mass D G := by simp [mass]
      change ENNReal.ofReal (mass D (F+G)) = (ν : Measure PointSet) (PointSet.avoids A.carrier) + _
      have hD : 0 ≤ D.length := ENNReal.toReal_nonneg
      have hn : 0 ≤ mass D G := by
        rw [mass_series]
        exact tsum_nonneg fun k => mul_nonneg (by positivity) (integral_nonneg fun _ => g₀ _)
      rw [hsum,hF,ENNReal.ofReal_add measureReal_nonneg hn, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [he]
  have eqM : localLaw W (F+G) S₀ = P + localLaw W G S₀ := by
    apply ext_of_generate_finite _ rfl void_system _ ?_
    · rintro _ ⟨U,rfl⟩; exact eqU U
    · let U : Window := ⟨∅,MeasurableSet.empty,0,0,empty_subset _⟩
      simpa [U,PointSet.avoids] using eqU U
  have h := congrArg (fun M : Measure PointSet => M.real E) eqM
  change ((localLaw W (F+G) S₀) E).toReal = ((P + localLaw W G S₀) E).toReal at h
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  change (localLaw W (F+G) S₀).real E = P.real E + (localLaw W G S₀).real E at h
  rw [localLaw_real W _ g₁ _ hE, localLaw_real W _ g₀ _ hE] at h
  rw [← sub_eq_iff_eq_add] at h
  rw [← h, ← Summable.tsum_sub (summable_observation W (F+G) _) (summable_observation W G _)]
  apply tsum_congr
  intro k
  rw [← mul_sub]
  congr 1
  have hi (f : Tests) : Integrable (fun x : Fin k → ℝ => f (pack x))
      (Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp (continuous_pack k)).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  rw [← integral_sub (hi _).integrableOn (hi _).integrableOn]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [F,janossyTest_pack]

private theorem box_contains_cuts {m i : ℕ} (hi : i < m) :
    Ioc 0 ((query i).2 : ℝ) ⊆ (box m).carrier ∧ Ioc ((query i).2 : ℝ) 0 ⊆ (box m).carrier := by
  let a := fun j : ℕ => |((query j).2 : ℝ)|
  have hsum : a i ≤ ∑ j ∈ Finset.range m, a j :=
    Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)
  have h₁ := le_abs_self ((query i).2 : ℝ)
  have h₂ := neg_abs_le ((query i).2 : ℝ)
  change |((query i).2 : ℝ)| ≤ ∑ j ∈ Finset.range m, a j at hsum
  change _ ⊆ Ioc (-(1 + ∑ j ∈ Finset.range m, a j)) (1 + ∑ j ∈ Finset.range m, a j) ∧ _
  constructor <;> intro t ht <;> change _ < t ∧ t ≤ _ <;> rcases ht with ⟨ht,ht'⟩ <;>
    constructor <;> linarith [abs_nonneg ((query i).2 : ℝ)]

private theorem patch_inter (Y Z W I : Set ℝ) (hi : I ⊆ W) :
    ((Y ∩ W) ∪ (Z \ W)) ∩ I = Y ∩ I := by
  ext t
  simp only [mem_inter_iff,mem_union,Set.mem_sdiff]
  grind

/-- All prefix probabilities of the ordered field follow from its one-window
void identities, via the signed local Janossy law. -/
theorem prefixWeight_eq_local {ν : ProbabilityMeasure PointSet} (m : ℕ) (b : ℕ → Bool)
    (hm : ∀ A : Window, A.carrier ⊆ (box m).carrier →
      (ν : Measure PointSet).real (PointSet.avoids A.carrier) = windowSeries A.uniform A.length) :
    (ν : Measure PointSet).real ((code ∘ PointSet.enumerate) ⁻¹' prefixEvent m b) = prefixWeight m b := by
  classical
  let W := box m
  let S₀ : PointSet := Classical.choice (nonempty_of_isProbabilityMeasure (ν : Measure PointSet))
  let E := (code ∘ PointSet.enumerate) ⁻¹' prefixEvent m b
  have hE : MeasurableSet E :=
    (measurable_code.comp measurable_enumerate) (measurable_prefix m b)
  have hclip : clipped W S₀ ⁻¹' E = E := by
    ext S
    have bit (i : ℕ) (hi : i < m) :
        code (clipped W S₀ S).enumerate i = code S.enumerate i := by
      apply decide_eq_decide.mpr
      rw [position_le_iff_cut_count,position_le_iff_cut_count,
        PointSet.range_enumerate,PointSet.range_enumerate]
      change (if _ then _ ≤ (((S.points ∩ W.carrier) ∪ (S₀.points \ W.carrier)) ∩ _).ncard
        else (((S.points ∩ W.carrier) ∪ (S₀.points \ W.carrier)) ∩ _).ncard ≤ _) ↔ _
      rw [patch_inter _ _ _ _ (box_contains_cuts hi).1,patch_inter _ _ _ _ (box_contains_cuts hi).2]
    exact forall₂_congr fun i hi => by simp only [Function.comp_apply,bit i hi]
  have H := local_observation W hm S₀ hE
  rw [map_measureReal_apply (measurable_clipped W S₀) hE,hclip] at H
  change (ν : Measure PointSet).real E = _
  rw [H]
  apply tsum_congr
  intro k
  congr 1
  rw [← integral_indicator ((measurable_placed W S₀ k) hE)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : Injective x
  · have bit (i : ℕ) (hi : i < m) : testBit x i = code (placed W S₀ x).enumerate i := by
      apply testBit_eq_code_of_local x hx
      all_goals rw [PointSet.range_enumerate]
      · exact (patch_inter _ _ _ _ (box_contains_cuts hi).1).symm
      · exact (patch_inter _ _ _ _ (box_contains_cuts hi).2).symm
    have he : x ∈ placed W S₀ ⁻¹' E ↔ ∀ i < m, testBit x i = b i :=
      forall₂_congr fun i hi => by simp only [Function.comp_apply,bit i hi]
    simp only [Set.indicator, he, W]
  · unfold Injective at hx
    push Not at hx
    obtain ⟨i,j,he,hn⟩ := hx
    have hz := density_zero_of_collision W hn he
    change density (box m) x = 0 at hz
    simp [Set.indicator,W,hz]


private theorem box_mono {m n : ℕ} (h : m ≤ n) : (box m).carrier ⊆ (box n).carrier := by
  let f (i : ℕ) := |((query i).2 : ℝ)|
  have hs : ∑ i ∈ Finset.range m, f i ≤ ∑ i ∈ Finset.range n, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => abs_nonneg _)
  change Ioc (-(1 + ∑ i ∈ Finset.range m, f i)) (1 + ∑ i ∈ Finset.range m, f i) ⊆
    Ioc (-(1 + ∑ i ∈ Finset.range n, f i)) (1 + ∑ i ∈ Finset.range n, f i)
  exact Ioc_subset_Ioc (by linarith) (by linarith)

/-- A single finite box with its resolvent data realizes all prefixes
through N, including all zero-weight branches. -/
theorem finite_prefix_law (N : ℕ) (h : ResolventFormula (box N)) :
    ∃ μ : ProbabilityMeasure (ℕ → Bool), ∀ m, m ≤ N → ∀ b,
      (μ : Measure (ℕ → Bool)).real (prefixEvent m b) = prefixWeight m b := by
  let S₀ := (Classical.choice (nonempty_of_isProbabilityMeasure (positionLaw : Measure Config))).pointSet
  let ν := finiteWindowLaw (box N) h S₀
  let f := code ∘ PointSet.enumerate
  have hf : Measurable f := measurable_code.comp measurable_enumerate
  refine ⟨ν.map hf.aemeasurable,fun m hm b => ?_⟩
  change ((ν : Measure PointSet).map f).real _ = _
  rw [map_measureReal_apply hf (measurable_prefix m b)]
  exact prefixWeight_eq_local m b fun A hA => finiteWindowLaw_void _ h S₀ _ (hA.trans (box_mono hm))

/-- The two possible next bits partition each finite-volume Janossy weight. -/
theorem prefixWeight_split (m : ℕ) (h : ResolventFormula (box (m+1))) (b : ℕ → Bool) :
    prefixWeight m b = prefixWeight (m+1) (Function.update b m true) +
      prefixWeight (m+1) (Function.update b m false) := by
  obtain ⟨μ,hμ⟩ := finite_prefix_law (m+1) h
  rw [← hμ m (by omega),← hμ _ le_rfl,← hμ _ le_rfl]
  have hu : prefixEvent (m+1) (Function.update b m true) ∪
      prefixEvent (m+1) (Function.update b m false) = prefixEvent m b := by
    rw [prefix_update,prefix_update]
    ext d; cases hd : d m <;> simp [hd]
  have hd : Disjoint (prefixEvent (m+1) (Function.update b m true))
      (prefixEvent (m+1) (Function.update b m false)) := by
    rw [prefix_update,prefix_update,Set.disjoint_left]
    exact fun d ht hf => Bool.noConfusion (ht.2.symm.trans hf.2)
  simp only [Measure.real,← hu,measure_union hd (measurable_prefix _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Under finite-box positivity in resolvent form, the unconditioned raw
trajectory has exactly the Janossy prefix probabilities. -/
theorem trajectory_hasPrefixWeights_of_resolvent (h : ∀ n, ResolventFormula (box n)) :
    HasPrefixWeights (trajectory : Measure (ℕ → Bool)) := by
  intro m b
  obtain ⟨μ,hμ⟩ := finite_prefix_law m (h m)
  have H (i : ℕ) (hi : i ≤ m) (d : ℕ → Bool) :
      (μ : Measure (ℕ → Bool)) (prefixEvent i d) = ENNReal.ofReal (prefixWeight i d) := by
    rw [← hμ i hi d]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  trans (μ : Measure _) (prefixEvent m b)
  · cases m with
    | zero => simp [prefixEvent]
    | succ n =>
      exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
        (trajectory_prefix_of_finite (μ : Measure _) _ H n b le_rfl)
  · exact H _ le_rfl b

/-- info: 'RiemannResearch.Probability.OrderedPalm.Janossy.trajectory_hasPrefixWeights_of_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trajectory_hasPrefixWeights_of_resolvent

theorem hasPrefixWeights_of_single_void {ν : ProbabilityMeasure PointSet}
    (hm : ∀ W : Window, (ν : Measure PointSet).real (PointSet.avoids W.carrier) =
      windowSeries W.uniform W.length) : HasPrefixWeights ((orderedFieldLaw ν : Measure Config).map code) := by
  intro m b
  rw [Measure.map_apply measurable_code (measurable_prefix m b)]
  change (Measure.map PointSet.enumerate (ν : Measure PointSet)) _ = _
  rw [Measure.map_apply measurable_enumerate (measurable_code (measurable_prefix m b))]
  rw [← prefixWeight_eq_local (ν := ν) m b (fun A _ => hm A)]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem hasPrefixWeights_of_countMoments {ν : ProbabilityMeasure PointSet} (hm : SineCountMoments ν) :
    HasPrefixWeights ((orderedFieldLaw ν : Measure Config).map code) :=
  hasPrefixWeights_of_single_void fun W =>
    (orderedFieldLaw_void ν W).symm.trans ((orderedFieldLaw_spec hm).1.single W)

/-- A single-window void law identifies the fixed decoded trajectory even
when the ordinary probability is supplied directly on ordered positions. -/
theorem positionLaw_eq_of_single_void (P : ProbabilityMeasure Config)
    (h : ∀ W : Window, (P : Measure Config).real (void W.carrier) = windowSeries W.uniform W.length) :
    positionLaw = P := by
  let ν := P.map measurable_pointSet.aemeasurable
  have hν (W : Window) : (ν : Measure PointSet).real (PointSet.avoids W.carrier) =
      windowSeries W.uniform W.length := by
    change ((P : Measure Config).map Config.pointSet).real _ = _
    rw [map_measureReal_apply measurable_pointSet (measurableSet_avoids W)]
    have he : Config.pointSet ⁻¹' PointSet.avoids W.carrier = void W.carrier := by
      ext z
      change Disjoint (range (pos z)) W.carrier ↔ ∀ j, pos z j ∉ W.carrier
      simp [Set.disjoint_left]
    rw [he,h]
  have hinv (z : Config) : z.pointSet.enumerate = z := by
    apply code_injective
    funext i
    apply decide_eq_decide.mpr
    rw [position_le_iff_cut_count,position_le_iff_cut_count,PointSet.range_enumerate]
    rfl
  rw [positionLaw_eq_of_prefixWeights (orderedFieldLaw ν) (hasPrefixWeights_of_single_void hν)]
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure Config).map Config.pointSet).map PointSet.enumerate = _
  rw [Measure.map_map measurable_enumerate measurable_pointSet,
    show PointSet.enumerate ∘ Config.pointSet = id from funext hinv,Measure.map_id]

theorem positionLaw_spec (h : SineProcessExists) : SineVoidLaw (positionLaw : Measure Config) ∧
    (∫⁻ z, (count z : ℝ≥0∞) ∂(positionLaw : Measure Config)) = 1 := by
  rw [positionLaw_eq_of_single_void (ordinarySine h) (ordinarySine_spec h).1.single]
  exact ordinarySine_spec h

/-- The prescribed probability satisfies the three ordered-field identities
from the continuum factorial moments. -/
theorem positionLaw_spec_of_countMoments {μ : ProbabilityMeasure PointSet}
    (hm : SineCountMoments μ) :
    SineVoidLaw (positionLaw : Measure Config) ∧
      (∫⁻ z, (count z : ℝ≥0∞) ∂(positionLaw : Measure Config)) = 1 := by
  rw [positionLaw_eq_of_prefixWeights (orderedFieldLaw μ) (hasPrefixWeights_of_countMoments hm)]
  exact orderedFieldLaw_spec hm

/-- info: 'RiemannResearch.Probability.OrderedPalm.Janossy.positionLaw_spec_of_countMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positionLaw_spec_of_countMoments

/-- Campbell Palm positions for the fixed Janossy probability, with the unit
intensity certificate obtained from the continuum count and box formulas. -/
def palmPositions (h : SineProcessExists) : ProbabilityMeasure (ℤ → ℝ) :=
  OrderedPalm.positionLaw (positionLaw : Measure Config) (positionLaw_spec h).2

end RiemannResearch.Probability.OrderedPalm.Janossy
