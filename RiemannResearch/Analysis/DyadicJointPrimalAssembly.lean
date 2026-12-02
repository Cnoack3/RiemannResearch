import RiemannResearch.Analysis.DyadicJointBinTransport
import RiemannResearch.Analysis.DyadicBinSmoothing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import RiemannResearch.Analysis.DyadicRankMixture
import RiemannResearch.Analysis.DyadicAngularCoupling

/-!
# From conditional angular plans to the actual dyadic primal coupling
The source marginals here are restrictions of the counting law of the
actual labelled zeros. Empty height bins have weight zero.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped NNReal ENNReal BigOperators Topology
namespace RiemannResearch.Analysis.ActualDyadicJointLaws
open DyadicZeroWasserstein PrimeTorusHaar DyadicRankMixture ActualZeroOrdinate MontgomeryLocalMass

private def edge (G i : ℕ) : ℝ := (i : ℝ) / G

def actualSourceBin (P : Finset ℕ) {G : ℕ} (b : Fin G) : Set (Space P) :=
  (fun x : Space P => x.2.1) ⁻¹' Ioc (edge G b.val) (edge G (b.val + 1))

def actualRankHeight (U : ℝ) {G : ℕ} (b : Fin G) : Measure ℝ :=
  volume.restrict (Ioc (relativeHeightRank U (edge G b.val))
    (relativeHeightRank U (edge G (b.val + 1))))

instance {U : ℝ} {G : ℕ} (b : Fin G) : IsFiniteMeasure (actualRankHeight U b) :=
  ⟨by simp [actualRankHeight, Real.volume_Ioc]⟩

/-- The observed triple attached to each occurrence in the dyadic multiset. -/
def actualObservedPoint (P : Finset ℕ) (a : P → ℝ) (U : ℝ) (i : Occ U) : Space P :=
  (i.1.val.re, height U i.1.val.im, DyadicBinSmoothing.scaleAngle a i.1.val.im)

/-- Each occurrence of the same ordinate retains its own label inside the bin. -/
def actualBinOccurrences (U : ℝ) {G : ℕ} (b : Fin G) : Finset (Occ U) :=
  DyadicBinSmoothing.physicalBin U (edge G b.val) (edge G (b.val + 1))

/-- Restriction of the actual law keeps precisely the labelled atoms of the
physical bin, each with the original window weight. -/
theorem actualSourceBin_restrict_atoms (P : Finset ℕ) (a : P → ℝ) (U : ℝ)
    {G : ℕ} (b : Fin G) :
    (scaleLaw P a U).restrict (actualSourceBin P b) =
      (Ncount U (2 * U) : ℝ≥0∞)⁻¹ •
        ∑ i ∈ actualBinOccurrences U b, Measure.dirac (actualObservedPoint P a U i) := by
  classical
  have hB : MeasurableSet (actualSourceBin P b) :=
    (show Measurable (fun x : Space P => x.2.1) by fun_prop) measurableSet_Ioc
  ext s hs
  rw [Measure.restrict_apply hs]
  change (((Ncount U (2 * U) : ℝ≥0∞)⁻¹ •
    ∑ i : Occ U, Measure.dirac (actualObservedPoint P a U i)) (s ∩ actualSourceBin P b)) = _
  rw [Measure.smul_apply, Measure.smul_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  rw [actualBinOccurrences, DyadicBinSmoothing.physicalBin, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ (hs.inter hB), Measure.dirac_apply' _ hs]
  by_cases hi : actualObservedPoint P a U i ∈ actualSourceBin P b
  · have hb : height U i.1.val.im ∈ Ioc (edge G b.val) (edge G (b.val + 1)) := hi
    by_cases hS : actualObservedPoint P a U i ∈ s <;> simp [hb,hi,hS]
  · have hb : height U i.1.val.im ∉ Ioc (edge G b.val) (edge G (b.val + 1)) := hi
    by_cases hS : actualObservedPoint P a U i ∈ s <;> simp [hb,hi,hS]

/-- The unnormalized rank weight is the fraction of occurrence labels in its bin. -/
theorem actualRankHeight_atoms_weight {U : ℝ} (hu : 0 < U) (hn : 0 < Ncount U (2 * U))
    {G : ℕ} (b : Fin G) :
    actualRankHeight U b univ =
      (Ncount U (2 * U) : ℝ≥0∞)⁻¹ * ((actualBinOccurrences U b).card : ℝ≥0∞) := by
  let l := edge G b.val
  let r := edge G (b.val + 1)
  have hG : (0 : ℝ) < G := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  have hr : r ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hG.le,(div_le_iff₀ hG).2 ?_⟩
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt b.isLt
  have hlr : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b.val) hG.le
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hG.le, hlr.trans hr.2⟩
  have hm : 0 < mass U := by unfold mass; exact_mod_cast hn
  change (volume.restrict (Ioc (relativeHeightRank U l) (relativeHeightRank U r))) univ =
    (Ncount U (2 * U) : ℝ≥0∞)⁻¹ * ((DyadicBinSmoothing.physicalBin U l r).card : ℝ≥0∞)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    ← DyadicBinSmoothing.binWeight_eq_rank_increment hu hl hr hlr,
    DyadicBinSmoothing.binWeight, ENNReal.ofReal_div_of_pos hm]
  simp [mass,div_eq_mul_inv,mul_comm]

/-- The height weight used by the Bochner angular integral is the same real
window-normalized weight used in the Fourier density estimate. -/
theorem actualRankHeight_toReal {U : ℝ} (hu : 0 < U) (hn : 0 < Ncount U (2 * U))
    {G : ℕ} (b : Fin G) :
    (actualRankHeight U b univ).toReal =
      DyadicBinSmoothing.binWeight U ((b.val : ℝ) / G) (((b.val : ℝ) + 1) / G) := by
  rw [actualRankHeight_atoms_weight hu hn b, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [DyadicBinSmoothing.binWeight,actualBinOccurrences,edge,mass,div_eq_mul_inv,mul_comm]

/-- Drawing a uniform target height in the bin's rank interval is exactly the
mixture of its equal-width chronological occurrence intervals. Tied heights
occupy consecutive ranks and each copy contributes one interval. -/
theorem actualRankHeight_eq_occurrence_intervals {U : ℝ} (hu : 0 < U) {G : ℕ} (b : Fin G) :
    let start := relativeHeightRank U ((b.val : ℝ)/G)
    actualRankHeight U b = ∑ k ∈ Finset.range (actualBinOccurrences U b).card,
      volume.restrict (Ioc (start + (k:ℝ)/mass U) (start + ((k+1:ℕ):ℝ)/mass U)) := by
  let l := edge G b.val
  let r := edge G (b.val+1)
  let q := fun k : ℕ => relativeHeightRank U l + (k:ℝ)/mass U
  have hm : 0 ≤ mass U := Nat.cast_nonneg _
  have hmono : Monotone q := fun i j hij =>
    add_le_add (le_refl (relativeHeightRank U l)) (div_le_div_of_nonneg_right (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) hm)
  have hg : (0:ℝ) < G := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hg.le,(div_le_one hg).2 (by exact_mod_cast b.isLt)⟩
  have hlr : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b.val) hg.le
  have hl : l ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hg.le,hlr.trans hr.2⟩
  have hw := DyadicBinSmoothing.binWeight_eq_rank_increment hu hl hr hlr
  have hlast : q (actualBinOccurrences U b).card = relativeHeightRank U r := by
    change relativeHeightRank U l + DyadicBinSmoothing.binWeight U l r = _
    rw [hw]
    ring
  change volume.restrict (Ioc (relativeHeightRank U l) (relativeHeightRank U r)) =
    ∑ k ∈ Finset.range (actualBinOccurrences U b).card, volume.restrict (Ioc (q k) (q (k+1)))
  rw [rank_intervals_sum q hmono, hlast]
  simp [q]

/-- The physical source restriction has exactly the mass of its target rank interval. -/
theorem actualSourceBin_mass (P : Finset ℕ) (a : P → ℝ) {U : ℝ} (hu : 0 < U)
    (hn : 0 < Ncount U (2 * U)) {G : ℕ} (b : Fin G) :
    (scaleLaw P a U) (actualSourceBin P b) = actualRankHeight U b univ := by
  have h := congrArg (fun m : Measure (Space P) => m univ) (actualSourceBin_restrict_atoms P a U b)
  rw [actualRankHeight_atoms_weight hu hn b]
  simpa [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul] using h

/-- On a nonempty bin, multiply its equal-weight labelled angular-plan source
by the rank interval mass to recover the original empirical restriction. -/
theorem actualBin_equal_atomWeights_firstMarginal (P : Finset ℕ) (a : P → ℝ) {U : ℝ}
    (hu : 0 < U) (hn : 0 < Ncount U (2 * U)) {G : ℕ} (b : Fin G)
    (hb : (actualBinOccurrences U b).card ≠ 0) :
    actualRankHeight U b univ •
        (∑ i ∈ actualBinOccurrences U b,
          (((((actualBinOccurrences U b).card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
            Measure.dirac (actualObservedPoint P a U i))) =
      (scaleLaw P a U).restrict (actualSourceBin P b) := by
  have hc : ((actualBinOccurrences U b).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hc' : ((actualBinOccurrences U b).card : ℝ≥0) ≠ 0 := by exact_mod_cast hb
  rw [ENNReal.coe_inv hc', ← Finset.smul_sum, actualRankHeight_atoms_weight hu hn b,
    actualSourceBin_restrict_atoms, smul_smul]
  simp [mul_assoc,ENNReal.mul_inv_cancel hc (by simp)]

private theorem sum_fin_measure {X I : Type*} [MeasurableSpace X] [Fintype I]
    (m : I → Measure X) : Measure.sum m = ∑ i, m i := by
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.finsetSum_apply, tsum_fintype]

private theorem map_sum' {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : I → Measure X) (f : X → Y) (hf : Measurable f) :
    (Measure.sum m).map f = Measure.sum (fun i => (m i).map f) := by
  ext s hs
  simp [Measure.map_apply hf hs, Measure.sum_apply _ hs, Measure.sum_apply _ (hf hs)]

theorem actualRankHeight_sum {U : ℝ} {G : ℕ} (hu : 0 ≤ U)
    (hn : 0 < Ncount U (2 * U)) (hG : 0 < G) :
    (Measure.sum (fun b : Fin G => actualRankHeight U b)) = unif := by
  rw [sum_fin_measure]
  simpa [actualRankHeight, edge, ← Fin.sum_univ_eq_sum_range] using
    sum_rankBin_target_measures hu hn hG

private theorem source_height_ae (P : Finset ℕ) (a : P → ℝ) {U : ℝ} (hu : 0 < U) :
    ∀ᵐ x ∂scaleLaw P a U, x.2.1 ∈ Ioc (0 : ℝ) 1 := by
  let B : Set (Space P) := {x | ¬ x.2.1 ∈ Ioc (0 : ℝ) 1}
  have hB : MeasurableSet B :=
    ((show Measurable (fun x : Space P => x.2.1) by fun_prop) measurableSet_Ioc).compl
  apply ae_iff.2
  change scaleLaw P a U B = 0
  rw [scaleLaw, Measure.smul_apply, Measure.finsetSum_apply]
  have hc : (∑ i : Occ U, Measure.dirac (i.1.val.re, height U i.1.val.im,
      fun j : P => ((a j * i.1.val.im : ℝ) : AddCircle (1:ℝ))) B) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := occ_bounds i
    have hh : height U i.1.val.im ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hi.1) hu, (div_le_iff₀ hu).2 (by linarith [hi.2])⟩
    rw [Measure.dirac_apply' _ hB]
    simpa [B] using hh
  rw [hc,smul_zero]

private theorem preimage_restrict_prefix {X : Type*} [MeasurableSpace X]
    (m : Measure X) (x : X → ℝ) (hx : Measurable x) (q : ℕ → ℝ)
    (hq : Monotone q) (G : ℕ) :
    (∑ j ∈ Finset.range G, m.restrict (x ⁻¹' Ioc (q j) (q (j + 1)))) =
      m.restrict (x ⁻¹' Ioc (q 0) (q G)) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [Finset.sum_range_succ, ih]
    have hd : Disjoint (x ⁻¹' Ioc (q 0) (q G)) (x ⁻¹' Ioc (q G) (q (G + 1))) :=
      Set.disjoint_left.mpr (fun t ht ht' => (not_lt_of_ge ht.2) ht'.1)
    rw [← Measure.restrict_union hd (hx measurableSet_Ioc)]
    congr 1
    ext t
    constructor
    · rintro (ht | ht)
      · exact ⟨ht.1, ht.2.trans (hq (Nat.le_succ G))⟩
      · exact ⟨(hq (Nat.zero_le G)).trans_lt ht.1, ht.2⟩
    · rintro ⟨ht₀,ht₁⟩
      by_cases ht : x t ≤ q G
      · exact Or.inl ⟨ht₀,ht⟩
      · exact Or.inr ⟨lt_of_not_ge ht,ht₁⟩

theorem actualSourceBin_restrictions_sum (P : Finset ℕ) (a : P → ℝ)
    {U : ℝ} (hu : 0 < U) {G : ℕ} (hG : 0 < G) :
    Measure.sum (fun b : Fin G => (scaleLaw P a U).restrict (actualSourceBin P b)) =
      scaleLaw P a U := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have hq : Monotone (edge G) := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hG'.le
  rw [sum_fin_measure]
  have hP := preimage_restrict_prefix (scaleLaw P a U)
    (fun x : Space P => x.2.1) (by fun_prop) (edge G) hq G
  have he0 : edge G 0 = 0 := by simp [edge]
  have he1 : edge G G = 1 := by simp [edge, hG'.ne']
  rw [he0,he1] at hP
  calc
    _ = (scaleLaw P a U).restrict ((fun x : Space P => x.2.1) ⁻¹' Ioc 0 1) := by
      simpa [actualSourceBin, ← Fin.sum_univ_eq_sum_range] using hP
    _ = scaleLaw P a U := Measure.restrict_eq_self_of_ae_mem (source_height_ae P a hu)

/-- Attach independent rank height and send the reference real part to 1/2. -/
def actualBinPlan (P : Finset ℕ) (U : ℝ) {G : ℕ}
    (σ : Fin G → Measure (Space P × Torus P)) : Measure (Space P × Space P) :=
  (Measure.sum fun b => attach (actualRankHeight U b) (σ b)).map
    (fun z : Space P × (ℝ × Torus P) => (z.1, ((1 / 2 : ℝ), z.2)))

theorem actualBinPlan_marginals (P : Finset ℕ) (a : P → ℝ) {U : ℝ} {G : ℕ}
    (hu : 0 < U) (hn : 0 < Ncount U (2 * U)) (hG : 0 < G)
    (σ : Fin G → Measure (Space P × Torus P)) [∀ b, IsProbabilityMeasure (σ b)]
    (hsrc : ∀ b, actualRankHeight U b univ • (σ b).map Prod.fst =
      (scaleLaw P a U).restrict (actualSourceBin P b))
    (htgt : ∀ b, (σ b).map Prod.snd = haar P) :
    (actualBinPlan P U σ).map Prod.fst = scaleLaw P a U ∧
      (actualBinPlan P U σ).map Prod.snd = nu P := by
  let m := Measure.sum (fun b => attach (actualRankHeight U b) (σ b))
  let f := fun z : Space P × (ℝ × Torus P) => (z.1, ((1/2 : ℝ), z.2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  obtain ⟨hm₁,hm₂⟩ := mixture_marginals (actualRankHeight U) σ (haar P) htgt
  change (m.map f).map Prod.fst = _ ∧ (m.map f).map Prod.snd = _
  constructor
  · rw [Measure.map_map measurable_fst hf]
    change m.map Prod.fst = _
    rw [hm₁]
    simp_rw [hsrc]
    exact actualSourceBin_restrictions_sum P a hu hG
  · rw [Measure.map_map measurable_snd hf]
    change m.map (Prod.mk (1/2 : ℝ) ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_prodMk_left measurable_snd, hm₂,
      actualRankHeight_sum hu.le hn hG]
    exact (Measure.dirac_prod _).symm

private theorem rank_relation_measurable {X : Type*} [MeasurableSpace X]
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) (U : ℝ) (G : ℕ) :
    MeasurableSet {x | rankBinRelated U G (f x) (g x)} := by
  change MeasurableSet {x | ∃ b : Fin G, _ ∧ _}
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun b =>
    (hf measurableSet_Ioc).inter (hg measurableSet_Ioc))

theorem actualBinPlan_rank_support (P : Finset ℕ) (a : P → ℝ) (U : ℝ) {G : ℕ}
    (σ : Fin G → Measure (Space P × Torus P)) [∀ b, IsProbabilityMeasure (σ b)]
    (hsrc : ∀ b, actualRankHeight U b univ • (σ b).map Prod.fst =
      (scaleLaw P a U).restrict (actualSourceBin P b)) :
    ∀ᵐ z ∂actualBinPlan P U σ, rankBinRelated U G z.1.2.1 z.2.2.1 := by
  let g := fun z : Space P × (ℝ × Torus P) => (z.1,((1/2 : ℝ),z.2))
  have hg : Measurable g := by dsimp [g]; fun_prop
  apply (ae_map_iff hg.aemeasurable
    (rank_relation_measurable _ _ (by fun_prop) (by fun_prop) U G)).2
  apply Measure.ae_sum_iff.mpr
  intro b
  let m := attach (actualRankHeight U b) (σ b)
  have hmS : MeasurableSet (actualSourceBin P b) :=
    (show Measurable (fun x : Space P => x.2.1) by fun_prop) measurableSet_Ioc
  have hS : ∀ᵐ z ∂m, z.1 ∈ actualSourceBin P b := by
    apply (ae_map_iff measurable_fst.aemeasurable hmS).mp
    rw [show m.map Prod.fst = _ from attach_fst _ _, hsrc]
    exact ae_restrict_mem hmS
  let J := Ioc (relativeHeightRank U (edge G b.val)) (relativeHeightRank U (edge G (b.val + 1)))
  have hJ : ∀ᵐ z ∂m, z.2.1 ∈ J := by
    have hproj : m.map (fun z => z.2.1) = actualRankHeight U b := by
      dsimp only [m,attach]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change ((actualRankHeight U b).prod (σ b)).map Prod.fst = _
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    apply (ae_map_iff (show Measurable (fun z : Space P × (ℝ × Torus P) => z.2.1) by
      fun_prop).aemeasurable measurableSet_Ioc).mp
    rw [hproj]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hS,hJ] with z hs hj
  refine ⟨b,?_,?_⟩
  · simpa [actualSourceBin, edge, g] using hs
  · simpa [J, edge, g] using hj

/-- Angular distance retains the original source point, including its height and mark. -/
def observedAngularCost (P : Finset ℕ) (z : Space P × Torus P) : ℝ :=
  DyadicAngularCoupling.angularCost (z.1.2.2,z.2)

private theorem angle_meas (P : Finset ℕ) : Measurable (observedAngularCost P) := by
  unfold observedAngularCost DyadicAngularCoupling.angularCost
  fun_prop

private theorem angle_integrable {X : Type*} [MeasurableSpace X] (P : Finset ℕ)
    (m : Measure X) [IsFiniteMeasure m] (f : X → Space P × Torus P) (hf : Measurable f) :
    Integrable (fun x => observedAngularCost P (f x)) m := by
  exact Integrable.of_bound ((angle_meas P).comp hf).aestronglyMeasurable (Fintype.card P / 2)
    (ae_of_all _ (fun x => by
       simpa only [observedAngularCost,Real.norm_eq_abs] using
         DyadicAngularCoupling.angularCost_le_diameter ((f x).1.2.2,(f x).2)))

private theorem actualBinPlan_observed_projection (P : Finset ℕ) (U : ℝ)
    {G : ℕ} (σ : Fin G → Measure (Space P × Torus P)) [∀ b, IsProbabilityMeasure (σ b)] :
    (actualBinPlan P U σ).map (fun z => (z.1,z.2.2.2)) =
      Measure.sum (fun b => actualRankHeight U b univ • σ b) := by
  rw [actualBinPlan,Measure.map_map (by fun_prop) (by fun_prop),map_sum' _ _ (by fun_prop)]
  congr 1
  funext b
  rw [attach, Measure.map_map (by fun_prop) (by fun_prop)]
  change ((actualRankHeight U b).prod (σ b)).map Prod.snd = _
  exact Measure.map_snd_prod

/-- The height weights in this angular cost are the original rank-interval
masses. The equality holds bin by bin, even when an interval is empty. -/
theorem actualBinPlan_angular_integral (P : Finset ℕ) (U : ℝ)
    {G : ℕ} (σ : Fin G → Measure (Space P × Torus P)) [∀ b, IsProbabilityMeasure (σ b)] :
    (∫ z, observedAngularCost P (z.1,z.2.2.2) ∂actualBinPlan P U σ) =
      ∑ b, (actualRankHeight U b univ).toReal * ∫ w, observedAngularCost P w ∂σ b := by
  have hmeas : Measurable (fun z : Space P × Space P => (z.1,z.2.2.2)) := by fun_prop
  rw [← integral_map hmeas.aemeasurable (angle_meas P).aestronglyMeasurable,
    actualBinPlan_observed_projection, sum_fin_measure]
  have (b : Fin G) : IsFiniteMeasure (actualRankHeight U b univ • σ b) :=
    ⟨by simp [Measure.smul_apply,smul_eq_mul]⟩
  rw [integral_finsetSum_measure (s := Finset.univ) (f := observedAngularCost P) (fun b _ => by
    simpa only [id_eq] using angle_integrable P (actualRankHeight U b univ • σ b) id measurable_id)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_smul_measure]
  rfl

/-- Once the conditional angular plans are supplied, the genuine primal
coupling has exactly the counting and product marginals, with the stated
finite-height excess upper bound. -/
theorem eventually_actualBinPlan_excess :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (P : Finset ℕ) (a : P → ℝ) {G : ℕ}, 0 < G →
      ∀ (σ : Fin G → Measure (Space P × Torus P)) [∀ b, IsProbabilityMeasure (σ b)],
      (∀ b, actualRankHeight U b univ • (σ b).map Prod.fst =
        (scaleLaw P a U).restrict (actualSourceBin P b)) →
      (∀ b, (σ b).map Prod.snd = haar P) →
      (actualBinPlan P U σ).map Prod.fst = scaleLaw P a U ∧
      (actualBinPlan P U σ).map Prod.snd = nu P ∧
      (∫ z, upwardAngular P z.1 z.2 ∂actualBinPlan P U σ) ≤
        2 * ((G : ℝ)⁻¹ + A / U) +
        ∑ b, (actualRankHeight U b univ).toReal * ∫ w, observedAngularCost P w ∂σ b := by
  obtain ⟨A,hA,hUp⟩ := eventually_rankBin_upward_integral
  obtain ⟨A',_,hPoint⟩ := eventually_rankBin_upward
  obtain ⟨c,_,hc,_,hMass⟩ := dyadic_mass_bounds
  refine ⟨A,hA,?_⟩
  filter_upwards [hUp,hPoint,hMass,eventually_gt_atTop (1 : ℝ)] with U hUV hPt hm hu
  have hu' := zero_lt_one.trans hu
  have hlog := Real.log_pos hu
  have hM : 0 < mass U := lt_of_lt_of_le (by positivity) hm.1
  have hn : 0 < Ncount U (2 * U) := by unfold mass at hM; exact_mod_cast hM
  intro P a G hG σ hprob hSrc hTgt
  have margs := actualBinPlan_marginals P a hu' hn hG σ hSrc hTgt
  let π := actualBinPlan P U σ
  have hπ : IsProbabilityMeasure π := by
    let _ := scaleLaw_probability P a hn
    constructor
    have h := congrArg (fun v : Measure (Space P) => v univ) margs.1
    simpa [π,Measure.map_apply measurable_fst MeasurableSet.univ] using h
  let _ := hπ
  have hSupp := actualBinPlan_rank_support P a U σ hSrc
  have hI₁ : Integrable (fun z : Space P × Space P => 2 * max (z.2.2.1-z.1.2.1) 0) π := by
    apply Integrable.of_bound (by fun_prop) (2 * ((G : ℝ)⁻¹ + A' / U))
    filter_upwards [hSupp] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))]
    exact hPt G _ _ hz
  have hI₂ := angle_integrable P π (fun z => (z.1,z.2.2.2)) (by fun_prop)
  refine ⟨margs.1,margs.2,?_⟩
  change (∫ z, (2 * max (z.2.2.1-z.1.2.1) 0) + observedAngularCost P (z.1,z.2.2.2) ∂π) ≤ _
  rw [integral_add hI₁ hI₂,show π = actualBinPlan P U σ from rfl,actualBinPlan_angular_integral]
  exact add_le_add (hUV P G π hSupp) le_rfl

/-- The remaining analytic input concerns only conditional angular plans
on the actual source bins and their weighted expected angular cost. -/
def HasActualBinAngularPlans (d : ℕ) : Prop :=
  ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in atTop,
    ∃ (G : ℕ) (_ : 0 < G) (σ : Fin G → Measure (Space (Finset.range d) × Torus (Finset.range d))),
    (∀ b, IsProbabilityMeasure (σ b)) ∧ (G : ℝ)⁻¹ ≤ C / (Real.log U)^2 ∧
    (∀ b, actualRankHeight U b univ • (σ b).map Prod.fst =
      (scaleLaw _ a U).restrict (actualSourceBin _ b)) ∧
    (∀ b, (σ b).map Prod.snd = haar (Finset.range d)) ∧
    (∑ b, (actualRankHeight U b univ).toReal * ∫ w, observedAngularCost _ w ∂σ b) ≤
      C / (Real.log U)^2

theorem metricJointLaw_of_actualBinAngularPlans (d : ℕ) (h : HasActualBinAngularPlans d) :
    MetricJointLaw d := by
  apply metricJointLaw_of_small_couplings
  obtain ⟨A,_,hPlan⟩ := eventually_actualBinPlan_excess
  filter_upwards [h] with a ha
  obtain ⟨C,_,hC⟩ := ha
  have hInv : Tendsto (fun U : ℝ => (Real.log U)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hRatio : Tendsto (fun U : ℝ => Real.log U / U) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
  have hBound : Tendsto (fun U : ℝ => 3*C*(Real.log U)⁻¹ + 2*A*(Real.log U/U)) atTop (𝓝 0) := by
    simpa using (hInv.const_mul (3*C)).add (hRatio.const_mul (2*A))
  intro ε hε
  filter_upwards [hPlan,hC,hBound.eventually_lt_const hε,eventually_gt_atTop (1 : ℝ)]
    with U hU hσ hsmall hu
  obtain ⟨G,hG,σ,hProb,hMesh,hF,hS,hAngle⟩ := hσ
  let _ := hProb
  obtain ⟨h₁,h₂,hcost⟩ := hU (Finset.range d) a hG σ hF hS
  refine ⟨actualBinPlan (Finset.range d) U σ,h₁,h₂,?_⟩
  have hLog := Real.log_pos hu
  apply lt_of_le_of_lt _ hsmall
  calc
    _ ≤ Real.log U * (2 * (C/(Real.log U)^2 + A/U) + C/(Real.log U)^2) := by
      apply mul_le_mul_of_nonneg_left _ hLog.le
      exact hcost.trans (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hMesh le_rfl) (by norm_num)) hAngle)
    _ = _ := by field_simp [hLog.ne', (zero_lt_one.trans hu).ne']; ring

end RiemannResearch.Analysis.ActualDyadicJointLaws
