import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Analysis.SineWindowClustering
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Ordinary sine laws specified by bounded-window void probabilities

The one-window Fredholm probabilities determine the ordinary law uniquely.
The two-window formula gives integer-time mixing on void events and then on
the full ordered-configuration σ-algebra. Existence of a law realizing the
Fredholm formulas is a separate hypothesis.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

/-- A bounded Borel window of positions on the real line. -/
structure Window where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  bounded : ∃ l u : ℝ, carrier ⊆ Icc l u

/-- Ordinary configurations avoiding the specified window. -/
def void (W : Set ℝ) : Set Config := {x | ∀ j, pos x j ∉ W}

theorem measurableSet_void {W : Set ℝ} (h : MeasurableSet W) : MeasurableSet (void W) :=
  by
  have he : void W = ⋂ j : ℤ, (fun x : Config => pos x j) ⁻¹' Wᶜ := by ext x; simp [void]
  rw [he]
  exact MeasurableSet.iInter fun j => measurable_pos j h.compl

def voidGenerators : Set (Set Config) := Set.range (fun W : Window => void W.carrier)

private theorem void_pi : IsPiSystem voidGenerators := by
  rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ _
  obtain ⟨a,b,hu⟩ := U.bounded
  obtain ⟨c,d,hv⟩ := V.bounded
  refine ⟨⟨U.carrier ∪ V.carrier, U.measurable.union V.measurable,
    min a c, max b d, ?_⟩, ?_⟩
  · rintro x (hx | hx)
    · exact ⟨(min_le_left ..).trans (hu hx).1, (hu hx).2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans (hv hx).1, (hv hx).2.trans (le_max_right ..)⟩
  · ext x
    simp [void, forall_and]

private theorem void_univ : univ ∈ voidGenerators := by
  refine ⟨⟨∅, MeasurableSet.empty, 0, 0, empty_subset _⟩, ?_⟩
  ext x
  simp [void]

private theorem void_shift (B) (h : B ∈ voidGenerators) : advance ⁻¹' B ∈ voidGenerators := by
  obtain ⟨W, rfl⟩ := h
  obtain ⟨a,b,hw⟩ := W.bounded
  refine ⟨⟨(fun u : ℝ => u - 1) ⁻¹' W.carrier, (measurable_id.sub_const 1) W.measurable,
    a+1, b+1, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨hl,hr⟩ := hw hu
    exact ⟨by linarith, by linarith⟩
  · ext x
    change (∀ j, pos x j - 1 ∉ W.carrier) ↔
      ∀ j, pos x ((count x : ℤ) + j) - 1 ∉ W.carrier
    exact ⟨fun h j => h _, fun h j => by
      simpa only [show (count x : ℤ) + (j-count x) = j by omega] using h (j-count x)⟩

private def chain (a b : ℝ) (n : ℕ) : Set Config :=
  {x | ∃ i : ℤ, a < pos x i ∧ pos x (i+n) ≤ b}

/-- A rational cut between the first two points detects one more point in a
bounded interval using countably many measurable tests. -/
private theorem chain_succ (a b : ℝ) (n : ℕ) : chain a b (n+1) =
    ⋃ q : ℚ, chain a q 0 ∩ chain q b n := by
  ext x
  simp only [chain, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨i,hai,hib⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (x.property.1 (show i < i+1 by omega))
    exact ⟨q, ⟨i,hai,hq.le⟩, i+1, hq', by
      simpa only [show i+1+(n : ℤ) = i+((n : ℤ)+1) by omega] using hib⟩
  · rintro ⟨q,⟨i,hai,hiq⟩,j,hqj,hjb⟩
    have hij : i < j := x.property.1.lt_iff_lt.mp (hiq.trans_lt hqj)
    exact ⟨i,hai,(x.property.1.monotone (show i+((n : ℤ)+1) ≤ j+n by omega)).trans hjb⟩

/-- Bounded-window void events generate the ordered-position σ-algebra. -/
theorem generate_void : (inferInstance : MeasurableSpace Config) =
    MeasurableSpace.generateFrom voidGenerators := by
  let m := MeasurableSpace.generateFrom voidGenerators
  have hchain (n : ℕ) (a b : ℝ) : @MeasurableSet Config m (chain a b n) := by
    induction n generalizing a b with
    | zero =>
      have hm : @MeasurableSet Config m (void (Ioc a b)) :=
        MeasurableSpace.measurableSet_generateFrom
          ⟨⟨Ioc a b, measurableSet_Ioc, a,b, Ioc_subset_Icc_self⟩,rfl⟩
      suffices h : chain a b 0 = (void (Ioc a b))ᶜ by rw [h]; exact hm.compl
      ext x
      simp [chain, void, Set.mem_Ioc]
    | succ n ih =>
      rw [chain_succ]
      apply MeasurableSet.iUnion
      intro q
      have h0 : @MeasurableSet Config m (void (Ioc a (q : ℝ))) :=
        MeasurableSpace.measurableSet_generateFrom
          ⟨⟨Ioc a q, measurableSet_Ioc, a,q, Ioc_subset_Icc_self⟩,rfl⟩
      have hz : chain a q 0 = (void (Ioc a q))ᶜ := by
        ext x
        simp [chain, void, Set.mem_Ioc]
      rw [hz]
      exact h0.compl.inter (ih q b)
  apply le_antisymm _ (MeasurableSpace.generateFrom_le (by
    rintro _ ⟨W,rfl⟩
    exact measurableSet_void W.measurable))
  change MeasurableSpace.comap (fun x : Config => x.val) _ ≤ m
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro k
  by_cases hk : 0 < k
  · apply measurable_of_Iic
    intro b
    let n := (k-1).toNat
    have hn : k = 1+(n : ℤ) := by dsimp [n]; omega
    suffices h : (fun x : Config => x.val k) ⁻¹' Iic b = chain 0 b n by rw [h]; exact hchain n 0 b
    ext x
    change pos x k ≤ b ↔ ∃ i : ℤ, 0 < pos x i ∧ pos x (i+n) ≤ b
    constructor
    · intro hx
      exact ⟨1, x.property.2.2.1, hn ▸ hx⟩
    · rintro ⟨i,hi,hb⟩
      have hi' : (0:ℤ) < i := x.property.1.lt_iff_lt.mp (x.property.2.1.trans_lt hi)
      exact (x.property.1.monotone (show k ≤ i+n by omega)).trans hb
  · apply measurable_of_Ioi
    intro a
    let n := (-k).toNat
    have hn : k + (n : ℤ) = 0 := by dsimp [n]; omega
    suffices h : (fun x : Config => x.val k) ⁻¹' Ioi a = chain a 0 n by rw [h]; exact hchain n a 0
    ext x
    change a < pos x k ↔ ∃ i : ℤ, a < pos x i ∧ pos x (i+n) ≤ 0
    constructor
    · exact fun h => ⟨k,h,hn.symm ▸ x.property.2.1⟩
    · rintro ⟨i,hi,hb⟩
      have hi' : i+n < 1 := x.property.1.lt_iff_lt.mp (hb.trans_lt x.property.2.2.1)
      exact hi.trans_le (x.property.1.monotone (show i ≤ k by omega))

/-- Extend convergence of uniformly dominated finite measures from a generating
π-system to all measurable events. -/
private theorem extend_limit {C : Set (Set Config)}
    (hg : (inferInstance : MeasurableSpace Config) = MeasurableSpace.generateFrom C)
    (hc : IsPiSystem C) (P : Measure Config) [IsFiniteMeasure P]
    (Q : ℕ → Measure Config) [∀ n, IsFiniteMeasure (Q n)] (c : ℝ)
    (hdom : ∀ n A, MeasurableSet A → (Q n).real A ≤ P.real A)
    (hu : Tendsto (fun n => (Q n).real univ) atTop (𝓝 (c * P.real univ)))
    (hC : ∀ A ∈ C, Tendsto (fun n => (Q n).real A) atTop (𝓝 (c * P.real A))) :
    ∀ A, MeasurableSet A → Tendsto (fun n => (Q n).real A) atTop (𝓝 (c * P.real A)) := by
  intro A hA
  refine MeasurableSpace.induction_on_inter
    (C := fun D _ => Tendsto (fun n => (Q n).real D) atTop (𝓝 (c * P.real D)))
    hg hc ?_ ?_ ?_ ?_ A hA
  · simp
  · exact hC
  · intro A hA ih
    simpa only [measureReal_compl hA, mul_sub] using hu.sub ih
  · intro f hd hf ih
    have sum_eq (M : Measure Config) [IsFiniteMeasure M] :
        M.real (⋃ i, f i) = ∑' i, M.real (f i) := by
      simp only [Measure.real, measure_iUnion hd hf,
        ENNReal.tsum_toReal_eq (fun i => measure_ne_top M (f i))]
    have hs : Summable (fun i => P.real (f i)) := by
      apply ENNReal.summable_toReal
      rw [← measure_iUnion hd hf]
      exact measure_ne_top _ _
    have ht := tendsto_tsum_of_dominated_convergence hs ih
      (Eventually.of_forall fun n i => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact hdom n (f i) (hf i))
    simpa only [sum_eq, tsum_mul_left] using ht

/-- Separation of the joint void probabilities on a generating π-system
suffices for mixing. Closing the generating family under unit preimages also
recovers ordinary stationarity from those same limits. -/
theorem unitMixing_of_piSystem (P : Measure Config) [IsProbabilityMeasure P]
    (C : Set (Set Config)) (hg : (inferInstance : MeasurableSpace Config) =
      MeasurableSpace.generateFrom C) (hc : IsPiSystem C) (hU : univ ∈ C)
    (hshift : ∀ B ∈ C, advance ⁻¹' B ∈ C)
    (hm : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun n : ℕ => P.real (A ∩ advance^[n] ⁻¹' B))
      atTop (𝓝 (P.real A * P.real B))) : UnitMixing P := by
  have measurableC {B} (hB : B ∈ C) : MeasurableSet B := by
    change @MeasurableSet Config (inferInstance : MeasurableSpace Config) B
    rw [hg]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have lim' (B) (hB : B ∈ C) :
      Tendsto (fun n : ℕ => P.real (advance^[n] ⁻¹' B)) atTop (𝓝 (P.real B)) := by
    simpa using hm univ hU B hB
  have hp : MeasurePreserving advance P P := by
    refine ⟨measurable_advance, ext_of_generate_finite C hg hc ?_ (by
      rw [Measure.map_apply measurable_advance MeasurableSet.univ, preimage_univ])⟩
    intro B hB
    rw [Measure.map_apply measurable_advance (measurableC hB), ← measureReal_eq_measureReal_iff]
    apply tendsto_nhds_unique (lim' _ (hshift B hB))
    exact ((lim' B hB).comp (tendsto_add_atTop_nat 1)).congr fun n => by
      change P.real (advance^[n+1] ⁻¹' B) = P.real (advance^[n] ⁻¹' (advance ⁻¹' B))
      rw [Function.iterate_succ', Set.preimage_comp]
  have pre (n : ℕ) (A : Set Config) (hA : MeasurableSet A) :
      P.real (advance^[n] ⁻¹' A) = P.real A :=
    congrArg ENNReal.toReal ((hp.iterate n).measure_preimage hA.nullMeasurableSet)
  have left (A) (hA : A ∈ C) (B) (hB : MeasurableSet B) :
      Tendsto (fun n : ℕ => P.real (A ∩ advance^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
    let Q (n : ℕ) := (P.restrict A).map (advance^[n])
    have q (n : ℕ) (D) (hD : MeasurableSet D) : (Q n).real D = P.real (A ∩ advance^[n] ⁻¹' D) := by
      change ((P.restrict A).map (advance^[n])).real D = _
      rw [map_measureReal_apply (measurable_advance.iterate n) hD,
        measureReal_restrict_apply ((measurable_advance.iterate n) hD), inter_comm]
    have h := extend_limit hg hc P Q (P.real A) (fun n D hD => by
      rw [q n D hD, ← pre n D hD]
      exact measureReal_mono inter_subset_right)
      (by simpa only [q _ univ MeasurableSet.univ] using hm A hA univ hU)
      (fun D hD => by simpa only [q _ D (measurableC hD)] using hm A hA D hD)
      B hB
    simpa only [q _ B hB] using h
  intro A B hA hB
  let Q (n : ℕ) := P.restrict (advance^[n] ⁻¹' B)
  have q (n : ℕ) (D) (hD : MeasurableSet D) : (Q n).real D = P.real (D ∩ advance^[n] ⁻¹' B) :=
    measureReal_restrict_apply hD
  have h := extend_limit hg hc P Q (P.real B) (fun n D hD => by
    rw [q n D hD]
    exact measureReal_mono inter_subset_left)
    (by simp [q _ univ MeasurableSet.univ, pre _ B hB])
    (fun D hD => by simpa only [q _ D (measurableC hD), mul_comm (P.real B)] using left D hD B hB)
    A hA
  simpa only [q _ A hA, mul_comm (P.real B)] using h

private def Window.finiteVolume (W : Window) : FiniteMeasure ℝ :=
  ⟨volume.restrict W.carrier, ⟨by
    rw [Measure.restrict_apply_univ]
    obtain ⟨l,u,hw⟩ := W.bounded
    exact (measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))⟩⟩

def Window.uniform (W : Window) : ProbabilityMeasure ℝ := W.finiteVolume.normalize

def Window.length (W : Window) : ℝ := volume.real W.carrier

/-- The sine Fredholm void probabilities for a bounded window and for two
eventually disjoint windows. These are identities of the ordinary process. -/
structure SineVoidLaw (P : Measure Config) : Prop where
  single (W : Window) : P.real (void W.carrier) = windowSeries W.uniform W.length
  pair (U V : Window) : ∀ᶠ n : ℕ in atTop,
    P.real (void U.carrier ∩ advance^[n] ⁻¹' void V.carrier) =
      twoWindowSeries U.uniform V.uniform U.length V.length n

theorem SineVoidLaw.unique {P Q : Measure Config} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : SineVoidLaw P) (hQ : SineVoidLaw Q) : P = Q := by
  apply ext_of_generate_finite voidGenerators generate_void void_pi _ (by simp)
  rintro _ ⟨W,rfl⟩
  rw [← measureReal_eq_measureReal_iff, hP.single, hQ.single]

/-- Ordinary mixing derived from the sine determinants on bounded windows. -/
theorem SineVoidLaw.unitMixing {P : Measure Config} [IsProbabilityMeasure P]
    (h : SineVoidLaw P) : UnitMixing P := by
  apply unitMixing_of_piSystem P voidGenerators generate_void void_pi void_univ void_shift
  rintro _ ⟨U,rfl⟩ _ ⟨V,rfl⟩
  rw [h.single, h.single]
  exact (twoWindowSeries_tendsto U.uniform V.uniform U.length V.length).congr'
    ((h.pair U V).mono fun _ hn => hn.symm)

theorem SineVoidLaw.ergodic {P : Measure Config} [IsProbabilityMeasure P]
    (h : SineVoidLaw P) : Ergodic advance P :=
  unitTranslation_ergodic_of_mixing P h.unitMixing

/-- Continuum sine realization on ordered configurations, with its one-point
intensity and the finite-window Fredholm identities. -/
def SineProcessExists : Prop :=
  ∃ P : ProbabilityMeasure Config, SineVoidLaw (P : Measure Config) ∧
    (∫⁻ x, (count x : ℝ≥0∞) ∂(P : Measure Config)) = 1

/-- Ordinary law selected from an existence proof. The void probabilities
determine it uniquely on the whole ordered-position space. -/
def ordinarySine (h : SineProcessExists) : ProbabilityMeasure Config := h.choose

theorem ordinarySine_spec (h : SineProcessExists) :
    SineVoidLaw (ordinarySine h : Measure Config) ∧
      (∫⁻ x, (count x : ℝ≥0∞) ∂(ordinarySine h : Measure Config)) = 1 :=
  h.choose_spec

theorem ordinarySine_eq (h : SineProcessExists) (P : ProbabilityMeasure Config)
    (hP : SineVoidLaw (P : Measure Config)) : ordinarySine h = P :=
  ProbabilityMeasure.toMeasure_injective
    (@SineVoidLaw.unique (ordinarySine h : Measure Config) (P : Measure Config)
      (ordinarySine h).property P.property (ordinarySine_spec h).1 hP)

/-- Rooted position law at a typical sine point. -/
def sinePalmPositions (h : SineProcessExists) : ProbabilityMeasure (ℤ → ℝ) :=
  positionLaw (ordinarySine h : Measure Config) (ordinarySine_spec h).2

theorem sinePalmPositions_campbell (h : SineProcessExists)
    (f : (ℤ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(sinePalmPositions h : Measure _) =
      ∫⁻ x, ∑ j ∈ Finset.range (count x), f (rootAt x (j+1)) ∂(ordinarySine h : Measure Config) :=
  lintegral_campbell _ f hf

theorem ordinarySine_ergodic (h : SineProcessExists) :
    Ergodic advance (ordinarySine h : Measure Config) := (ordinarySine_spec h).1.ergodic

end RiemannResearch.Probability.OrderedPalm
