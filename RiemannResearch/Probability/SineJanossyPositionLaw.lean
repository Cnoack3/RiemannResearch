import RiemannResearch.Probability.SineCountMomentRealization
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Logic.Encodable.Basic

/-! # The Janossy construction of an ordinary ordered sine law

A bit records whether a specified integer-labelled position lies below a
specified rational cut. Every finite pattern has a kernel-defined mass from
Janossy integrals over one box. Normalizing the two extension masses produces
a Markov transition on bits. A measurable left inverse of the coding map
returns a configuration. The definition of the probability uses no existence
hypothesis. Identification of the prefix masses with continuum probabilities
is stated separately. Soshnikov, https://arxiv.org/pdf/math/0002099,
equations (1.36)–(1.39), gives the Janossy coefficients used here.
-/
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace RiemannResearch.Probability.OrderedPalm

/-- Forget the labels of an ordered configuration. -/
def Config.pointSet (z : Config) : PointSet where
  points := range (pos z)
  locallyFinite a b := by
    obtain ⟨i,hi⟩ := z.property.2.2.2.2 a
    obtain ⟨j,hj⟩ := z.property.2.2.2.1 b
    apply ((Set.finite_Icc i j).image (pos z)).subset
    rintro t ⟨⟨k,rfl⟩,hk₁,hk₂⟩
    exact ⟨k,⟨(z.property.1.lt_iff_lt.mp (hi.trans_le hk₁)).le,
      (z.property.1.lt_iff_lt.mp (hk₂.trans_lt hj)).le⟩,rfl⟩
  above a := by obtain ⟨i,hi⟩ := z.property.2.2.2.1 a; exact ⟨_,⟨i,rfl⟩,hi⟩
  below a := by obtain ⟨i,hi⟩ := z.property.2.2.2.2 a; exact ⟨_,⟨i,rfl⟩,hi⟩

theorem measurable_pointSet : Measurable Config.pointSet := by
  apply measurable_generateFrom
  rintro _ ⟨W,rfl⟩
  have he : Config.pointSet ⁻¹' PointSet.avoids W.carrier = void W.carrier := by
    ext z
    change Disjoint (range (pos z)) W.carrier ↔ ∀ j, pos z j ∉ W.carrier
    simp [Set.disjoint_left]
  rw [he]
  exact measurableSet_void W.measurable

end RiemannResearch.Probability.OrderedPalm

namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Analysis.DysonFourPoint

def query (n : ℕ) : ℤ × ℚ := (Encodable.decode (α := ℤ × ℚ) n).getD (0,0)

private theorem query_encode (p : ℤ × ℚ) : query (Encodable.encode p) = p := by
  simp [query]

def code (z : Config) (n : ℕ) : Bool :=
  decide (pos z (query n).1 ≤ ((query n).2 : ℝ))

theorem measurable_code : Measurable code := by
  apply measurable_pi_lambda
  intro n
  change Measurable (fun z => if pos z (query n).1 ≤ ((query n).2 : ℝ) then true else false)
  exact measurable_const.ite (measurableSet_le (measurable_pos _) measurable_const) measurable_const

theorem code_injective : Injective code := by
  intro x y h
  apply Subtype.ext
  funext k
  have cut (q : ℚ) : (pos x k ≤ (q : ℝ)) ↔ (pos y k ≤ (q : ℝ)) := by
    have he := congrFun h (Encodable.encode (k,q))
    simp only [code, query_encode] at he
    change decide (pos x k ≤ (q : ℝ)) = decide (pos y k ≤ (q : ℝ)) at he
    constructor
    · intro hx
      by_contra hy
      simp [hx,hy] at he
    · intro hy
      by_contra hx
      simp [hx,hy] at he
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hq') ((cut q).2 hq.le)
  · by_contra! hlt
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hq') ((cut q).1 hq.le)

private theorem measurable_conf : MeasurableSet {z : ℤ → ℝ | StrictMono z ∧
    z 0 ≤ 0 ∧ 0 < z 1 ∧ (∀ t : ℝ, ∃ k, t < z k) ∧ (∀ t : ℝ, ∃ k, z k < t)} := by
  have strict : MeasurableSet {z : ℤ → ℝ | StrictMono z} := by
    have he : {z : ℤ → ℝ | StrictMono z} =
        ⋂ i : ℤ, ⋂ j : ℤ, ⋂ (_ : i < j), {z : ℤ → ℝ | z i < z j} := by ext z; simp [StrictMono]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have high : {z : ℤ → ℝ | ∀ t : ℝ, ∃ k, t < z k} =
      ⋂ n : ℕ, ⋃ k : ℤ, {z : ℤ → ℝ | (n : ℝ) < z k} := by
    ext z
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h n => h n, fun h t => by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,hn.trans hk⟩⟩
  have low : {z : ℤ → ℝ | ∀ t : ℝ, ∃ k, z k < t} =
      ⋂ n : ℕ, ⋃ k : ℤ, {z : ℤ → ℝ | z k < -(n : ℝ)} := by
    ext z
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h n => h (-n), fun h t => by
      obtain ⟨n,hn⟩ := exists_nat_gt (-t)
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,by linarith⟩⟩
  refine strict.inter ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply _)).inter (MeasurableSet.inter ?_ ?_)))
  · change MeasurableSet {z : ℤ → ℝ | ∀ t : ℝ, ∃ k, t < z k}
    rw [high]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_pi_apply _)
  · change MeasurableSet {z : ℤ → ℝ | ∀ t : ℝ, ∃ k, z k < t}
    rw [low]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt (measurable_pi_apply _) measurable_const

private instance : Nonempty Config := by
  refine ⟨⟨fun k : ℤ => (k : ℝ), ?_, by norm_num, by norm_num, ?_, ?_⟩⟩
  · intro i j hij
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  · exact fun t => ⟨⌊t⌋+1, by exact_mod_cast Int.lt_floor_add_one t⟩
  · intro t
    refine ⟨⌊t⌋-1, ?_⟩
    change ((⌊t⌋-1 : ℤ) : ℝ) < t
    push_cast
    linarith [Int.floor_le t]

private theorem embedding_code : MeasurableEmbedding code := by
  let : StandardBorelSpace Config := measurable_conf.standardBorel
  exact measurable_code.measurableEmbedding code_injective

def decode : (ℕ → Bool) → Config := embedding_code.invFun

theorem decode_code (z : Config) : decode (code z) = z := embedding_code.leftInverse_invFun z

theorem measurable_decode : Measurable decode := embedding_code.measurable_invFun

/-- The k-particle Janossy density on a bounded box, computed by integrating
the extra variables in each sine determinant. -/
def density {k : ℕ} (W : Window) (x : Fin k → ℝ) : ℝ :=
  ∑' j : ℕ, ((-W.length)^j / j.factorial) *
    ∫ y : Fin j → ℝ, (sineGram (Sum.elim x y)).det
      ∂Measure.pi (fun _ : Fin j => (W.uniform : Measure ℝ))

/-- Absolute summability of the Janossy density expansion at every tuple. -/
theorem density_summable {k : ℕ} (W : Window) (x : Fin k → ℝ) :
    Summable (fun j : ℕ => ‖((-W.length)^j / j.factorial) *
      ∫ y : Fin j → ℝ, (sineGram (Sum.elim x y)).det
        ∂Measure.pi (fun _ : Fin j => (W.uniform : Measure ℝ))‖) := by
  have hs : Summable (fun j : ℕ => ‖(-W.length)^j / (j.factorial : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow] using Real.summable_pow_div_factorial |W.length|
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro j
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using norm_integral_le_of_norm_le
    (μ := Measure.pi (fun _ : Fin j => (W.uniform : Measure ℝ))) (integrable_const (1 : ℝ))
    (ae_of_all _ fun y => norm_sineGram_det_le_one (Sum.elim x y))

/-- The empty-configuration Janossy density is the ordinary sine void series. -/
theorem density_zero (W : Window) (x : Fin 0 → ℝ) : density W x = windowSeries W.uniform W.length := by
  unfold density
  change _ = ∑' j : ℕ, ((-W.length)^j / j.factorial) * windowMean W.uniform j
  apply tsum_congr
  intro j
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let e : Fin 0 ⊕ Fin j ≃ Fin j := Equiv.emptySum (Fin 0) (Fin j)
  have he : sineGram (Sum.elim x y) = (sineGram y).submatrix e e := by
    ext a b
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases b with
      | inl l => exact Fin.elim0 l
      | inr l => rfl
  change (sineGram (Sum.elim x y)).det = (sineGram y).det
  rw [he, Matrix.det_submatrix_equiv_self]

def box (m : ℕ) : Window := by
  let R := 1 + ∑ i ∈ Finset.range m, |((query i).2 : ℝ)|
  exact ⟨Ioc (-R) R, measurableSet_Ioc, -R,R,Ioc_subset_Icc_self⟩

def testBit {k : ℕ} (x : Fin k → ℝ) (i : ℕ) : Bool := by
  classical
  let j := (query i).1
  let q : ℝ := (query i).2
  exact if 0 < j then
    decide (j.toNat ≤ (Finset.univ.filter fun r => x r ∈ Ioc 0 q).card)
  else decide ((Finset.univ.filter fun r => x r ∈ Ioc q 0).card ≤ (-j).toNat)

/-- The last index at or below a real cut. -/
private theorem exists_last_cut (z : Config) (q : ℝ) :
    ∃ c : ℤ, ∀ j : ℤ, pos z j ≤ q ↔ j ≤ c := by
  let A := {i : ℤ | pos z i ≤ q}
  obtain ⟨a,ha⟩ := z.property.2.2.2.2 q
  obtain ⟨b,hb⟩ := z.property.2.2.2.1 q
  have hbounded : BddAbove A := ⟨b, fun i hi =>
    (z.property.1.lt_iff_lt.mp ((show pos z i ≤ q from hi).trans_lt hb)).le⟩
  obtain ⟨c,hc⟩ := hbounded.exists_isGreatest_of_nonempty ⟨a,ha.le⟩
  exact ⟨c,fun j => ⟨fun hj => hc.2 hj, fun hj => (z.property.1.monotone hj).trans hc.1⟩⟩

/-- The anchored rank at a cut is determined by the two half-open counts.
The formula covers negative cuts, zero and cuts coincident with a particle. -/
theorem position_le_iff_cut_count (z : Config) (j : ℤ) (q : ℝ) :
    pos z j ≤ q ↔ if 0 < j then
      j.toNat ≤ (range (pos z) ∩ Ioc 0 q).ncard
    else (range (pos z) ∩ Ioc q 0).ncard ≤ (-j).toNat := by
  obtain ⟨c,hc⟩ := exists_last_cut z q
  have h0 (i : ℤ) : pos z i ≤ 0 ↔ i ≤ 0 := by
    constructor
    · intro hi
      exact Int.lt_add_one_iff.mp (z.property.1.lt_iff_lt.mp (hi.trans_lt z.property.2.2.1))
    · exact fun hi => (z.property.1.monotone hi).trans z.property.2.1
  have image_cut (a b : ℝ) (u v : ℤ)
      (hu : ∀ i, pos z i ≤ a ↔ i ≤ u) (hv : ∀ i, pos z i ≤ b ↔ i ≤ v) :
      range (pos z) ∩ Ioc a b = pos z '' Ioc u v := by
    ext t
    constructor
    · rintro ⟨⟨i,rfl⟩,hai,hib⟩
      exact ⟨i,⟨lt_of_not_ge fun h => hai.not_ge ((hu i).2 h), (hv i).1 hib⟩,rfl⟩
    · rintro ⟨i,⟨hui,hiv⟩,rfl⟩
      exact ⟨⟨i,rfl⟩, lt_of_not_ge fun h => hui.not_ge ((hu i).1 h), (hv i).2 hiv⟩
  have card_cut (u v : ℤ) : (Ioc u v).ncard = (v-u).toNat := by
    rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]
  have hinj : Injective (pos z) := z.property.1.injective
  rw [hc, image_cut 0 q 0 c h0 hc, image_cut q 0 c 0 hc h0,
    hinj.injOn.ncard_image, hinj.injOn.ncard_image,
    card_cut,card_cut]
  split <;> omega

/-- An injective tuple records exactly the same rational-cut bit as any
ordered configuration with the same two local point sets. -/
theorem testBit_eq_code_of_local {k : ℕ} (x : Fin k → ℝ) (hx : Injective x) (z : Config) (i : ℕ)
    (hr : range x ∩ Ioc 0 ((query i).2 : ℝ) = range (pos z) ∩ Ioc 0 ((query i).2 : ℝ))
    (hl : range x ∩ Ioc ((query i).2 : ℝ) 0 = range (pos z) ∩ Ioc ((query i).2 : ℝ) 0) :
    testBit x i = code z i := by
  classical
  have cards (D : Set ℝ) : (range x ∩ D).ncard = (Finset.univ.filter fun r => x r ∈ D).card := by
    have he : range x ∩ D = x '' (↑(Finset.univ.filter fun r => x r ∈ D) : Set (Fin k)) := by
      ext t
      simp only [mem_inter_iff, mem_range, mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨r,hr⟩,ht⟩ => ⟨r,hr ▸ ht,hr⟩, fun ⟨r,ht,hr⟩ => ⟨⟨r,hr⟩,hr ▸ ht⟩⟩
    rw [he,hx.injOn.ncard_image,Set.ncard_coe_finset]
  unfold testBit code
  simp only [position_le_iff_cut_count, ← hr, ← hl, cards]
  split <;> congr!

/-- All rational cuts in a finite prefix are observed inside its box. -/
def prefixWeight (m : ℕ) (b : ℕ → Bool) : ℝ := by
  classical
  let W := box m
  exact ∑' k : ℕ, (W.length^k / k.factorial) *
    ∫ x : Fin k → ℝ, (if ∀ i < m, testBit x i = b i then density W x else 0)
      ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))

/-- Conditional probabilities of the two possible extensions of a prefix. -/
private def branchMass (m : ℕ) (b : ℕ → Bool) : FiniteMeasure Bool := by
  let mass (v : Bool) := (prefixWeight (m+1) (Function.update b m v)).toNNReal
  let μ : Measure Bool := (mass true) • Measure.dirac true + (mass false) • Measure.dirac false
  exact ⟨μ, by dsimp [μ]; infer_instance⟩

private def nextBit (m : ℕ) (b : ℕ → Bool) : ProbabilityMeasure Bool :=
  (branchMass m b).normalize

private def fill (n : ℕ) (b : Finset.Iic n → Bool) (i : ℕ) : Bool :=
  if hi : i ≤ n then b ⟨i, Finset.mem_Iic.mpr hi⟩ else false

private def transition (n : ℕ) : Kernel (Finset.Iic n → Bool) Bool where
  toFun h := (nextBit (n+1) (fill n h) : Measure _)
  measurable' := measurable_of_countable _

private instance (n : ℕ) : IsMarkovKernel (transition n) :=
  ⟨fun h => (nextBit (n+1) (fill n h)).property⟩

def trajectory : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Kernel.trajMeasure (X := fun _ => Bool) (nextBit 0 (fun _ => false) : Measure Bool) transition,
    inferInstance⟩

/-- One fixed probability on the ordered configurations. Its definition
depends only on sine-kernel integrals and the integer/rational query sequence. -/
def positionLaw : ProbabilityMeasure Config := trajectory.map measurable_decode.aemeasurable

/-- A cylinder in the Boolean sequence, including the empty prefix. -/
def prefixEvent (m : ℕ) (b : ℕ → Bool) : Set (ℕ → Bool) :=
  {d | ∀ i < m, d i = b i}

theorem measurable_prefix (m : ℕ) (b : ℕ → Bool) : MeasurableSet (prefixEvent m b) := by
  have he : prefixEvent m b = ⋂ i : Fin m, {d : ℕ → Bool | d i = b i} := by
    ext d
    simp [prefixEvent, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

theorem prefix_update (m : ℕ) (b : ℕ → Bool) (v : Bool) :
    prefixEvent (m+1) (Function.update b m v) = prefixEvent m b ∩ {d | d m = v} := by
  ext d
  change (∀ i < m+1, d i = Function.update b m v i) ↔ (∀ i < m, d i = b i) ∧ d m = v
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [Function.update_of_ne hi.ne] using h i (by omega),
      by simpa using h m (by omega)⟩
  · rintro ⟨h,hv⟩ i hi
    by_cases he : i = m
    · simpa [he] using hv
    · rw [Function.update_of_ne he]
      exact h i (by omega)

/-- A finite Janossy identity for rational coordinate tests. -/
def HasPrefixWeights (μ : Measure (ℕ → Bool)) : Prop := ∀ m b,
  μ (prefixEvent m b) = ENNReal.ofReal (prefixWeight m b)

private theorem branch_identity {μ : Measure (ℕ → Bool)}
    (m : ℕ) (b : ℕ → Bool) (v : Bool)
    (h : ∀ d, μ (prefixEvent (m+1) d) = ENNReal.ofReal (prefixWeight (m+1) d)) :
    μ (prefixEvent m b) * (nextBit m b : Measure Bool) {v} = μ (prefixEvent (m+1) (Function.update b m v)) := by
  let F := branchMass m b
  have hv (a : Bool) : (F : Measure Bool) {a} = μ (prefixEvent (m+1) (Function.update b m a)) := by
    rw [h]
    cases a <;> simp [F, branchMass, Measure.add_apply, Measure.smul_apply, ENNReal.ofReal]
  have ht : (F : Measure Bool) univ = μ (prefixEvent m b) := by
    have he : ({true} : Set Bool) ∪ {false} = univ := by ext a; cases a <;> simp
    have hu : prefixEvent (m+1) (Function.update b m true) ∪ prefixEvent (m+1) (Function.update b m false) =
        prefixEvent m b := by
      rw [prefix_update, prefix_update]
      ext d; cases hd : d m <;> simp [hd]
    have hd : Disjoint (prefixEvent (m+1) (Function.update b m true))
        (prefixEvent (m+1) (Function.update b m false)) := by
      rw [prefix_update, prefix_update, Set.disjoint_left]
      exact fun d ht hf => Bool.noConfusion (ht.2.symm.trans hf.2)
    rw [← he, measure_union (by simp) (MeasurableSet.singleton _), hv, hv,
      ← measure_union hd (measurable_prefix _ _), hu]
  have he := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (F.self_eq_mass_mul_normalize {v})
  simpa only [ENNReal.coe_mul, FiniteMeasure.ennreal_mass,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ht, hv, nextBit, F] using he.symm

private theorem prefix_eq (m : ℕ) {b d : ℕ → Bool} (h : ∀ i < m, b i = d i) :
    prefixEvent m b = prefixEvent m d := by
  ext x
  constructor
  · exact fun hx i hi => (hx i hi).trans (h i hi)
  · exact fun hx i hi => (hx i hi).trans (h i hi).symm

private theorem history_eq (n : ℕ) (b : ℕ → Bool) :
    ((Finset.Iic n).restrict (π := fun _ : ℕ => Bool)) ⁻¹' {(Finset.Iic n).restrict b} = prefixEvent (n+1) b := by
  ext x
  change ((Finset.Iic n).restrict x = (Finset.Iic n).restrict b) ↔ ∀ i < n+1, x i = b i
  constructor
  · intro h i hi
    exact congrFun h ⟨i, Finset.mem_Iic.mpr (by omega)⟩
  · intro h
    funext i
    exact h i (by have := Finset.mem_Iic.mp i.property; omega)

private theorem trajectory_zero :
    (trajectory : Measure (ℕ → Bool)).map (Finset.Iic 0).restrict =
      (nextBit 0 (fun _ => false) : Measure Bool).map
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Bool)).symm := by
  change (Kernel.trajMeasure (X := fun _ => Bool) _ transition).map (Finset.Iic 0).restrict = _
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop)]
  change (Kernel.traj (X := fun _ => Bool) transition 0).map (Preorder.frestrictLe 0) ∘ₘ _ = _
  rw [Kernel.traj_map_frestrictLe_of_le le_rfl, Measure.deterministic_comp_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

private theorem trajectory_succ (n : ℕ) (b : ℕ → Bool) :
    (trajectory : Measure _).real (prefixEvent (n+2) b) =
    (trajectory : Measure _).real (prefixEvent (n+1) b) *
      ((transition n) ((Finset.Iic n).restrict b)).real {b (n+1)} := by
  let R := (Finset.Iic n).restrict (π := fun _ => Bool)
  let t := {R b} ×ˢ {b (n+1)}
  have ht : MeasurableSet t := (MeasurableSet.singleton _).prod (MeasurableSet.singleton _)
  have he : (fun x : ℕ → Bool => (R x, x (n+1))) ⁻¹' t = prefixEvent (n+2) b := by
    ext x
    change ((R x = R b) ∧ x (n+1) = b (n+1)) ↔ ∀ i < n+2, x i = b i
    have hR : R x = R b ↔ ∀ i < n+1, x i = b i :=
      Iff.of_eq (congrArg (fun A : Set (ℕ → Bool) => x ∈ A) (history_eq n b))
    rw [hR]
    constructor
    · rintro ⟨h,hv⟩ i hi
      by_cases hi' : i < n+1
      · exact h i hi'
      · simpa [show i = n+1 by omega] using hv
    · exact fun h => ⟨fun i hi => h i (by omega),h _ (by omega)⟩
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => Bool) (μ₀ := (nextBit 0 (fun _ => false) : Measure Bool))
      (κ := transition) (a := n)
  change ((trajectory : Measure _).map R) ⊗ₘ transition n =
    (trajectory : Measure _).map (fun x => (R x, x (n+1))) at h
  have h' := congrArg (fun ν : Measure _ => ν t) h
  rw [Measure.map_apply (by dsimp [R]; fun_prop) ht, he] at h'
  rw [Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    Measure.map_apply (by dsimp [R]; fun_prop) (MeasurableSet.singleton _), history_eq] at h'
  simpa only [Measure.real, smul_eq_mul, ENNReal.toReal_mul] using congrArg ENNReal.toReal h'.symm

/-- The transition kernels through time N use only the prefix data through N. -/
theorem trajectory_prefix_of_finite (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (N : ℕ) (h : ∀ i, i ≤ N → ∀ d, μ (prefixEvent i d) = ENNReal.ofReal (prefixWeight i d))
    (n : ℕ) (b : ℕ → Bool) (hn : n+1 ≤ N) :
      (trajectory : Measure _).real (prefixEvent (n+1) b) = μ.real (prefixEvent (n+1) b) := by
    induction n generalizing b with
    | zero =>
      let F := fun _ : ℕ => false
      have he : prefixEvent 1 (Function.update F 0 (b 0)) = prefixEvent 1 b :=
        prefix_eq 1 (fun i hi => by
          have hi0 : i = 0 := by omega
          subst i
          simp)
      have hF : prefixEvent 0 F = univ := by ext; simp [prefixEvent]
      have h0 := branch_identity 0 F (b 0) (h 1 hn)
      rw [he, hF, measure_univ, one_mul] at h0
      rw [measureReal_eq_measureReal_iff]
      have hh := congrArg (fun ν : Measure _ => ν {(Finset.Iic 0).restrict b}) trajectory_zero
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.singleton _), history_eq,
        Measure.map_apply (by fun_prop) (MeasurableSet.singleton _)] at hh
      have hx : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Bool)).symm ⁻¹'
          {(Finset.Iic 0).restrict b} = {b 0} := by
        ext t
        change (fun _ : Finset.Iic 0 => t) = (Finset.Iic 0).restrict b ↔ t = b 0
        constructor
        · intro he
          exact congrFun he ⟨0,by simp⟩
        · rintro rfl
          funext i
          have : (i : ℕ) = 0 := by simpa using Finset.mem_Iic.mp i.property
          simp [Finset.restrict, this]
      rw [hx] at hh
      exact hh.trans h0
      all_goals apply measure_ne_top
    | succ n ih =>
      rw [trajectory_succ, ih b (by omega)]
      let f := fill n ((Finset.Iic n).restrict b)
      have hf (i : ℕ) (hi : i < n+1) : f i = b i := by
        simp [f,fill,Finset.restrict,show i ≤ n by omega]
      have hp := prefix_eq (n+1) hf
      have he : prefixEvent (n+2) (Function.update f (n+1) (b (n+1))) = prefixEvent (n+2) b := by
        apply prefix_eq
        intro i hi
        by_cases hii : i = n+1
        · simp [hii]
        · rw [Function.update_of_ne hii]
          exact hf i (by omega)
      have hb := branch_identity (n+1) f (b (n+1)) (h _ hn)
      rw [hp,he] at hb
      change (μ (prefixEvent (n+1) b)).toReal *
        ((nextBit (n+1) f : Measure Bool) {b (n+1)}).toReal = (μ (prefixEvent (n+2) b)).toReal
      simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal hb

/-- The explicit trajectory has the same law as any binary process whose
finite prefixEvent masses are the Janossy integrals. -/
private theorem trajectory_eq_of_prefixWeights (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (h : HasPrefixWeights μ) : (trajectory : Measure (ℕ → Bool)) = μ := by
  have eqprefix (n : ℕ) (b : ℕ → Bool) :=
    trajectory_prefix_of_finite μ (n+1) (fun i _ => h i) n b le_rfl
  let marg (I : Finset ℕ) := μ.map I.restrict
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ℕ => Bool) marg := by
    intro I J hJI
    dsimp only [marg]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hl : IsProjectiveLimit (α := fun _ : ℕ => Bool) (trajectory : Measure _) marg := by
    apply (isProjectiveLimit_nat_iff hproj _).2
    intro n
    apply Measure.ext_of_singleton
    intro b
    let f := fill n b
    have he : (Finset.Iic n).restrict f = b := by
      funext i
      simp [f,fill,Finset.restrict,Finset.mem_Iic.mp i.property]
    change (Measure.map ((Finset.Iic n).restrict (π := fun _ : ℕ => Bool))
      (trajectory : Measure (ℕ → Bool))) {b} = (Measure.map (Finset.Iic n).restrict μ) {b}
    rw [← he, Measure.map_apply (by fun_prop) (MeasurableSet.singleton _),
      Measure.map_apply (by fun_prop) (MeasurableSet.singleton _), history_eq]
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (eqprefix n f)
  exact hl.unique (fun _ => rfl)

/-- The integral-defined bit path satisfies the decoding identity almost
surely when its prescribed prefixes are realized. -/
theorem trajectory_support_of_prefixWeights (P : ProbabilityMeasure Config)
    (h : HasPrefixWeights ((P : Measure Config).map code)) :
    ∀ᵐ b ∂(trajectory : Measure (ℕ → Bool)), code (decode b) = b := by
  letI : IsProbabilityMeasure ((P : Measure Config).map code) :=
    Measure.isProbabilityMeasure_map measurable_code.aemeasurable
  rw [trajectory_eq_of_prefixWeights _ h]
  apply (ae_map_iff measurable_code.aemeasurable
    (measurableSet_eq_fun (measurable_code.comp measurable_decode) measurable_id)).2
  exact ae_of_all _ fun x => congrArg code (decode_code x)

/-- Finite Janossy tests identify the fixed, integral-defined position law. -/
theorem positionLaw_eq_of_prefixWeights (P : ProbabilityMeasure Config)
    (h : HasPrefixWeights ((P : Measure Config).map code)) : positionLaw = P := by
  let : IsProbabilityMeasure ((P : Measure Config).map code) :=
    Measure.isProbabilityMeasure_map measurable_code.aemeasurable
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map decode (trajectory : Measure _) = (P : Measure Config)
  rw [trajectory_eq_of_prefixWeights _ h, Measure.map_map measurable_decode measurable_code]
  have he : decode ∘ code = id := funext decode_code
  rw [he, Measure.map_id]

end RiemannResearch.Probability.OrderedPalm.Janossy
