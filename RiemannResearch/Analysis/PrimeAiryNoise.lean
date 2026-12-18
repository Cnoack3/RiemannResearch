import RiemannResearch.Analysis.PrimeAiryKernel
import RiemannResearch.Analysis.PrimeAirySlab
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model
open RiemannResearch.Analysis.PrimeAirySlab RiemannResearch.Analysis.PrimeAiryCorrection

/-!
# Independence at an actual lattice cut
Use the i.i.d. law of KSZ.Model.Environment. Changing positive layers
up to h does not modify the kernel strictly on the other side of a cut.
The implementation follows the resampling argument in section 5 of
the working note KPZ_Uniform_Cuts_and_Resampling.
-/

def band (h : ℕ) : Set Site := {p | 0 < p.1+p.2 ∧ p.1+p.2 ≤ h}

open scoped Classical in
def merge (s : Set Site) (ω η : Noise) : Noise := fun p => if p ∈ s then η p else ω p

theorem merge_meas (s : Set Site) : Measurable (Function.uncurry (merge s)) := by
  classical
  refine measurable_pi_iff.mpr (fun i => ?_)
  by_cases h : i ∈ s
  · simp only [Function.uncurry,merge,h,if_true]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [Function.uncurry,merge,h,if_false]
    exact (measurable_pi_apply i).comp measurable_fst

abbrev seen (s : Set Site) : MeasurableSpace Noise :=
  ⨆ i ∈ s, MeasurableSpace.comap (fun ω : Noise => ω i) (inferInstance : MeasurableSpace ℝ)

open scoped Classical in
def mask (s : Set Site) (ω : Noise) : Noise := fun p => if p ∈ s then ω p else 0

theorem mask_meas (s : Set Site) : Measurable[seen s] (mask s) := by
  classical
  let _ : MeasurableSpace Noise := seen s
  refine measurable_pi_iff.mpr (fun i => ?_)
  by_cases h : i ∈ s
  · simp only [mask,h,if_true]
    exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i h le_rfl)
  · simp only [mask,h,if_false]
    exact measurable_const

theorem seen_le (s : Set Site) : seen s ≤ (inferInstance : MeasurableSpace Noise) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem merge_preserves (e : Environment) (s : Set Site) :
    MeasurePreserving (Function.uncurry (merge s))
      ((e.law : Measure Noise).prod (e.law : Measure Noise)) (e.law : Measure Noise) := by
  classical
  let μ := (e.law : Measure Noise)
  let f := mask sᶜ
  let g := mask s
  let m := Function.uncurry (merge s)
  have hf : Measurable f := (mask_meas _).mono (seen_le _) le_rfl
  have hg : Measurable g := (mask_meas _).mono (seen_le _) le_rfl
  have hi : Indep (seen sᶜ) (seen s) μ :=
    indep_iSup_of_disjoint (m := fun i : Site =>
      MeasurableSpace.comap (fun ω : Noise => ω i) (inferInstance : MeasurableSpace ℝ))
      (fun i => (measurable_pi_apply i).comap_le) e.independent disjoint_compl_left
  have ind : IndepFun f g μ := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le hi (mask_meas _).comap_le (mask_meas _).comap_le)
  have h1 : m ∘ Prod.map f g = m := by
    funext p i
    by_cases h : i ∈ s <;> simp [m, f, g, merge, Function.uncurry, mask,h]
  have h2 : m ∘ (fun ω => (f ω,g ω)) = id := by
    funext ω i
    by_cases h : i ∈ s <;> simp [m, f, g, merge, Function.uncurry, mask,h]
  refine ⟨merge_meas _, ?_⟩
  change (μ.prod μ).map m = μ
  calc
    _ = ((μ.prod μ).map (Prod.map f g)).map m := by
      rw [Measure.map_map (merge_meas s) (hf.prodMap hg), h1]
    _ = (μ.map (fun ω => (f ω,g ω))).map m := by
      rw [ind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
        Measure.map_prod_map μ μ hf hg]
    _ = _ := by rw [Measure.map_map (merge_meas s) (hf.prodMk hg), h2, Measure.map_id]


/-- The strip of layers actually read by the recursion excludes the source. -/
theorem height_local (r : Rule) (p : Site) (ω η : Noise) (n i : ℕ)
    (h : ∀ a : Site, p.1 + p.2 < a.1 + a.2 →
      a.1 + a.2 ≤ p.1 + p.2 + n → ω a = η a) :
    height r ω p n i = height r η p n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have he := h (p.1 + i, p.2 + ((n+1 : ℕ) : ℤ) - i) (by dsimp; omega) (by dsimp; omega)
    have ht (j : ℕ) := ih j (fun a ha hb => h a ha (by omega))
    simp only [height, he, ht]

theorem grid_local (r : Rule) (c : Scales) (n : ℕ) (ω η : Noise) (k i l j : ℤ)
    (h : ∀ a : Site, k < a.1 + a.2 → a.1 + a.2 ≤ l → ω a = η a) :
    grid r c n ω k i l j = grid r c n η k i l j := by
  unfold grid
  rw [height_local r (i,k-i) ω η (l-k).toNat (j-i).toNat
    (fun a ha hb => h a (by dsimp at ha; omega) (by dsimp at ha hb; omega))]

theorem lin_same {f g : ℤ → ℝ} {x : ℝ}
    (h : ∀ k : ℤ, ⌊x⌋ ≤ k → k ≤ ⌊x⌋ + 1 → f k = g k) :
    lin f x = lin g x := by
  unfold lin
  rw [h _ le_rfl (by omega), h _ (by omega) le_rfl]

theorem field_local (r : Rule) (c : Scales) (n : ℕ) (ω η : Noise) (d : Domain)
    (h : ∀ a : Site, ⌊N n * d.val.1.1⌋ < a.1 + a.2 →
      a.1 + a.2 ≤ ⌊N n * d.val.2.1⌋ + 1 → ω a = η a) :
    field r c n ω d = field r c n η d := by
  have eq (k l : ℤ) (hk : ⌊N n * d.val.1.1⌋ ≤ k)
      (hl : l ≤ ⌊N n * d.val.2.1⌋ + 1) (i j : ℤ) :
      grid r c n ω k i l j = grid r c n η k i l j :=
    grid_local r c n ω η k i l j fun a ha hb => h a (hk.trans_lt ha) (hb.trans hl)
  change interp r c n ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2 =
    interp r c n η d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2
  unfold interp
  exact lin_same fun k hk _ => lin_same fun l _ hl =>
    lin_same fun i _ _ => lin_same fun j _ _ => eq k l hk hl i j

def away (d : Domain) := d.val.2.1 < 0 ∨ 0 < d.val.1.1

def joined (h : ℕ) := Function.uncurry (merge (band h))

theorem field_away (r : Rule) (c : Scales) {h : ℕ → ℕ}
    (small : Tendsto (fun n => (h n : ℝ) / N n) atTop (𝓝 0))
    {d : Domain} (hd : away d) :
    ∀ᶠ n in atTop, ∀ ω u v,
      field r c n (joined (h n) (ω,u)) d = field r c n (joined (h n) (ω,v)) d := by
  classical
  have hn (n : ℕ) : 0 < N n := by unfold N; positivity
  have cut : ∀ᶠ n in atTop, ⌊N n * d.val.2.1⌋ + 1 ≤ 0 ∨ (h n : ℤ) ≤ ⌊N n * d.val.1.1⌋ := by
    rcases hd with ht|hs
    · filter_upwards with n
      left
      have hp : ⌊N n * d.val.2.1⌋ < 0 :=
        Int.floor_lt.mpr (by simpa using mul_neg_of_pos_of_neg (hn n) ht)
      omega
    · filter_upwards [small.eventually (gt_mem_nhds hs)] with n hp
      right
      apply Int.le_floor.mpr
      rw [Int.cast_natCast,mul_comm]
      exact ((div_lt_iff₀ (hn n)).mp hp).le
  filter_upwards [cut] with n hc ω u v
  apply field_local
  intro a ha hb
  have hx : a ∉ band (h n) := by
    change ¬ (0 < a.1 + a.2 ∧ a.1 + a.2 ≤ h n)
    omega
  simp [joined, Function.uncurry,merge,hx]


/-- Same statement as KSZ.Work.REF01.RealComposition, in time-first order. -/
def Composes (K : Kernel) : Prop :=
  ∀ (r s t : ℝ) (hrs : r < s) (hst : s < t) (x y : ℝ),
    IsGreatest (range fun z : ℝ => K ⟨((r,x),(s,z)),hrs⟩ + K ⟨((s,z),(t,y)),hst⟩)
      (K ⟨((r,x),(t,y)),hrs.trans hst⟩)

def translate (d : Domain) (a : ℝ) : Domain :=
  ⟨((d.val.1.1 + a, d.val.1.2),(d.val.2.1 + a,d.val.2.2)),
    add_lt_add_left (show d.val.1.1 < d.val.2.1 from d.property) a⟩

theorem separate (X Y : Kernel) (hx : Composes X) (hy : Composes Y)
    (agree : ∀ d : Domain, away d → X d = Y d) : X = Y := by
  have edge (d : Domain) (hd : d.val.2.1 ≤ 0 ∨ 0 ≤ d.val.1.1) : X d = Y d := by
    have cont : Continuous (translate d) := by unfold translate; fun_prop
    have atzero : translate d 0 = d := by ext <;> simp [translate]
    have eq0 : X (translate d 0) = Y (translate d 0) := by
      have cl := isClosed_eq (X.continuous.comp cont) (Y.continuous.comp cont)
      rcases hd with ht|hs
      · have sub : Iio (0:ℝ) ⊆ {a | X (translate d a) = Y (translate d a)} :=
          fun a ha => agree _ (Or.inl (add_neg_of_nonpos_of_neg ht ha))
        exact closure_minimal sub cl (show (0:ℝ) ∈ closure (Iio (0:ℝ)) by simp)
      · have sub : Ioi (0:ℝ) ⊆ {a | X (translate d a) = Y (translate d a)} :=
          fun a ha => agree _ (Or.inr (add_pos_of_nonneg_of_pos hs ha))
        exact closure_minimal sub cl (show (0:ℝ) ∈ closure (Ioi (0:ℝ)) by simp)
    rwa [atzero] at eq0
  apply ContinuousMap.ext
  rintro ⟨⟨⟨r,x⟩,⟨t,y⟩⟩,hrt⟩
  rcases le_or_gt t 0 with h|ht
  · exact edge _ (.inl h)
  rcases le_or_gt 0 r with h|hr
  · exact edge _ (.inr h)
  have eq : (fun z : ℝ => X ⟨((r,x),(0,z)),hr⟩ + X ⟨((0,z),(t,y)),ht⟩) =
      (fun z : ℝ => Y ⟨((r,x),(0,z)),hr⟩ + Y ⟨((0,z),(t,y)),ht⟩) :=
    funext fun z => congrArg₂ (· + ·) (edge _ (.inl le_rfl)) (edge _ (.inr le_rfl))
  have hX := hx r 0 t hr ht x y
  rw [eq] at hX
  exact hX.unique (hy r 0 t hr ht x y)

abbrev Side := {d : Domain // away d}

instance : Nonempty Side := ⟨⟨⟨((1,0),(2,0)),by norm_num [KSZ.slab]⟩,Or.inr (by norm_num)⟩⟩

def observe (i : ℕ) (X : Kernel) : ℝ := X (denseSeq Side i).val

local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel

def sides (P : Law) (hc : ∀ᵐ K ∂(P : Measure Kernel), Composes K) : Sides P := by
  let D := toMeasurable (P : Measure Kernel) {K | ¬ Composes K}
  have hs : {K | ¬ Composes K} ⊆ D := subset_toMeasurable _ _
  have hm : MeasurableSet D := measurableSet_toMeasurable _ _
  have hz : (P : Measure Kernel) D = 0 := (measure_toMeasurable _).trans (ae_iff.mp hc)
  refine ⟨observe,fun i => continuous_eval_const _,Dᶜ,hm.compl,by rwa [compl_compl],?_⟩
  intro X hX Y hY h
  have hxy : (fun q : Side => X q.val) = (fun q : Side => Y q.val) :=
    (denseRange_denseSeq Side).equalizer (X.continuous.comp continuous_subtype_val)
      (Y.continuous.comp continuous_subtype_val) (funext fun i => h _ (.side i))
  exact separate X Y (Classical.byContradiction fun a => hX (hs a))
    (Classical.byContradiction fun a => hY (hs a))
    (fun d hd => congrFun hxy ⟨d,hd⟩)


/-- Two full fields coupled by sharing just the marks on layers 1,...,H.
The second field uses its own independent marks off that interval. -/
def jointField (r : Rule) (c : Scales) (e : Environment) (n j : ℕ) :
    ProbabilityMeasure (Kernel × Kernel) :=
  lawOf ((e.law : Measure Noise).prod (e.law : Measure Noise))
    (((field_meas r c n).comp (merge_meas (band (j+1)))).prodMk
      ((field_meas r c j).comp measurable_snd))

theorem long_law (r : Rule) (c : Scales) (e : Environment) (n j : ℕ) :
    lawOf ((e.law : Measure Noise).prod (e.law : Measure Noise))
        ((field_meas r c n).comp (merge_meas (band j))) = laws r c e n := by
  apply Subtype.ext
  exact (Measure.map_map (field_meas r c n) (merge_meas (band j))).symm.trans
    (congrArg (Measure.map (field r c n)) (merge_preserves e (band j)).map_eq)

theorem law_fst (P : Law) :
    lawOf ((P : Measure Kernel).prod (P : Measure Kernel))
      (measurable_fst (α := Kernel) (β := Kernel)) = P := Subtype.ext measurePreserving_fst.map_eq

theorem law_snd (P : Law) :
    lawOf ((P : Measure Kernel).prod (P : Measure Kernel))
      (measurable_snd (α := Kernel) (β := Kernel)) = P := Subtype.ext measurePreserving_snd.map_eq

/-- Starting from the kernel part of END04.Joint and REF01.RealComposition
the simultaneous long field and short kernel (completed independently
outside its slab) converge jointly to two independent copies of P. -/
theorem joint_field_limit (r : Rule) (c : Scales) (e : Environment) (P : Law)
    [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r c e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop)
    (small : Tendsto (fun n => N (j n) / N n) atTop (𝓝 0)) :
    Tendsto (fun n => jointField r c e n (j n)) atTop (𝓝 (P.prod P)) := by
  let μ := (e.law : Measure Noise)
  let ν := (P : Measure Kernel).prod (P : Measure Kernel)
  have hl : Measurable (Prod.fst : Kernel × Kernel → Kernel) := measurable_fst
  have hb : Measurable (Prod.snd : Kernel × Kernel → Kernel) := measurable_snd
  have h1 : lawOf ν hl = P := law_fst P
  have h2 : lawOf ν hb = P := law_snd P
  have h3 : lawOf ν (hl.prodMk hb) = P.prod P := Subtype.ext (Measure.map_id)
  have hi : (lawOf ν hl : Measure Kernel).InnerRegularCompactLTTop := by rw [h1]; infer_instance
  have h4 : ∀ᵐ K ∂(lawOf ν hl : Measure Kernel), Composes K := by rwa [h1]
  rw [← h3]
  apply RiemannResearch.Analysis.PrimeAirySlab.slab (ρ := μ) (η := μ) (ν := ν)
    (fun n => (field_meas r c n).comp (merge_meas (band (j n+1))))
    (fun n => field_meas r c (j n)) hl hb _ _ (indepFun_prod measurable_id measurable_id)
    (sides _ h4)
  · intro i
    refine field_away r c (h := fun n => j n + 1) ?_ (denseSeq Side i).property
    simpa only [Nat.cast_add,Nat.cast_one,N] using small
  · rw [h1]
    simp_rw [show μ = (e.law : Measure Noise) from rfl,long_law]
    exact conv
  · rw [h2]
    exact conv.comp grow


abbrev Sheet := C(ℝ × ℝ, ℝ)
scoped instance : MeasurableSpace Sheet := borel Sheet
scoped instance : BorelSpace Sheet := ⟨rfl⟩

def sectionPoints : C(ℝ × ℝ, Domain) :=
  ⟨fun p => ⟨((0,p.1),(1,p.2)),show (0:ℝ) < 1 from zero_lt_one⟩, by fun_prop⟩

def restrictUnit (K : Kernel) : Sheet := K.comp sectionPoints

theorem continuous_unit : Continuous restrictUnit :=
  ContinuousMap.continuous_precomp sectionPoints

theorem unit_grid (r : Rule) (c : Scales) (j : ℕ) (ω : Noise) (x y : ℝ) :
    restrictUnit (field r c j ω) (x,y) =
    lin (fun i => lin (fun l => grid r c j ω 0 i ((j+1:ℕ):ℤ) l)
       (station c j ((j+1:ℕ):ℤ) y)) (station c j 0 x) := by
  change interp r c j ω 0 x 1 y = _
  have hn : N j = (((j+1:ℕ):ℤ):ℝ) := by simp [N]
  unfold interp
  rw [mul_one,mul_zero,hn]
  simp only [lin_at]
  simpa only [Int.cast_zero] using lin_at
    (fun k => lin (fun i => lin (fun l => grid r c j ω k i ((j+1:ℕ):ℤ) l)
       (station c j ((j+1:ℕ):ℤ) y)) (station c j k x)) (0:ℤ)

theorem unit_merge (r : Rule) (c : Scales) (j : ℕ) (p : Noise × Noise) :
    restrictUnit (field r c j (joined (j+1) p)) =
    restrictUnit (field r c j p.2) := by
  classical
  ext ⟨x,y⟩
  rw [unit_grid,unit_grid]
  refine lin_same fun i _ _ => lin_same fun l _ _ => grid_local _ _ _ _ _ _ _ _ _ ?_
  intro a ha hb
  have ha' : a ∈ band (j+1) := ⟨ha,hb⟩
  simp [joined, Function.uncurry,merge,ha']

def jointUnit (r : Rule) (c : Scales) (e : Environment) (n j : ℕ) :=
  lawOf (e.law : Measure Noise)
    ((field_meas r c n).prodMk (continuous_unit.measurable.comp (field_meas r c j)))

def takeUnit (p : Kernel × Kernel) := (p.1,restrictUnit p.2)

theorem cont_takeUnit : Continuous takeUnit :=
  continuous_fst.prodMk (continuous_unit.comp continuous_snd)

theorem share_unit (r : Rule) (c : Scales) (e : Environment) (n j : ℕ) :
    (jointField r c e n j).map cont_takeUnit.measurable.aemeasurable = jointUnit r c e n j := by
  let μ := (e.law : Measure Noise)
  let f (ω : Noise) := (field r c n ω,restrictUnit (field r c j ω))
  let g (p : Noise × Noise) := (field r c n (joined (j+1) p),field r c j p.2)
  let m := joined (j+1)
  have hm : Measurable m := merge_meas (band (j+1))
  have hf : Measurable f :=
    (field_meas r c n).prodMk (continuous_unit.measurable.comp (field_meas r c j))
  have hg : Measurable g :=
    ((field_meas r c n).comp hm).prodMk ((field_meas r c j).comp measurable_snd)
  have he : takeUnit ∘ g = f ∘ m := funext fun p => Prod.ext rfl (unit_merge r c j p).symm
  apply Subtype.ext
  change ((μ.prod μ).map g).map takeUnit = μ.map f
  rw [Measure.map_map cont_takeUnit.measurable hg,he,← Measure.map_map hf hm]
  exact congrArg (Measure.map f) (merge_preserves e (band (j+1))).map_eq

/-- The actual KSZ kernel and the entire time-zero to time-one section of
the short kernel, computed on the SAME noise, have a product limit. -/
theorem unit_limit (r : Rule) (c : Scales) (e : Environment) (P : Law)
    [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r c e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop)
    (small : Tendsto (fun n => N (j n) / N n) atTop (𝓝 0)) :
    Tendsto (fun n => jointUnit r c e n (j n)) atTop
      (𝓝 ((P.prod P).map cont_takeUnit.measurable.aemeasurable)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (joint_field_limit r c e P conv comp grow small) cont_takeUnit
  simpa only [share_unit] using h

end RiemannResearch.Analysis.PrimeAiryLattice
