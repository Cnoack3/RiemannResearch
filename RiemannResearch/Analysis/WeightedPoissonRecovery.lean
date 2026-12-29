import RiemannResearch.Analysis.DistinctProbeProducts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal OnePoint
namespace RiemannResearch.Analysis.UnitProbe

/-!
Weighted measures and boundary reconstruction for UnitProbeReconstruction.md
(e262eef46fd4b238b5fd640d8558ca169d414446). We center the weight at zero.
The circle coordinates are (1,y)/(1+y²). The origin represents spatial
infinity. A separate OnePoint compactification handles diverging total mass.
-/
namespace Weighted

def circle : Set (ℝ × ℝ) := {p | p.2 ^ 2 = p.1 * (1 - p.1)}
abbrev Space := ↥circle

instance compactCircle : CompactSpace Space := by
  rw [← isCompact_iff_compactSpace]
  apply (isCompact_Icc (a := ((0:ℝ),(-1:ℝ))) (b := ((1:ℝ),(1:ℝ)))).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  rintro ⟨x,y⟩ (h : y^2 = x * (1-x))
  change (0 ≤ x ∧ -1 ≤ y) ∧ x ≤ 1 ∧ y ≤ 1
  constructor <;> constructor <;> nlinarith [sq_nonneg (x-1/2)]

def w (y : ℝ) : ℝ := 1 / (1 + y^2)
lemma wp (y : ℝ) : 0 < w y := by unfold w; positivity

def pt (y : ℝ) : Space := ⟨(w y,y*w y), by
  change (y*w y)^2 = w y * (1-w y)
  unfold w
  field_simp
  ring⟩

def far : Space := ⟨(0,0), by norm_num [circle]⟩

lemma cases_space (p : Space) : p = far ∨ ∃ y, p = pt y := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  change y^2 = x*(1-x) at h
  by_cases hx : x = 0
  · subst x
    have : y = 0 := by nlinarith
    subst y
    exact Or.inl rfl
  have hw : w (y/x) = x := by
    unfold w
    rw [div_eq_iff (by positivity : (1:ℝ) + (y/x)^2 ≠ 0)]
    field_simp
    nlinarith
  right
  refine ⟨y/x, Subtype.ext ?_⟩
  change (x,y) = (w (y/x), y/x*w (y/x))
  rw [hw, div_mul_cancel₀ _ hx]

lemma pt_inj : Function.Injective pt := by
  intro a b h
  have e := congrArg Subtype.val h
  change (w a,a*w a) = (w b,b*w b) at e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  rw [e₁] at e₂
  exact mul_right_cancel₀ (wp b).ne' e₂

lemma pt_ne (y : ℝ) : pt y ≠ far := by
  intro h
  exact (wp y).ne' (congrArg (fun p : Space => p.val.1) h)

abbrev M := FiniteMeasure Space
/-- Local mass inequality for the weighted clouds before taking weak closure. -/
def Good (μ : M) : Prop := ∀ U : Set Space, IsOpen U →
  ∀ c : ℝ, (∀ p ∈ U, c ≤ p.val.1) →
    (μ : Measure Space) U = 0 ∨ ENNReal.ofReal c ≤ (μ : Measure Space) (closure U)

abbrev States := ↥(closure {μ : M | Good μ})

/-- A support point in the weak limit retains its minimum mass. -/
theorem atom_bound (μ : States) {p : Space} (hp : p ∈ (μ.val : Measure Space).support) :
    ENNReal.ofReal p.val.1 ≤ (μ.val : Measure Space) {p} := by
  rw [Set.measure_eq_iInf_isOpen]
  refine le_iInf fun V => le_iInf fun hv => le_iInf fun ho => ?_
  apply le_of_forall_lt
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hct := hc'.trans_le (le_top : ENNReal.ofReal p.val.1 ≤ ⊤)
  have hcp : c.toReal < p.val.1 := (ENNReal.lt_ofReal_iff_toReal_lt hct.ne).mp hc'
  have hN : V ∩ {q : Space | c.toReal < q.val.1} ∈ 𝓝 p :=
    inter_mem (ho.mem_nhds (hv (mem_singleton _))) (isOpen_lt continuous_const
      (by fun_prop : Continuous (fun q : Space => q.val.1)) |>.mem_nhds hcp)
  obtain ⟨D,hD,hclosed,hDV⟩ := exists_mem_nhds_isClosed_subset hN
  let U := interior D
  have hU : p ∈ U := mem_interior_iff_mem_nhds.mpr hD
  have hopen : IsOpen U := isOpen_interior
  have hsub := (closure_minimal (show U ⊆ D from interior_subset) hclosed).trans hDV
  let L := 𝓝[ {ν : M | Good ν} ] μ.val
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp μ.property
  have ht : Tendsto (fun ν : M => ν) L (𝓝 μ.val) := nhdsWithin_le_nhds
  have hf : ∃ᶠ (ν : M) in L, (ν : Measure Space) U ≠ 0 := by
    by_contra! h
    have he : (fun ν : M => (ν : Measure Space) Uᶜ) =ᶠ[L]
        (fun ν : M => (ν.mass : ℝ≥0∞)) := by
      filter_upwards [h] with ν hν
      rw [measure_compl hopen.measurableSet (measure_ne_top _ _),hν,tsub_zero,
        FiniteMeasure.ennreal_mass]
    have hz := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hopen.isClosed_compl
    have hm : Tendsto (fun ν : M => (ν.mass : ℝ≥0∞)) L (𝓝 (μ.val.mass : ℝ≥0∞)) :=
      ENNReal.continuous_coe.continuousAt.tendsto.comp ht.mass
    rw [(hm.congr' he.symm).limsup_eq, FiniteMeasure.ennreal_mass,
      measure_compl hopen.measurableSet (measure_ne_top _ _)] at hz
    exact (not_lt_of_ge hz) (ENNReal.sub_lt_self (measure_ne_top _ _)
      (ne_of_gt ((Measure.mem_support_iff_forall _ |>.mp hp U (hopen.mem_nhds hU)).trans_le
        (measure_mono (subset_univ _))))
      (ne_of_gt (Measure.mem_support_iff_forall _ |>.mp hp U (hopen.mem_nhds hU))))
  have hfreq : ∃ᶠ (ν : M) in L, c ≤ (ν : Measure Space) (closure U) := by
    apply (hf.and_eventually (show ∀ᶠ ν in L, Good ν from self_mem_nhdsWithin)).mono
    rintro ν ⟨hne,hg⟩
    have he := (hg U hopen c.toReal (fun q hq =>
      (hsub (subset_closure hq)).2.le)).resolve_left hne
    rwa [ENNReal.ofReal_toReal hct.ne] at he
  exact hc.trans_le ((le_limsup_of_frequently_le hfreq).trans
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto ht isClosed_closure).trans
      (measure_mono (hsub.trans inter_subset_left))))

def den (z : ℂ) (p : Space) : ℂ := 1 + z^2 * p.val.1 - 2*z*p.val.2
def field (μ : M) (z : ℂ) := ∫ p, (den z p)⁻¹ ∂(μ : Measure Space)
def strip : Set ℂ := {z | |z.im| < 1}

lemma strip_open : IsOpen strip :=
  isOpen_lt Complex.continuous_im.abs continuous_const

lemma den_pt (z : ℂ) (y : ℝ) :
    den z (pt y) = (1 + (z-y)^2) * (w y : ℂ) := by
  change 1 + z^2 * (w y : ℂ) - 2*z*((y*w y : ℝ) : ℂ) = _
  unfold w
  push_cast
  have h : (1 : ℂ) + (y:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : (1:ℝ) + y^2 ≠ 0)
  field_simp
  ring

lemma den_far (z : ℂ) : den z far = 1 := by simp [den,far]

lemma re_den (z : ℂ) (y : ℝ) :
    (den z (pt y)).re = (1-z.im^2+(z.re-y)^2) * w y := by
  rw [den_pt]
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.add_re,
    Complex.one_re, Complex.ofReal_re, Complex.add_im, Complex.one_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im]
  ring

lemma den_ne {z : ℂ} (hz : z ∈ strip) (p : Space) : den z p ≠ 0 := by
  rcases cases_space p with rfl | ⟨y,rfl⟩
  · simp [den_far]
  have h : 0 < 1-z.im^2 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |z.im| < 1 from hz)
    nlinarith
  intro he
  have hh : 0 < (den z (pt y)).re := by rw [re_den]; have := wp y; positivity
  simp [he] at hh

lemma den_cont (z : ℂ) : Continuous (den z) := by unfold den; fun_prop

lemma analytic_field (μ : M) : AnalyticOnNhd ℂ (field μ) strip := by
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro z hz
  obtain ⟨D,hk,hi,hs⟩ := exists_compact_subset strip_open hz
  have hD := mem_interior_iff_mem_nhds.mp hi
  let J : ℂ → Space → ℂ := fun x p =>
    -(2*x*(p.val.1 : ℂ) - 2*(p.val.2 : ℂ)) / (den x p)^2
  have hJ : ContinuousOn (fun v : ℂ × Space => J v.1 v.2) (D ×ˢ univ) := by
    unfold J
    apply ContinuousOn.div
    · fun_prop
    · unfold den
      fun_prop
    · exact fun v hv => pow_ne_zero 2 (den_ne (hs hv.1) _)
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_univ (X := Space))).exists_bound_of_continuousOn hJ
  have h₀ (x : ℂ) (hx : x ∈ strip) : Continuous (fun p => (den x p)⁻¹) :=
    (den_cont x).inv₀ (den_ne hx)
  have hj : Continuous (J z) := by
    unfold J
    apply Continuous.div
    · fun_prop
    · exact (den_cont z).pow 2
    · exact fun p => pow_ne_zero _ (den_ne hz p)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (μ : Measure Space)) (F := fun x p => (den x p)⁻¹) (F' := J)
    (bound := fun _ => C) hD ?_ ((h₀ z hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hj.aestronglyMeasurable ?_
    (integrable_const _) ?_).2.differentiableAt.differentiableWithinAt
  · exact (strip_open.eventually_mem hz).mono fun x hx => (h₀ x hx).aestronglyMeasurable
  · exact ae_of_all _ fun p x hx => hC (x,p) ⟨hx,mem_univ _⟩
  · refine ae_of_all _ fun p x hx => ?_
    have hd : HasDerivAt (fun z => den z p)
        (2*x*(p.val.1 : ℂ) - 2*(p.val.2 : ℂ)) x := by
      simpa [den] using! ((((hasDerivAt_id' x).pow 2).mul_const (p.val.1 : ℂ)).const_add
        1).sub (((hasDerivAt_id' x).const_mul 2).mul_const (p.val.2 : ℂ))
    exact hd.inv (den_ne (hs hx) p)

def rad (x a : ℝ) (p : Space) : ℝ :=
  1 + (x^2 + a^2 - 1)*p.val.1 - 2*x*p.val.2

lemma rad_pt (x a y : ℝ) : rad x a (pt y) = (a^2+(x-y)^2)*w y := by
  change 1+(x^2+a^2-1)*w y - 2*x*(y*w y) = _
  unfold w
  field_simp
  ring

lemma rad_pos (x : ℝ) {a : ℝ} (ha : 0 < a) (p : Space) : 0 < rad x a p := by
  rcases cases_space p with rfl | ⟨y,rfl⟩
  · simp [rad,far]
  rw [rad_pt]
  have := wp y
  positivity

lemma rad_cont (x a : ℝ) : Continuous (rad x a) := by unfold rad; fun_prop

def kernel (x a : ℝ) (p : Space) := a / rad x a p

lemma kernel_cont (x : ℝ) {a : ℝ} (ha : 0 < a) : Continuous (kernel x a) :=
  continuous_const.div (rad_cont x a) fun p => (rad_pos x ha p).ne'

def total (μ : M) (x a : ℝ) := ∫ p, kernel x a p ∂(μ : Measure Space)

/-- The spatial atom contributes its mass times the requested width.
For unit probes this is an additive constant independent of the center. -/
theorem escaped_mass (μ : M) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    total μ x a = (μ : Measure Space).real {far} * a +
      ∫ p in ({far} : Set Space)ᶜ, kernel x a p ∂(μ : Measure Space) := by
  have he : EqOn (kernel x a) (fun _ => a) {far} := by
    intro p hp
    rw [mem_singleton_iff.mp hp]
    simp [kernel,rad,far]
  have hi : Integrable (kernel x a) (μ : Measure Space) :=
    (kernel_cont x ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [total,← integral_add_compl (measurableSet_singleton far) hi,
    setIntegral_congr_fun (measurableSet_singleton far) he,setIntegral_const,smul_eq_mul]

lemma field_real (μ : M) (x : ℝ) : field μ x = (total μ x 1 : ℂ) := by
  unfold field total
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp [kernel,rad,den]

def line (u t : ℝ) : ℂ := u + t * Complex.I
lemma in_strip (u : ℝ) : ∀ᶠ t in 𝓝[<] (1 : ℝ), line u t ∈ strip := by
  filter_upwards [self_mem_nhdsWithin, Eventually.filter_mono nhdsWithin_le_nhds
    (lt_mem_nhds (show (-1:ℝ) < 1 by norm_num))] with t ht ht'
  simpa [strip,line,abs_lt] using And.intro (show -1 < t from ht') (show t < 1 from ht)

lemma scaled_bound (u t : ℝ) (ht : line u t ∈ strip) (p : Space) :
    ‖((1-t^2 : ℝ) : ℂ) * (den (line u t) p)⁻¹‖ ≤ 3+2*u^2 := by
  have h : |t| < 1 := by simpa [strip,line] using ht
  have hd : 0 < 1-t^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,norm_inv,← div_eq_mul_inv]
  apply (div_le_iff₀ (norm_pos_iff.mpr (den_ne ht p))).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (by positivity))
  rcases cases_space p with rfl | ⟨y,rfl⟩
  · rw [den_far, Complex.one_re]
    nlinarith
  rw [re_den]
  simp only [line,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,
    mul_one,sub_zero,add_zero,zero_add,w]
  field_simp
  nlinarith [mul_nonneg hd.le (sq_nonneg (2*u-y)),
    sq_nonneg (t*(u-y)), sq_nonneg (u*(u-y)), sq_nonneg (u-y)]

lemma scaled_point (u : ℝ) (p : Space) :
    Tendsto (fun t : ℝ => ((1-t^2 : ℝ) : ℂ) * (den (line u t) p)⁻¹) (𝓝[<] 1)
      (𝓝 (({pt u} : Set Space).indicator (fun _ => (w u : ℂ)⁻¹) p)) := by
  by_cases h : p = pt u
  · subst p
    rw [indicator_of_mem (mem_singleton _)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [in_strip u] with t ht
    have he : den (line u t) (pt u) = ((1-t^2 : ℝ) : ℂ) * (w u : ℂ) := by
      rw [den_pt]
      simp [line,mul_pow,Complex.I_sq,sub_eq_add_neg]
    have hn := den_ne ht (pt u)
    rw [he] at hn ⊢
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hn), one_mul]
  rw [indicator_of_notMem (mt mem_singleton_iff.mp h)]
  have hn : den (line u 1) p ≠ 0 := by
    rcases cases_space p with rfl | ⟨y,rfl⟩
    · simp [den_far]
    have hy : u-y ≠ 0 := sub_ne_zero.mpr fun e => h (congrArg pt e.symm)
    have hr : 0 < (den (line u 1) (pt y)).re := by
      rw [re_den]
      simpa [line] using mul_pos (sq_pos_of_ne_zero hy) (wp y)
    exact fun e => by simp [e] at hr
  have hc : ContinuousAt (fun t : ℝ => ((1-t^2 : ℝ) : ℂ) *
      (den (line u t) p)⁻¹) 1 := by
    apply ContinuousAt.mul
    · fun_prop
    · refine ContinuousAt.inv₀ (f := fun t : ℝ => den (line u t) p) ?_ hn
      unfold den line
      fun_prop
  simpa using hc.continuousWithinAt (s := Iio 1) |>.tendsto

/-- The scaled strip value recovers the full multiplicity at u, including
all coincident labels. The spatial atom at infinity contributes zero. -/
theorem boundary (μ : M) (u : ℝ) :
    Tendsto (fun t : ℝ => ((1-t^2 : ℝ) : ℂ) * field μ (line u t)) (𝓝[<] 1)
      (𝓝 (((μ : Measure Space).real {pt u} : ℂ) * (w u : ℂ)⁻¹)) := by
  simp only [field,← integral_const_mul]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (μ : Measure Space)) (l := 𝓝[<] (1:ℝ))
    (F := fun t p => ((1-t^2 : ℝ) : ℂ) * (den (line u t) p)⁻¹)
    (f := ({pt u} : Set Space).indicator (fun _ => (w u : ℂ)⁻¹))
    (fun _ => 3+2*u^2)
    ((in_strip u).mono fun t ht => (continuous_const.mul
      ((den_cont _).inv₀ (den_ne ht))).aestronglyMeasurable)
    ((in_strip u).mono fun t ht => ae_of_all _ (scaled_bound u t ht))
    (integrable_const _) (ae_of_all _ (scaled_point u))
  rw [integral_indicator_const _ (measurableSet_singleton _), Complex.real_smul] at hlim
  exact hlim

/-- The rational centers accumulate at the interior point zero. -/
lemma field_eq (μ ν : M) (h : ∀ q : Center, total μ (loc q) 1 = total ν (loc q) 1) :
    EqOn (field μ) (field ν) strip := by
  have hc : Convex ℝ strip := by
    have he : strip = Complex.imCLM ⁻¹' Ioo (-1) 1 := by
      ext z
      change |z.im| < 1 ↔ -1 < z.im ∧ z.im < 1
      exact abs_lt
    rw [he]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  refine (analytic_field μ).eqOn_of_preconnected_of_frequently_eq (analytic_field ν)
    hc.isPreconnected (show (0:ℂ) ∈ strip by simp [strip]) ?_
  intro hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hε zero_lt_one)
  have h1 := (lt_min_iff.mp hq').2
  let r : Center := ⟨q,by exact_mod_cast hq,by exact_mod_cast h1⟩
  have hne : (loc r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  refine hball (a := (loc r : ℂ)) ⟨?_,hne⟩ ?_
  · rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < loc r from hq)]
    exact (lt_min_iff.mp hq').1
  · change field μ (loc r) = field ν (loc r)
    rw [field_real,field_real,h]

lemma finite_atoms_eq (μ ν : M) (h : EqOn (field μ) (field ν) strip) (u : ℝ) :
    (μ : Measure Space) {pt u} = (ν : Measure Space) {pt u} := by
  have ht := (boundary μ u).congr' (f₂ := fun t => ((1-t^2 : ℝ) : ℂ) * field ν (line u t))
    ((in_strip u).mono fun t ht => congrArg (fun z => ((1-t^2 : ℝ) : ℂ) * z) (h ht))
  have he := tendsto_nhds_unique ht (boundary ν u)
  have hn : (w u : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (wp u).ne')
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (Complex.ofReal_injective (mul_right_cancel₀ hn he))

lemma mass_eq (μ ν : M) (h : EqOn (field μ) (field ν) strip) :
    (μ : Measure Space) univ = (ν : Measure Space) univ := by
  have e := h (show (0:ℂ) ∈ strip by simp [strip])
  have hm : μ univ = ν univ := by simpa [field,den,Complex.real_smul] using e
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hm]

lemma support_countable (μ : States) : (μ.val : Measure Space).support.Countable := by
  apply (Set.Countable.insert far (Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := (μ.val : Measure Space)) (As := fun p => {p})
    (fun _ => measurableSet_singleton _) (fun _ _ h => Set.disjoint_singleton.mpr h))).mono
  intro p hp
  rcases cases_space p with rfl | ⟨u,rfl⟩
  · exact mem_insert _ _
  exact mem_insert_of_mem _ ((ENNReal.ofReal_pos.mpr (wp u)).trans_le (atom_bound μ hp))

/-- After matching all finite atoms, only the mass at the origin of the circle
remains. Evaluation at zero in the strip determines the total mass. -/
theorem determine (μ ν : States) (h : ∀ q : Center,
    total μ.val (loc q) 1 = total ν.val (loc q) 1) : μ = ν := by
  have hh := field_eq μ.val ν.val h
  let A := (μ.val : Measure Space).support ∪ (ν.val : Measure Space).support
  have hA : A.Countable := (support_countable μ).union (support_countable ν)
  have ha : A ∈ ae (μ.val : Measure Space) :=
    mem_of_superset Measure.support_mem_ae subset_union_left
  have hb : A ∈ ae (ν.val : Measure Space) :=
    mem_of_superset Measure.support_mem_ae subset_union_right
  have outside (s : Set Space) (hs : far ∉ s) :
      (μ.val : Measure Space) s = (ν.val : Measure Space) s := by
    have hcount := hA.mono (show s ∩ A ⊆ A from inter_subset_right)
    rw [← measure_inter_conull (s := s) (t := A) ha,← measure_inter_conull (s := s) (t := A) hb]
    have := hcount.to_subtype
    have he : s ∩ A = ⋃ p : ↥(s ∩ A), ({p.val} : Set Space) := by ext; simp
    have hd : Pairwise (Function.onFun Disjoint (fun p : ↥(s ∩ A) => ({p.val} : Set Space))) :=
      fun _ _ hne => Set.disjoint_singleton.mpr (mt Subtype.ext hne)
    rw [he,measure_iUnion hd (fun _ => measurableSet_singleton _),
      measure_iUnion hd (fun _ => measurableSet_singleton _)]
    apply tsum_congr
    intro p
    rcases cases_space p.val with e | ⟨y,e⟩
    · exact (hs (e ▸ p.property.1)).elim
    · rw [e,finite_atoms_eq μ.val ν.val hh]
  apply Subtype.ext
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  by_cases hfar : far ∈ s
  · have hc := outside sᶜ (by simpa using hfar)
    calc
      _ = (μ.val : Measure Space) univ - (μ.val : Measure Space) sᶜ := by
        simpa using measure_compl hs.compl (measure_ne_top (μ.val : Measure Space) sᶜ)
      _ = _ := by rw [hc,mass_eq _ _ hh,← measure_compl hs.compl (measure_ne_top _ _),compl_compl]
  exact outside s hfar

theorem compact_mass (B : ℝ≥0) : IsCompact {μ : States | μ.val.mass ≤ B} :=
  isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Space B)

lemma continuous_total (x : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous fun μ : States => total μ.val x a := by
  exact (FiniteMeasure.continuous_iff_forall_continuousMap_continuous_integral.mp
    (show Continuous (fun μ : States => μ.val) from continuous_subtype_val))
      ⟨_,kernel_cont x ha⟩

lemma total_growth (x : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun μ : States => total μ.val x a) (coclosedCompact States) atTop := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn
    ⟨far,mem_univ _⟩ (kernel_cont x ha).continuousOn
  have hm : 0 < kernel x a p := div_pos ha (rad_pos x ha p)
  apply tendsto_atTop.2
  intro b
  let B := (b / kernel x a p).toNNReal
  refine (hasBasis_coclosedCompact.eventually_iff).mpr
    ⟨_,⟨(compact_mass B).isClosed,compact_mass B⟩,?_⟩
  intro μ hμ
  have hu : B < μ.val.mass := lt_of_not_ge hμ
  have hu' : b / kernel x a p ≤ (μ.val.mass : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hu.le)
  apply ((div_le_iff₀ hm).mp hu').trans
  have he : (μ.val.mass : ℝ) = (μ.val : Measure Space).real univ := by
    rw [Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [he,← smul_eq_mul,← integral_const]
  exact integral_mono (integrable_const _)
    ((kernel_cont x ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun q => hp (mem_univ q))

def test (x a c : ℝ) (μ : OnePoint States) : ℝ :=
  μ.elim 0 (fun ν => Real.exp (-(c * total ν.val x a)))

lemma test_cont (x : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Continuous (test x a c) := by
  rw [OnePoint.continuous_iff]
  exact ⟨Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((total_growth x ha).const_mul_atTop hc)),
    (continuous_const.mul (continuous_total x ha)).neg.rexp⟩

lemma test_mem (q : Center) (μ : OnePoint States) :
    test (loc q) 1 (1/Real.pi) μ ∈ Icc (0:ℝ) 1 := by
  induction μ using OnePoint.rec with
  | infty => exact ⟨le_rfl,zero_le_one⟩
  | coe ν =>
    have hn : 0 ≤ total ν.val (loc q) 1 :=
      integral_nonneg fun p => (div_pos one_pos (rad_pos (loc q) one_pos p)).le
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by positivity) hn))⟩

def observe (μ : OnePoint States) : Cube := fun q =>
  ⟨_,test_mem q μ⟩

lemma embedding : IsClosedEmbedding observe := by
  have hc : Continuous observe := continuous_pi fun q =>
    (test_cont (loc q) one_pos (by positivity : 0 < 1/Real.pi)).subtype_mk _
  apply hc.isClosedEmbedding
  intro μ ν he
  have h (q : Center) := congrArg (fun z : Cube => (z q).val) he
  let q₀ : Center := ⟨1/2,by norm_num,by norm_num⟩
  induction μ using OnePoint.rec with
  | infty =>
    induction ν using OnePoint.rec with
    | infty => rfl
    | coe ν => exact ((Real.exp_pos _).ne' (h q₀).symm).elim
  | coe μ =>
    induction ν using OnePoint.rec with
    | infty => exact ((Real.exp_pos _).ne' (h q₀)).elim
    | coe ν =>
      apply congrArg ((↑) : States → OnePoint States)
      apply determine
      intro q
      exact mul_left_cancel₀ (by positivity : (1:ℝ)/Real.pi ≠ 0)
        (neg_injective (Real.exp_injective (h q)))

/-- Tietze extension from the compact image, including the zero reading. -/
theorem extension (x : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∃ f : C(Cube, ℝ), ∀ μ : States,
      Real.exp (-(c * total μ.val x a)) = f (observe μ) := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨1, fun μ => by simp⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' embedding
    (⟨_,test_cont x ha hc⟩ : C(OnePoint States,ℝ))
  exact ⟨g, fun μ => (congrFun hg (μ : OnePoint States)).symm⟩

theorem represent {ι : Type} [Countable ι] (y m : ι → ℝ) (hm : ∀ i, 1 ≤ m i)
    (hs : Summable (fun i => m i * w (y i))) :
    ∃ μ : States, ∀ x a c : ℝ, 0 < a →
      (∑' i, m i * (c * (a / (a^2+(x-y i)^2)))) = c * total μ.val x a := by
  classical
  let v := fun i => m i * w (y i)
  have hv (i : ι) : 0 ≤ v i := mul_nonneg (zero_le_one.trans (hm i)) (wp _).le
  let F := fun i => ENNReal.ofReal (v i) • Measure.dirac (pt (y i))
  let ρ := Measure.sum F
  have hρ : IsFiniteMeasure ρ := by
    constructor
    change Measure.sum F univ < ⊤
    rw [Measure.sum_apply F MeasurableSet.univ]
    simp only [F,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,
      mul_one,← ENNReal.ofReal_tsum_of_nonneg hv hs]
    exact ENNReal.ofReal_lt_top
  let ν : M := ⟨ρ,hρ⟩
  have hg : Good ν := by
    intro U ho b hb
    change ρ U = 0 ∨ ENNReal.ofReal b ≤ ρ (closure U)
    by_cases hi : ∃ i, pt (y i) ∈ U
    · obtain ⟨i,hi⟩ := hi
      right
      apply le_trans _ (measure_mono (subset_closure (s := U)) (μ := ρ))
      rw [show ρ = Measure.sum F from rfl,Measure.sum_apply _ ho.measurableSet]
      refine le_trans ?_ (show F i U ≤ ∑' j, F j U from ENNReal.le_tsum i)
      simp only [F,Measure.smul_apply,Measure.dirac_apply_of_mem hi,smul_eq_mul,mul_one]
      exact ENNReal.ofReal_le_ofReal ((hb _ hi).trans (le_mul_of_one_le_left (wp _).le (hm i)))
    left
    push Not at hi
    rw [show ρ = Measure.sum F from rfl,Measure.sum_apply _ ho.measurableSet]
    simp [F, Measure.dirac_apply' _ ho.measurableSet,hi]
  refine ⟨⟨ν,subset_closure hg⟩,?_⟩
  intro x a c ha
  change _ = c * ∫ p, kernel x a p ∂Measure.sum F
  rw [integral_sum_measure (show Integrable (kernel x a) ρ from
    (kernel_cont x ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only [F]
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hv i),smul_eq_mul,
    kernel,rad_pt]
  unfold v
  have hw := wp (y i)
  field_simp
  <;> ring

end Weighted
end RiemannResearch.Analysis.UnitProbe
