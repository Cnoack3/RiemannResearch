import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set Topology
open scoped Real
noncomputable section
/-!
# Quenched path limits for the prime-phase lattice application

Christian Noack's lattice-path note, pp. 1–2 and 4–5. The frozen linear-form
argument is from the proof of (3.2) in the AI-generated text prompted by
Kołodziejek, Sorensen and Zeng, revision 73720f85, ksz.tex, §§3–4,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models .
The fixed-pair uniqueness input is motivated by Dauvergne–Ortmann–Virág,
arXiv:1812.00309, Theorem 12.1 and Lemma 13.2.

We work on a coupling. The site set is finite, time has been affinely
rescaled to [0,1], and space is in the moving frame. The model-specific
factorization, the parabolic bounds and local score limits are explicit
data. No independence of the lattice innovations is used in this reduction.
-/

namespace RiemannResearch.Analysis.PrimeAiryPath

abbrev Clock := Set.Icc (0 : ℝ) 1
abbrev Site := Clock × ℝ
abbrev Curve := C(Clock, ℝ)

/-- Parabolic control after fixing a coupling. The three inequalities are
only required on the sublevel set of loss at most one. At the two ends the
comparison is to the moving, discrete endpoints. -/
structure Geometry (V : ℕ → Finset Site) (D : ℕ → Site → ℝ) (g : Curve) where
  R : ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  hx : Tendsto x atTop (𝓝 (g ⟨0, by simp⟩))
  hy : Tendsto y atTop (𝓝 (g ⟨1, by simp⟩))
  envelope : ∀ n z, z ∈ V n → D n z ≤ 1 →
    z.2 ∈ Icc (-R) R ∧
    (z.2 - x n) ^ 2 ≤ R * (z.1 : ℝ) ∧
    (z.2 - y n) ^ 2 ≤ R * (1 - (z.1 : ℝ))
  /-- Limit of the centered full score, and of its two parts. -/
  whole : ℝ
  first : Site → ℝ
  last : Site → ℝ
  interior : ∀ (k : ℕ → ℕ) (z : ℕ → Site) (p : Site), Tendsto k atTop atTop →
    (∀ j, z j ∈ V (k j)) → Tendsto z atTop (𝓝 p) →
    0 < (p.1 : ℝ) → (p.1 : ℝ) < 1 →
    Tendsto (fun j => D (k j) (z j)) atTop (𝓝 (whole - first p - last p))
  strict : ∀ p : Site, 0 < (p.1 : ℝ) → (p.1 : ℝ) < 1 → p.2 ≠ g p.1 →
    first p + last p < whole

variable {V : ℕ → Finset Site} {D : ℕ → Site → ℝ} {g : Curve}

/-- Coarse parabolic upper bounds with a logarithm enlarged to linear
growth. This supplies all three constraints in Geometry.envelope. The
form with multiplication by t is valid even at a zero-length endpoint. -/
theorem parabolic_control {x y : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hx : ∀ n, |x n| ≤ C)
    (bound : ∀ n z, z ∈ V n →
      let L := C * (1 + |z.2|)
      ∃ a b u : ℝ, D n z = u - a - b ∧ -C ≤ u ∧ a ≤ L ∧ b ≤ L ∧
        (z.2 - x n) ^ 2 ≤ (z.1 : ℝ) * (L - a) ∧
        (z.2 - y n) ^ 2 ≤ (1 - (z.1 : ℝ)) * (L - b)) :
    ∃ R : ℝ, ∀ n z, z ∈ V n → D n z ≤ 1 →
      z.2 ∈ Icc (-R) R ∧ (z.2 - x n) ^ 2 ≤ R * (z.1 : ℝ) ∧
      (z.2 - y n) ^ 2 ≤ R * (1 - (z.1 : ℝ)) := by
  let A := 10 * (C + 1)
  let R := A + 2 * C * (1 + A) + C + 1
  have ha : 0 ≤ A := by unfold A; positivity
  have har : A ≤ R := by
    unfold R
    linarith [mul_nonneg hc ha]
  refine ⟨R, ?_⟩
  intro n z hV hd
  obtain ⟨a, b, u, hu, hl, hab, hbb, h1, h2⟩ := bound n z hV
  have ht := z.1.property
  have t0 : 0 ≤ (z.1 : ℝ) := ht.1
  have t1 : (z.1 : ℝ) ≤ 1 := ht.2
  have hdist := h1.trans (mul_le_of_le_one_left (sub_nonneg.mpr hab) t1)
  have xx : (x n) ^ 2 ≤ C ^ 2 := by
    nlinarith [sq_abs (x n), mul_nonneg (sub_nonneg.mpr (hx n))
      (add_nonneg hc (abs_nonneg (x n)))]
  have hw : |z.2| ≤ A := by
    by_contra! h
    have hbig := mul_pos (sub_pos.mpr h)
      (show 0 < |z.2| + A - 4 * C by unfold A; linarith [abs_nonneg z.2])
    unfold A at hbig
    nlinarith [sq_abs z.2, sq_nonneg (z.2 - 2 * x n), sq_nonneg C]
  have cap := mul_le_mul_of_nonneg_left hw hc
  refine ⟨abs_le.mp (hw.trans har), h1.trans ?_, h2.trans ?_⟩
  · rw [mul_comm R]
    apply mul_le_mul_of_nonneg_left _ t0
    unfold R
    linarith
  · rw [mul_comm R]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr t1)
    unfold R
    linarith

theorem Geometry.pins (G : Geometry V D g)
    {k : ℕ → ℕ} {z : ℕ → Site} {p : Site}
    (hk : Tendsto k atTop atTop) (hv : ∀ j, z j ∈ V (k j))
    (hp : Tendsto z atTop (𝓝 p)) (hd : ∀ j, D (k j) (z j) ≤ 1)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ j, D (k j) (z j) ≤ e j) : p.2 = g p.1 := by
  have ht : Tendsto (fun j => ((z j).1 : ℝ)) atTop (𝓝 (p.1 : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto p).comp hp)
  rcases (show 0 ≤ (p.1 : ℝ) from p.1.property.1).eq_or_lt with h|h
  · have hh := le_of_tendsto_of_tendsto
      ((((continuous_snd.tendsto p).comp hp).sub (G.hx.comp hk)).pow 2) (tendsto_const_nhds.mul ht)
      (Eventually.of_forall fun j => (G.envelope _ _ (hv j) (hd j)).2.1)
    have ht0 : p.1 = ⟨0, by simp⟩ := Subtype.ext h.symm
    rw [← h, mul_zero] at hh
    rw [ht0]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  rcases (show (p.1 : ℝ) ≤ 1 from p.1.property.2).eq_or_lt with h'|h'
  · have hh := le_of_tendsto_of_tendsto
      ((((continuous_snd.tendsto p).comp hp).sub (G.hy.comp hk)).pow 2)
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht))
      (Eventually.of_forall fun j => (G.envelope _ _ (hv j) (hd j)).2.2)
    have ht1 : p.1 = ⟨1, by simp⟩ := Subtype.ext h'
    rw [h', sub_self, mul_zero] at hh
    rw [ht1]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  by_contra ne
  have hh := le_of_tendsto_of_tendsto (G.interior k z p hk hv hp h h') he
    (Eventually.of_forall hs)
  linarith [G.strict p h h' ne]

/-- Uniform over the entire good set, including both short end segments. -/
theorem Geometry.near (G : Geometry V D g) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ V n, D n z ≤ e n → dist z.2 (g z.1) < δ := by
  classical
  by_contra fail
  rw [eventually_atTop] at fail
  push Not at fail
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds zero_lt_one))
  choose k hk z hz hD hfar using fun j => fail (max j N)
  have kt : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_left j N).trans (hk j)) tendsto_id
  have hd : ∀ j, D (k j) (z j) ≤ 1 :=
    fun j => (hD j).trans (hN _ ((le_max_right j N).trans (hk j))).le
  have sub : ∀ j, z j ∈ (univ : Set Clock) ×ˢ Icc (-G.R) G.R :=
    fun j => ⟨mem_univ _, (G.envelope _ _ (hz j) (hd j)).1⟩
  obtain ⟨p, _, φ, hφ, hp⟩ := (isCompact_univ.prod isCompact_Icc).tendsto_subseq sub
  have pe := G.pins (k := k ∘ φ) (kt.comp hφ.tendsto_atTop) (fun j => hz (φ j)) hp
    (fun j => hd (φ j)) (he.comp (kt.comp hφ.tendsto_atTop)) (fun j => hD (φ j))
  have bad : δ ≤ dist p.2 (g p.1) :=
    ge_of_tendsto (((continuous_snd.tendsto p).comp hp).dist
      ((g.continuous.tendsto _).comp ((continuous_fst.tendsto p).comp hp)))
      (Eventually.of_forall fun j => hfar (φ j))
  rw [pe, dist_self] at bad
  exact hδ.not_ge bad

local instance instCurve : MeasurableSpace Curve := borel Curve
local instance : BorelSpace Curve := ⟨rfl⟩

/-- A visit is an event in the actual space of continuous, interpolated paths. -/
def visit (z : Site) : Set Curve := {f | f z.1 = z.2}

def atom (g : Curve) : ProbabilityMeasure Curve :=
  ⟨Measure.dirac g, by infer_instance⟩

/-- Frozen numerator = prefix partition function times a continuation.
Any admissible choice of maximizing forms gives the same upper bound. -/
theorem visit_loss {μ : Measure Curve} {z : Site} {a b c d w : ℝ}
    (h : μ.real (visit z) = Real.exp (w * a) * d / Real.exp (w * c))
    (h' : d ≤ Real.exp (w * b)) :
    μ.real (visit z) ≤ Real.exp (-(w * (c - a - b))) := by
  rw [h]
  calc
    _ ≤ Real.exp (w * a) * Real.exp (w * b) / Real.exp (w * c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring

/-- A union over vertices, even when paths have ties. -/
theorem bad_mass (μ : Measure Curve) [IsFiniteMeasure μ] (s : Finset Site)
    (d : Site → ℝ) {w : ℝ} (hw : 0 < w) (e : ℝ)
    (bound : ∀ z ∈ s, μ.real (visit z) ≤ Real.exp (-(w * d z))) :
    μ.real (⋃ z ∈ s, {f : Curve | f ∈ visit z ∧ e < d z}) ≤
      (s.card : ℝ) * Real.exp (-(w * e)) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z hz => ?_
  by_cases h : e < d z
  · exact (measureReal_mono (fun _ hf => hf.1)).trans
      ((bound z hz).trans (Real.exp_le_exp.mpr (by nlinarith)))
  · simp [h, (Real.exp_pos _).le]

/-- Geometric condition for a polygonal interpolation with mesh at most r.
Each ordinate lies between the ordinates of two nearby visited vertices. -/
def Polygon (s : Finset Site) (r : ℝ) (f : Curve) : Prop :=
  ∀ t : Clock, ∃ u ∈ s, ∃ v ∈ s, f ∈ visit u ∧ f ∈ visit v ∧
    dist u.1 t ≤ r ∧ dist v.1 t ≤ r ∧ u.2 ≤ f t ∧ f t ≤ v.2

theorem polygon_distance {s : Finset Site} {r δ : ℝ} (hδ : 0 < δ) {f : Curve}
    (h : Polygon s r f)
    (modg : ∀ t u : Clock, dist t u ≤ r → dist (g t) (g u) < δ)
    (good : ∀ z ∈ s, f ∈ visit z → dist z.2 (g z.1) < δ) :
    dist f g ≤ 2 * δ := by
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ 2 * δ)).2
  intro t
  obtain ⟨u, hu, v, hv, hfu, hfv, hu', hv', hl, hr⟩ := h t
  have u1 := (dist_triangle u.2 (g u.1) (g t)).trans_lt
    (add_lt_add (good u hu hfu) (modg _ _ hu'))
  have v1 := (dist_triangle v.2 (g v.1) (g t)).trans_lt
    (add_lt_add (good v hv hfv) (modg _ _ hv'))
  rw [Real.dist_eq, abs_lt] at u1 v1
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The precise inputs for a bound uniform in the environment. A path
outside the declared polygonal support has measure zero. -/
structure Support (V : ℕ → Finset Site) (D : ℕ → Site → ℝ)
    (Q : ℕ → ProbabilityMeasure Curve) (w : ℕ → ℝ) : Prop where
  charge : ∀ n z, z ∈ V n →
    (Q n : Measure Curve).real (visit z) ≤ Real.exp (-(w n * D n z))
  mesh : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n,
    (Q n : Measure Curve).real {f | ¬Polygon (V n) (r n) f} = 0

/-- Weak convergence in the uniform path topology. No density of the
path law, finite-dimensional replacement, or uniqueness at varying
endpoints is needed. -/
theorem quenched_limit (G : Geometry V D g)
    {Q : ℕ → ProbabilityMeasure Curve} {w e : ℕ → ℝ}
    (S : Support V D Q w) (hw : ∀ᶠ n in atTop, 0 < w n)
    (he : Tendsto e atTop (𝓝 0))
    (hb : Tendsto (fun n => ((V n).card : ℝ) * Real.exp (-(w n * e n))) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 (atom g)) := by
  obtain ⟨r, hr, hr0⟩ := S.mesh
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  by_cases h : g ∈ F
  · change _ ≤ ((Measure.dirac g).real F)
    rw [Measure.real, Measure.dirac_apply_of_mem h, ENNReal.toReal_one]
    exact limsup_le_of_le (isBoundedUnder_of ⟨(0 : ℝ), fun _ => measureReal_nonneg⟩
      |>.isCoboundedUnder_le) (Eventually.of_forall fun _ => measureReal_le_one)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ f in 𝓝 g, f ∉ F from hF.isOpen_compl.mem_nhds h)
  have hq : 0 < δ / 3 := by positivity
  obtain ⟨a, ha, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) _ hq
  have main : Tendsto (fun n => (Q n : Measure Curve).real F) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [G.near he _ hq, hr.eventually (gt_mem_nhds ha), hw] with n hg hn hnw
    let B := ⋃ z ∈ V n, {f : Curve | f ∈ visit z ∧ e n < D n z}
    have sub : F ⊆ {f | ¬Polygon (V n) (r n) f} ∪ B := by
      intro f hf
      by_contra hn'
      have bf : f ∉ B := fun hB => hn' (Or.inr hB)
      have poly : Polygon (V n) (r n) f := by
        by_contra h'
        exact hn' (Or.inl h')
      have H : dist f g ≤ 2 * (δ / 3) := by
        refine polygon_distance hq poly (fun _ _ hlt => hm (hlt.trans_lt hn)) ?_
        intro z hz hzf
        apply hg z hz
        by_contra! ed
        exact bf (mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨hz, hzf, ed⟩⟩)
      exact hd (show dist f g < δ by linarith) hf
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [hr0 n, zero_add]
    exact bad_mass _ _ (D n) hnw _ (S.charge n)
  rw [main.limsup_eq]
  exact measureReal_nonneg

/-- The vertex union has size cost C/n² at the logarithmic threshold. -/
theorem log_budget {s : Finset Site} {n : ℕ} {C w : ℝ} (hn : 0 < (n : ℝ)) (hw : 0 < w)
    (hc : (s.card : ℝ) ≤ C * (n : ℝ) ^ 2) :
    (s.card : ℝ) * Real.exp (-(w * (4 * Real.log n / w))) ≤ C / (n : ℝ) ^ 2 := by
  have he : Real.exp (-(w * (4 * Real.log n / w))) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [Real.exp_neg, show w * (4 * Real.log n / w) = 4 * Real.log n by field_simp]
    have ht := Real.exp_nat_mul (Real.log n) 4
    rw [Real.exp_log hn] at ht
    norm_num at ht
    rw [ht]
  rw [he]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((n : ℝ) ^ 4)⁻¹)).trans ?_
  exact le_of_eq (by field_simp)

theorem kpz_limit (G : Geometry V D g)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {Q : ℕ → ProbabilityMeasure Curve} {c C : ℝ} (hc : 0 < c)
    (S : Support V D Q (fun n => c * (N n : ℝ) ^ (1 / 3 : ℝ)))
    (hcV : ∀ᶠ n in atTop, ((V n).card : ℝ) ≤ C * (N n : ℝ) ^ 2) :
    Tendsto Q atTop (𝓝 (atom g)) := by
  let w := fun n : ℕ => c * (N n : ℝ) ^ (1 / 3 : ℝ)
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (N n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_gt_atTop 0)
  have hw : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [hn] with n h
    exact mul_pos hc (Real.rpow_pos_of_pos h _)
  refine quenched_limit G (e := fun n => 4 * Real.log (N n) / w n) S hw ?_ ?_
  · have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
    have hz := (hl.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul (4 / c)
    rw [mul_zero] at hz
    exact hz.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply, w]; ring)
  · have h2 : Tendsto (fun n : ℕ => (N n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hN)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (a := C) h2)
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hn, hw, hcV] with n h h' h''
    exact log_budget h h' h''

open scoped BoundedContinuousFunction

/-- Realize arbitrary random-element laws on a coupling. Equality of
the integrals here only identifies each marginal, with no limit input. -/
def Represents {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure Ω) (X : Ω → E) (L : ProbabilityMeasure E) : Prop :=
  ∀ f : E →ᵇ ℝ, AEStronglyMeasurable (fun ω => f (X ω)) μ ∧
    (∫ x, f x ∂(L : Measure E)) = ∫ ω, f (X ω) ∂μ

theorem weak_from_coupling {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → E} {Y : Ω → E} {L : ℕ → ProbabilityMeasure E} {l : ProbabilityMeasure E}
    (hL : ∀ n, Represents μ (X n) (L n)) (hl : Represents μ Y l)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto L atTop (𝓝 l) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [(hl f).2, fun n => (hL n f).2]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (hL n f).1) (integrable_const _)
    (fun n => ae_of_all μ fun ω => f.norm_coe_le_norm _) ?_
  filter_upwards [h] with ω hω
  exact (f.continuous.tendsto _).comp hω

abbrev Joint (E ι : Type*) := E × (ι → ProbabilityMeasure Curve)

/-- Field jointly with all conditional path measures. The laws can live
on a different probability space from the coupled realizations. -/
theorem joint_path_limit {Ω E ι : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace (Joint E ι)] [OpensMeasurableSpace (Joint E ι)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ → Ω → E} {L : Ω → E}
    {Q : ℕ → Ω → ι → ProbabilityMeasure Curve} {Γ : Ω → ι → Curve}
    {laws : ℕ → ProbabilityMeasure (Joint E ι)} {law : ProbabilityMeasure (Joint E ι)}
    {N : ℕ → ℕ} (meshIndex : Tendsto N atTop atTop)
    (hN : ∀ n, Represents μ (fun ω => (M n ω, Q n ω)) (laws n))
    (hL : Represents μ (fun ω => (L ω, fun i => atom (Γ ω i))) law)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)) ∧
      ∀ i, ∃ (V : ℕ → Finset Site) (D : ℕ → Site → ℝ) (c C : ℝ),
        Nonempty (Geometry V D (Γ ω i)) ∧ 0 < c ∧
        Support V D (fun n => Q n ω i) (fun n => c * (N n : ℝ) ^ (1 / 3 : ℝ)) ∧
        ∀ᶠ n in atTop, ((V n).card : ℝ) ≤ C * (N n : ℝ) ^ 2) :
    Tendsto laws atTop (𝓝 law) := by
  apply weak_from_coupling hN hL
  filter_upwards [h] with ω hω
  refine hω.1.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  obtain ⟨_, _, _, _, ⟨G⟩, hc, hS, hV⟩ := hω.2 i
  exact kpz_limit G meshIndex hc hS hV

/-- A bounded-envelope coupling can be chosen on a further subsequence.
The limiting joint law must be the same on every such choice. -/
theorem recover_full_limit {Y : Type*} [TopologicalSpace Y] {u : ℕ → Y} {v : Y}
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun j => u (k (φ j))) atTop (𝓝 v)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_def.mpr
  intro s hs
  change ∀ᶠ n in atTop, u n ∈ s
  by_contra fail
  rw [eventually_atTop] at fail
  push Not at fail
  choose k hk bad using fail
  obtain ⟨φ, _, ht⟩ := h k (tendsto_atTop_mono hk tendsto_id)
  obtain ⟨j, hj⟩ := (ht.eventually hs).exists
  exact bad (φ j) hj

end RiemannResearch.Analysis.PrimeAiryPath
