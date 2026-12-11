import RiemannResearch.Analysis.PrimeOrbitResolvent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # First variation with multiplicities at repeated Haar eigenvalues

Source: user-provided question. Both dimension comparisons are explicit.
The lower bound lifts vectors of the compressed operator. The upper bound
projects the empirical window twice and uses the gap at the selected slope.
-/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow

def compression (h : HilbertSpace) (d : ℝ) (B : Operator) :
    level h d →L[ℂ] level h d :=
  ((level h d).orthogonalProjectionOnto.comp B).comp (level h d).subtypeL

variable {h : HilbertSpace} {d M t : ℝ} {F B : Operator} {μ : ℂ}

theorem compression_symm (h : HilbertSpace) (d : ℝ) (hb : B.IsSymmetric) :
    (compression h d B).IsSymmetric := by
  intro x y
  change ⟪(level h d).orthogonalProjectionOnto (B x), y⟫_ℂ =
    ⟪x, (level h d).orthogonalProjectionOnto (B y)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hb _ _

abbrev slopeSpace (h : HilbertSpace) (d : ℝ) (B : Operator) (μ : ℂ) :=
  eigenspace (compression h d B).toLinearMap μ

theorem slope_gap [FiniteDimensional ℂ (level h d)] (B : Operator) (μ : ℂ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ y ∈ (slopeSpace h d B μ)ᗮ,
      ‖y‖ ≤ G * ‖compression h d B y - μ • y‖ := by
  let V := slopeSpace h d B μ
  let f : Vᗮ →ₗ[ℂ] level h d :=
    ((compression h d B).toLinearMap - μ • LinearMap.id).comp (Vᗮ).subtype
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hy' : (y : level h d) ∈ V := mem_eigenspace_iff.mpr (sub_eq_zero.mp hy)
    exact Subtype.ext (inner_self_eq_zero.mp
      (Submodule.inner_right_of_mem_orthogonal hy' y.property))
  obtain ⟨G,hG,hf'⟩ := f.exists_antilipschitzWith hf
  exact ⟨G,G.coe_nonneg,fun y hy => ZeroHomClass.bound_of_antilipschitz f hf' ⟨y,hy⟩⟩

def width (M t : ℝ) (F B : Operator) (μ : ℂ) : ℝ :=
  ‖F - B‖ + t * ((‖F‖ + ‖μ‖) * (M * ‖B‖)) + t

def leakage (M t : ℝ) (F : Operator) (μ : ℂ) (r : ℝ) : ℝ :=
  M * (t * (‖F‖ + ‖μ‖ + r))

abbrev movingWindow (h : HilbertSpace) (d t : ℝ) (F : Operator) (μ : ℂ) (r : ℝ) :=
  window (perturb h t F) ((d : ℂ) + (t : ℂ) * μ) (t * r)

variable (hg : Isolated h d M)

def liftVec (B : Operator) (t : ℝ) : level h d →ₗ[ℂ] HilbertSpace :=
  (level h d).subtype + (t : ℂ) •
    ((reduced hg).toLinearMap.comp (B.toLinearMap.comp (level h d).subtype))

theorem lift_norm (B : Operator) (t : ℝ) (x : level h d) :
    ‖x‖ ≤ ‖liftVec hg B t x‖ := by
  have h1 : (level h d).starProjection (liftVec hg B t x) = (x : HilbertSpace) := by
    change (level h d).starProjection ((x : HilbertSpace) + (t : ℂ) • reduced hg (B x)) = _
    rw [map_add, map_smul, reduced_project, Submodule.starProjection_mem_subspace_eq_self,
      smul_zero, add_zero]
  have hx := (level h d).norm_starProjection_apply_le (liftVec hg B t x)
  rw [h1] at hx
  exact hx

theorem lift_identity {x : level h d} (hx : x ∈ slopeSpace h d B μ) :
    perturb h t F (liftVec hg B t x) -
      ((d : ℂ) + (t : ℂ) * μ) • liftVec hg B t x =
    (t : ℂ) • ((F - B) (x : HilbertSpace) +
      (t : ℂ) • (F (reduced hg (B x)) - μ • reduced hg (B x))) := by
  have hx1 : haarOp h x = (d : ℂ) • (x : HilbertSpace) := mem_eigenspace_iff.mp x.property
  have hx2 : (level h d).starProjection (B x) = μ • (x : HilbertSpace) :=
    congrArg (fun v : level h d => (v : HilbertSpace)) (mem_eigenspace_iff.mp hx)
  have he := reduced_right hg (B x)
  rw [hx2] at he
  have hy : haarOp h (reduced hg (B x)) =
      (d : ℂ) • reduced hg (B x) - (B x - μ • (x : HilbertSpace)) := by rw [← he]; abel
  let y := reduced hg (B x)
  change perturb h t F ((x : HilbertSpace) + (t : ℂ) • y) -
    ((d : ℂ) + (t : ℂ) * μ) • ((x : HilbertSpace) + (t : ℂ) • y) = _
  unfold y
  rw [perturb, add_apply, smul_apply, map_add, map_smul, hx1, hy, map_add, map_smul,
    sub_apply]
  simp only [smul_add, add_smul, smul_sub, mul_smul]
  rw [smul_comm (d : ℂ) (t : ℂ), smul_comm μ (t : ℂ)]
  abel

include hg in
theorem lift_injection (ht : 0 < t)
    (hc : IsCompactOperator (perturb h t F)) (ha : (perturb h t F).IsSymmetric)
    (μ : ℂ) [FiniteDimensional ℂ (movingWindow h d t F μ (width M t F B μ))] :
    ∃ f : slopeSpace h d B μ →ₗ[ℂ] movingWindow h d t F μ (width M t F B μ),
      Function.Injective f := by
  let W := movingWindow h d t F μ (width M t F B μ)
  refine ⟨W.orthogonalProjectionOnto.toLinearMap.comp
    ((liftVec hg B t).comp (slopeSpace h d B μ).subtype),?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  let x := (v : level h d)
  let y := reduced hg (B x)
  have ho : liftVec hg B t x ∈ Wᗮ := W.orthogonalProjectionOnto_eq_zero_iff.mp hv
  have hm := hg.1
  have hr : 0 < t * width M t F B μ := by unfold width; positivity
  have hb := lower hc ha hr.le ho
  rw [lift_identity hg (x := x) (μ := μ) (B := B) v.property] at hb
  have ht' : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [norm_smul, ht'] at hb
  have h0 := (mul_le_mul_of_nonneg_left (lift_norm hg B t x) hr.le).trans hb
  rw [mul_assoc] at h0
  have h1 := le_of_mul_le_mul_left h0 ht
  have hy : ‖y‖ ≤ M * (‖B‖ * ‖x‖) :=
    (reduced_bound hg _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) hm.le)
  have h2 : ‖F y - μ • y‖ ≤ (‖F‖ + ‖μ‖) * (M * (‖B‖ * ‖x‖)) := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, add_mul]
    exact add_le_add ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have h3 := h1.trans (norm_add_le _ _)
  rw [norm_smul, ht'] at h3
  have h4 : width M t F B μ * ‖x‖ ≤
      ‖F-B‖ * ‖x‖ + t * ((‖F‖ + ‖μ‖) * (M * (‖B‖ * ‖x‖))) :=
    h3.trans (add_le_add ((F-B).le_opNorm _) (mul_le_mul_of_nonneg_left h2 ht.le))
  by_contra hv0
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa [x] using hv0)
  unfold width at h4
  linarith [mul_pos ht hx]

theorem project_haar (h : HilbertSpace) (d : ℝ) (x : HilbertSpace) :
    (level h d).starProjection (haarOp h x) = (d : ℂ) • (level h d).starProjection x := by
  ext j
  change (level h d).starProjection (haarOp h x) j =
    (d : ℂ) * (level h d).starProjection x j
  rw [level_project, level_project, haar_apply]
  split_ifs with hj <;> simp [*]

include hg in
theorem window_leak (ht : 0 < t) (hc : IsCompactOperator (perturb h t F))
    (ha : (perturb h t F).IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    {x : HilbertSpace} (hx : x ∈ movingWindow h d t F μ r) :
    ‖x - (level h d).starProjection x‖ ≤ leakage M t F μ r * ‖x‖ := by
  let v := perturb h t F x - ((d : ℂ) + (t : ℂ) * μ) • x
  have hv : ‖v‖ ≤ t * r * ‖x‖ := upper hc ha (mul_nonneg ht.le hr) hx
  have he : (d : ℂ) • x - haarOp h x = (t : ℂ) • (F x - μ • x) - v := by
    unfold v perturb
    rw [add_apply, smul_apply]
    rw [add_smul, mul_smul, smul_sub]
    abel
  rw [← reduced_left hg, he]
  refine (reduced_bound hg _).trans ?_
  have hi : ‖F x - μ • x‖ ≤ (‖F‖ + ‖μ‖) * ‖x‖ := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, norm_smul]; exact add_le_add (F.le_opNorm x) le_rfl
  unfold leakage
  rw [mul_assoc M, mul_assoc t, add_mul, mul_add]
  apply mul_le_mul_of_nonneg_left _ hg.1.le
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,← mul_assoc t r]
  exact add_le_add (mul_le_mul_of_nonneg_left hi ht.le) hv

theorem project_identity (x : HilbertSpace) :
    let P := (level h d).starProjection
    (t : ℂ) • (P (B (P x)) - μ • P x) =
      P (perturb h t F x - ((d : ℂ) + (t : ℂ) * μ) • x) +
      (t : ℂ) • P ((B - F) x - B (x - P x)) := by
  dsimp only
  rw [perturb, add_apply, smul_apply, sub_apply]
  simp only [map_sub, map_add, map_smul, project_haar]
  simp only [add_smul, mul_smul, smul_sub]
  abel

include hg in
theorem project_residual (ht : 0 < t) (hc : IsCompactOperator (perturb h t F))
    (ha : (perturb h t F).IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    {x : HilbertSpace} (hx : x ∈ movingWindow h d t F μ r) :
    let y := (level h d).orthogonalProjectionOnto x
    ‖compression h d B y - μ • y‖ ≤ (r + (‖F - B‖ + ‖B‖ * leakage M t F μ r)) * ‖x‖ := by
  let P := (level h d).starProjection
  have hn := window_leak hg ht hc ha hr hx
  have hb : ‖(B - F) x - B (x - P x)‖ ≤ (‖F - B‖ + ‖B‖ * leakage M t F μ r) * ‖x‖ := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, mul_assoc, norm_sub_rev F B]
    exact add_le_add ((B-F).le_opNorm x) ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  change ‖P (B (P x)) - μ • P x‖ ≤ _
  apply le_of_mul_le_mul_left _ ht
  rw [show t * ‖P (B (P x)) - μ • P x‖ = ‖(t : ℂ) • (P (B (P x)) - μ • P x)‖ by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]]
  have pid := project_identity (F := F) (h := h) (d := d) (B := B) (μ := μ) (t := t) x
  dsimp only at pid
  unfold P
  rw [pid]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht, add_mul, mul_add,← mul_assoc t r]
  exact add_le_add (((level h d).norm_starProjection_apply_le _).trans
    (upper hc ha (mul_nonneg ht.le hr) hx))
    (mul_le_mul_of_nonneg_left (((level h d).norm_starProjection_apply_le _).trans hb) ht.le)

include hg in
theorem split_rank [FiniteDimensional ℂ (level h d)] (ht : 0 < t)
    (hc : IsCompactOperator (perturb h t F)) (ha : (perturb h t F).IsSymmetric)
    {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ y ∈ (slopeSpace h d B μ)ᗮ, ‖y‖ ≤ G * ‖compression h d B y - μ • y‖)
    (hs : let r := width M t F B μ
          let L := leakage M t F μ r
          L + G * (r + (‖F - B‖ + ‖B‖ * L)) < 1) :
    FiniteDimensional ℂ (movingWindow h d t F μ (width M t F B μ)) ∧
    Module.finrank ℂ (movingWindow h d t F μ (width M t F B μ)) =
      Module.finrank ℂ (slopeSpace h d B μ) := by
  let r := width M t F B μ
  let W := movingWindow h d t F μ r
  let V := slopeSpace h d B μ
  let f : W →ₗ[ℂ] V := V.orthogonalProjectionOnto.toLinearMap.comp
    ((level h d).orthogonalProjectionOnto.toLinearMap.comp W.subtype)
  have hm := hg.1
  have hr : 0 ≤ r := by unfold r width; positivity
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := (level h d).orthogonalProjectionOnto (x : HilbertSpace)
    have hy : y ∈ Vᗮ := V.orthogonalProjectionOnto_eq_zero_iff.mp hx
    have h1 := (hgap y hy).trans (mul_le_mul_of_nonneg_left
      (project_residual (B := B) hg ht hc ha hr x.property) hG)
    have h2 := window_leak hg ht hc ha hr x.property
    by_contra hne
    have hx' : 0 < ‖(x : HilbertSpace)‖ := norm_pos_iff.mpr (by simpa using hne)
    apply (mul_lt_mul_of_pos_right hs hx').not_ge
    rw [one_mul, add_mul, mul_assoc G]
    exact (norm_le_norm_sub_add (x : HilbertSpace) (y : HilbertSpace)).trans (add_le_add h2 h1)
  have hf' := FiniteDimensional.of_injective f hf
  obtain ⟨g,hg'⟩ := lift_injection (B := B) hg ht hc ha μ
  exact ⟨hf',le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg')⟩

theorem width_zero {f : ℝ → Operator} (hf : Tendsto f atTop (𝓝 B)) (M : ℝ) (μ : ℂ) :
    Tendsto (fun T => width M (step T) (f T) B μ) atTop (𝓝 0) := by
  have ht := ((hf.sub_const B).norm.add
    (step_zero.mul ((hf.norm.add_const ‖μ‖).mul_const (M * ‖B‖)))).add step_zero
  simpa only [width, sub_self, norm_zero, zero_mul, zero_add] using ht

set_option maxHeartbeats 600000 in
include hg in
theorem splitting [FiniteDimensional ℂ (level h d)]
    {A f : ℝ → Operator} (hf : Tendsto f atTop (𝓝 B))
    (he : ∀ᶠ T in atTop, A T = perturb h (step T) (f T))
    (hc : ∀ᶠ T in atTop, IsCompactOperator (A T)) (ha : ∀ T, (A T).IsSymmetric)
    (μ : ℂ) :
    ∀ᶠ T in atTop,
      let W := window (A T) ((d : ℂ) + (step T : ℂ) * μ)
        (step T * width M (step T) (f T) B μ)
      FiniteDimensional ℂ W ∧ Module.finrank ℂ W = Module.finrank ℂ (slopeSpace h d B μ) := by
  obtain ⟨G,hG,hgap⟩ := slope_gap (h := h) (d := d) B μ
  have hw := width_zero hf M μ
  have hl : Tendsto (fun T => leakage M (step T) (f T) μ (width M (step T) (f T) B μ))
      atTop (𝓝 0) := by
    simpa only [leakage, zero_mul, mul_zero] using
      (step_zero.mul ((hf.norm.add_const ‖μ‖).add hw)).const_mul M
  have h0 := hl.add ((hw.add ((hf.sub_const B).norm.add (hl.const_mul ‖B‖))).const_mul G)
  simp only [mul_zero, sub_self, norm_zero, add_zero] at h0
  filter_upwards [he,hc,eventually_gt_atTop (1 : ℝ),h0.eventually (gt_mem_nhds zero_lt_one)]
    with T hT hcT ht hs
  have haT := ha T
  rw [hT] at hcT haT
  let P (D : Operator) :=
    let W := window D ((d : ℂ) + (step T : ℂ) * μ) (step T * width M (step T) (f T) B μ)
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W = Module.finrank ℂ (slopeSpace h d B μ)
  exact (congrArg P hT).mpr
    (split_rank (B := B) (μ := μ) hg (step_pos ht) hcT haT hG hgap hs)

/-- Every real slope of the finite self-adjoint compression occurs with
its full multiplicity in shrinking empirical windows. The equality is
also valid at a fixed non-slope, giving an empty window there. -/
theorem actual_splitting (h : HilbertSpace) (hs : Summable (weightedEntryMass h))
    {d : ℝ} (hd : 0 < d) :
    ∃ (B : Operator) (M : ℝ), Isolated h d M ∧ Tendsto (logOp h) atTop (𝓝 B) ∧
      (compression h d B).IsSymmetric ∧
      ∀ μ : ℂ, Tendsto (fun T => width M (step T) (logOp h T) B μ) atTop (𝓝 0) ∧
        ∀ᶠ T in atTop,
          let W := window (actual h T) ((d : ℂ) + (step T : ℂ) * μ)
            (step T * width M (step T) (logOp h T) B μ)
          FiniteDimensional ℂ W ∧ Module.finrank ℂ W = Module.finrank ℂ (slopeSpace h d B μ) := by
  obtain ⟨B,hb,_⟩ := exists_response h hs
  obtain ⟨M,hm⟩ := isolated_of_pos h hd
  have := level_finite h hd
  refine ⟨B,M,hm,hb,compression_symm _ _ (response_symm hb),fun μ =>
    ⟨width_zero hb M μ,?_⟩⟩
  exact splitting hm hb (actual_perturb h)
    (eventually_count_pos.mono fun _ hn => compact_actual h hn) (fun _ => covariance_symm _ _) μ

end RiemannResearch.Analysis.PrimeOrbitCovariance
