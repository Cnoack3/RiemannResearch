import RiemannResearch.Analysis.FiniteLandauRectangle
import RiemannResearch.Analysis.ContourMeshLipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Certified finite four-edge readings

A positive denominator test at the finitely many left endpoints proves
regularity of the whole contour. The signed combination of the same four
meshes as in `finiteLandauRectangle` then differs from the multiplicity-
weighted zero sum by the displayed, frequency-dependent perimeter estimate.
-/
noncomputable section
open Complex Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FiniteLandauQuadrature

open ContourLeftMesh FiniteDirichletTaylor FiniteLandauRectangle ActualZeroOrdinate

inductive Edge where
  | right | left | bottom | top

def Edge.lo : Edge → ℝ → ℝ
  | .right, _ | .left, _ => 1
  | .bottom, _ | .top, _ => -1

def Edge.hi : Edge → ℝ → ℝ
  | .right, H | .left, H => H
  | .bottom, _ | .top, _ => 2

def Edge.path : Edge → ℝ → ℝ → ℂ
  | .right, _ => verticalPath 2
  | .left, _ => verticalPath (-1)
  | .bottom, _ => horizontalPath 1
  | .top, H => horizontalPath H

def OnEdges (H : ℝ) (P : ℂ → Prop) : Prop :=
  ∀ e : Edge, ∀ t ∈ Icc (e.lo H) (e.hi H), P (e.path H t)

def OnSamples (H : ℝ) (M : ℕ) (P : ℂ → Prop) : Prop :=
  ∀ e : Edge, ∀ k < M, P (e.path H (point (e.lo H) (e.hi H) M k))

def meshWidth (H : ℝ) (M : ℕ) : ℝ := max 3 (H-1)/(M:ℝ)

theorem Edge.ordered {H : ℝ} (e : Edge) (hH : 1 ≤ H) : e.lo H ≤ e.hi H := by
  cases e <;> dsimp [Edge.lo,Edge.hi] <;> first | exact hH | norm_num

theorem Edge.coords {H : ℝ} (hH : 1 ≤ H) :
    OnEdges H (fun s => -1 ≤ s.re ∧ s.re ≤ 2 ∧ 1 ≤ s.im ∧ s.im ≤ H) := by
  rintro e t ⟨hl,hu⟩
  cases e <;> norm_num [Edge.lo,Edge.hi,Edge.path,verticalPath,horizontalPath] at hl hu ⊢ <;>
    (repeat' apply And.intro) <;> linarith

theorem OnEdges.samples {H : ℝ} {M : ℕ} {P : ℂ → Prop} (hH : 1 ≤ H)
    (hp : OnEdges H P) : OnSamples H M P :=
  fun e k hk => hp e _ (point_mem (e.ordered hH) hk)

private theorem Edge.width_le (e : Edge) (H : ℝ) (M : ℕ) :
    (e.hi H - e.lo H)/(M:ℝ) ≤ meshWidth H M := by
  unfold meshWidth
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  cases e <;> dsimp [Edge.lo,Edge.hi]
  · exact le_max_right _ _
  · exact le_max_right _ _
  · convert le_max_left (3:ℝ) (H-1) using 1 <;> norm_num
  · convert le_max_left (3:ℝ) (H-1) using 1 <;> norm_num

private def Edge.affine : Edge → ℝ → ℂ → ℂ
  | .right, _ => fun z => 2 + z*I
  | .left, _ => fun z => -1 + z*I
  | .bottom, _ => fun z => z + (1:ℝ)*I
  | .top, H => fun z => z + H*I

private def Edge.tangent : Edge → ℂ
  | .right | .left => I
  | .bottom | .top => 1

private theorem Edge.norm_tangent (e : Edge) : ‖e.tangent‖ = 1 := by
  cases e <;> simp [Edge.tangent]

private theorem Edge.affine_path (e : Edge) (H t : ℝ) : e.affine H (t:ℂ) = e.path H t := by
  cases e <;> rfl

private theorem Edge.hasDeriv (e : Edge) (H : ℝ) (z : ℂ) : HasDerivAt (e.affine H) e.tangent z := by
  cases e
  · simpa [Edge.affine,Edge.tangent] using ((hasDerivAt_id' z).mul_const I).const_add (2:ℂ)
  · simpa [Edge.affine,Edge.tangent] using ((hasDerivAt_id' z).mul_const I).const_add (-1:ℂ)
  · simpa [Edge.affine,Edge.tangent] using (hasDerivAt_id' z).add_const (((1:ℝ):ℂ)*I)
  · simpa [Edge.affine,Edge.tangent] using (hasDerivAt_id' z).add_const ((H:ℂ)*I)

theorem Edge.cont_path (e : Edge) (H : ℝ) : Continuous (e.path H) := by
  cases e with
  | right => change Continuous (fun t : ℝ => (2:ℂ) + (t:ℂ)*I); fun_prop
  | left => change Continuous (fun t : ℝ => (-1:ℂ) + (t:ℂ)*I); fun_prop
  | bottom => change Continuous (fun t : ℝ => (t:ℂ) + ((1:ℝ):ℂ)*I); fun_prop
  | top => change Continuous (fun t : ℝ => (t:ℂ) + (H:ℂ)*I); fun_prop

private theorem edge_lipschitz {H C : ℝ} {f d : ℂ → ℂ}
    (hf : OnEdges H (fun s => HasDerivAt f (d s) s))
    (hd : OnEdges H (fun s => ‖d s‖ ≤ C)) (e : Edge)
    {x y : ℝ} (hx : x ∈ Icc (e.lo H) (e.hi H)) (hy : y ∈ Icc (e.lo H) (e.hi H)) :
    ‖f (e.path H x) - f (e.path H y)‖ ≤ C * |x-y| := by
  let f' : ℝ → ℂ := fun t => d (e.path H t)*e.tangent
  have ht (t : ℝ) (h : t ∈ Icc (e.lo H) (e.hi H)) :
      HasDerivAt (fun v => f (e.path H v)) (f' t) t := by
    have hF : HasDerivAt f (d (e.path H t)) (e.affine H (t:ℂ)) := by
      rw [e.affine_path H t]
      exact hf e t h
    simpa only [Function.comp_def,Edge.affine_path,f'] using
      ((hF.comp (t:ℂ) (e.hasDeriv H (t:ℂ))).comp_ofReal)
  have hb (t : ℝ) (h : t ∈ Icc (e.lo H) (e.hi H)) : ‖f' t‖ ≤ C := by
    simpa [f',norm_mul,Edge.norm_tangent] using hd e t h
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (e.lo H) (e.hi H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t h => (ht t h).hasDerivWithinAt) hb hy hx

private theorem analytic_edges {H : ℝ} (hH : 1 ≤ H) : OnEdges H (AnalyticAt ℂ riemannZeta) := by
  intro e t ht
  have hi := (Edge.coords hH e t ht).2.2.1
  have hs : e.path H t ≠ 1 := fun h => by rw [h,Complex.one_im] at hi; linarith
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds hs] with s hh
  exact differentiableAt_riemannZeta hh

/-- A finite test propagates the denominator lower bound up to and including
each unsampled right endpoint. -/
theorem denominator_on_edges {H δ D₁ E₀ : ℝ} {M J X : ℕ}
    (hH : 1 ≤ H) (hM : 0 < M) (hD₁ : 0 ≤ D₁)
    (hd : OnEdges H (fun s => ‖deriv riemannZeta s‖ ≤ D₁))
    (ha : OnSamples H M (fun s => ‖reading 0 (J,X) s - riemannZeta s‖ ≤ E₀))
    (htest : OnSamples H M (fun s => δ + E₀ + meshWidth H M*D₁ ≤ ‖reading 0 (J,X) s‖)) :
    OnEdges H (fun s => δ ≤ ‖riemannZeta s‖) := by
  intro e t ht
  obtain ⟨k,hk,hpt,hdist⟩ := exists_leftMesh_cell (e.ordered hH) hM ht
  let p := point (e.lo H) (e.hi H) M k
  have hp : p ∈ Icc (e.lo H) (e.hi H) := point_mem (e.ordered hH) hk
  have hl := edge_lipschitz (f := riemannZeta) (d := deriv riemannZeta)
    (fun e t ht => (analytic_edges hH e t ht).differentiableAt.hasDerivAt) hd e ht hp
  rw [abs_of_nonneg (sub_nonneg.mpr hpt), norm_sub_rev] at hl
  have hz : ‖riemannZeta (e.path H p) - riemannZeta (e.path H t)‖ ≤ D₁*meshWidth H M :=
    hl.trans (mul_le_mul_of_nonneg_left (hdist.trans (e.width_le H M)) hD₁)
  have hA := ha e k hk
  have hT := htest e k hk
  have h1 := norm_sub_norm_le (reading 0 (J,X) (e.path H p)) (riemannZeta (e.path H p))
  have h2 := norm_sub_norm_le (riemannZeta (e.path H p)) (riemannZeta (e.path H t))
  change ‖reading 0 (J,X) (e.path H p) - riemannZeta (e.path H p)‖ ≤ E₀ at hA
  change δ + E₀ + meshWidth H M*D₁ ≤ ‖reading 0 (J,X) (e.path H p)‖ at hT
  linarith only [hz,hA,hT,h1,h2]

/-- Perturbing the numerator and denominator separately, using the true
numerator bound and a lower bound on each denominator. -/
theorem ratio_error {a b c d : ℂ} {δ E₀ E₁ D₁ : ℝ} (hδ : 0 < δ)
    (hb : δ ≤ ‖b‖) (hd : δ ≤ ‖d‖) (hac : ‖a-c‖ ≤ E₁)
    (hbd : ‖b-d‖ ≤ E₀) (hc : ‖c‖ ≤ D₁) :
    ‖a/b-c/d‖ ≤ E₁/δ + D₁*E₀/δ^2 := by
  have bne : b ≠ 0 := fun he => by simp [he] at hb; linarith
  have dne : d ≠ 0 := fun he => by simp [he] at hd; linarith
  have h₀ := (norm_nonneg _).trans hbd
  have h₁ := (norm_nonneg _).trans hac
  have hD := (norm_nonneg _).trans hc
  rw [norm_sub_rev] at hbd
  have hn := mul_le_mul hc hbd (norm_nonneg _) hD
  have hden := mul_le_mul hb hd hδ.le (norm_nonneg _)
  have heq : a/b-c/d = (a-c)/b+c*(d-b)/(b*d) := by field_simp [bne,dne] <;> ring
  rw [heq]
  apply (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    exact div_le_div₀ h₁ hac hδ hb
  · rw [norm_div,norm_mul,norm_mul,pow_two]
    exact div_le_div₀ (mul_nonneg hD h₀) hn (mul_pos hδ hδ) hden

def weight (u : ℝ) (s : ℂ) := Complex.exp ((u:ℂ)*(s-1/2))

def frequencyFactor (u : ℝ) := Real.exp (3* |u|/2)

private theorem weight_bound {s : ℂ} (u : ℝ) (h₁ : -1 ≤ s.re) (h₂ : s.re ≤ 2) :
    ‖weight u s‖ ≤ frequencyFactor u := by
  unfold weight frequencyFactor
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hr : ((u:ℂ)*(s-1/2)).re = u*(s.re-1/2) := by
    simp [Complex.mul_re,Complex.sub_re]
    <;> norm_num
  rw [hr]
  have hx : |s.re-1/2| ≤ 3/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ |u*(s.re-1/2)| := le_abs_self _
    _ = |u| * |s.re-1/2| := abs_mul _ _
    _ ≤ |u| * (3/2) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = _ := by ring

private theorem weight_deriv (u : ℝ) (s : ℂ) :
    HasDerivAt (weight u) (weight u s*(u:ℂ)) s := by
  change HasDerivAt (fun z : ℂ => Complex.exp ((u:ℂ)*(z-1/2)))
    (Complex.exp ((u:ℂ)*(s-1/2))*(u:ℂ)) s
  simpa only [mul_one] using (((hasDerivAt_id' s).sub_const (1/2:ℂ)).const_mul (u:ℂ)).cexp

def exactValue (u : ℝ) (s : ℂ) := weight u s * (deriv riemannZeta s / riemannZeta s)

def integrandRate (u δ D₁ D₂ : ℝ) :=
  (|u| * D₁+D₂)/δ + D₁^2/δ^2

def quotientRate (δ E₀ E₁ D₁ : ℝ) := E₁/δ + D₁*E₀/δ^2

private theorem edge_integrand_lip {H δ D₁ D₂ : ℝ} (u : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ)
    (hDen : OnEdges H (fun s => δ ≤ ‖riemannZeta s‖))
    (h₁ : OnEdges H (fun s => ‖deriv riemannZeta s‖ ≤ D₁))
    (h₂ : OnEdges H (fun s => ‖deriv (deriv riemannZeta) s‖ ≤ D₂))
    (e : Edge) {x y : ℝ} (hx : x ∈ Icc (e.lo H) (e.hi H)) (hy : y ∈ Icc (e.lo H) (e.hi H)) :
    ‖exactValue u (e.path H x) - exactValue u (e.path H y)‖ ≤
      (frequencyFactor u * integrandRate u δ D₁ D₂)* |x-y| := by
  let s := e.path H x
  let t := e.path H y
  let R := fun z : ℂ => deriv riemannZeta z / riemannZeta z
  have hw : OnEdges H (fun z => ‖weight u z‖ ≤ frequencyFactor u) :=
    fun e v hv => weight_bound u (Edge.coords hH e v hv).1 (Edge.coords hH e v hv).2.1
  have hwd : OnEdges H (fun z => ‖weight u z*(u:ℂ)‖ ≤ frequencyFactor u* |u|) := by
    intro e v hv
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hw e v hv) (abs_nonneg u)
  have hwlip := edge_lipschitz (f := weight u) (d := fun z => weight u z*(u:ℂ)) (fun _ _ _ => weight_deriv u _) hwd e hx hy
  have hZ := edge_lipschitz (f := riemannZeta) (d := deriv riemannZeta)
    (fun e v hv => (analytic_edges hH e v hv).differentiableAt.hasDerivAt) h₁ e hx hy
  have hZ' := edge_lipschitz (f := deriv riemannZeta) (d := deriv (deriv riemannZeta))
    (fun e v hv => (analytic_edges hH e v hv).deriv.differentiableAt.hasDerivAt) h₂ e hx hy
  have hratio : ‖R s-R t‖ ≤ D₂* |x-y|/δ + D₁*(D₁* |x-y|)/δ^2 :=
    ratio_error hδ (hDen e x hx) (hDen e y hy) hZ' hZ (h₁ e y hy)
  have hD₁ := (norm_nonneg _).trans (h₁ e y hy)
  have hRt : ‖R t‖ ≤ D₁/δ := by
    rw [show ‖R t‖ = ‖deriv riemannZeta t‖/‖riemannZeta t‖ from norm_div _ _]
    exact div_le_div₀ hD₁ (h₁ e y hy) hδ (hDen e y hy)
  have fpos : 0 ≤ frequencyFactor u := (Real.exp_pos _).le
  have hAB := mul_le_mul (hw e x hx) hratio (norm_nonneg _) fpos
  have hCD := mul_le_mul hwlip hRt (norm_nonneg _) (mul_nonneg (mul_nonneg fpos (abs_nonneg _)) (abs_nonneg _))
  change ‖weight u s*R s-weight u t*R t‖ ≤ _
  calc
    _ = ‖weight u s*(R s-R t) + (weight u s-weight u t)*R t‖ := by congr 1 <;> ring
    _ ≤ _ := norm_add_le _ _
    _ = _ := by rw [norm_mul,norm_mul]
    _ ≤ _ := add_le_add hAB hCD
    _ = _ := by unfold integrandRate; ring

private def exactSide (e : Edge) (H u : ℝ) :=
  ∫ v in e.lo H..e.hi H, exactValue u (e.path H v)

private def approxSide (e : Edge) (H u : ℝ) (M J X : ℕ) :=
  finiteSide u (e.path H) (e.lo H) (e.hi H) (M,J,X)

private theorem one_regular : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ 1 := by
  intro ρ hρ he
  have hm : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hρ, by linarith, he.le⟩
  simp [ActualZeroReciprocalConstant.cutoff_one_empty] at hm

theorem regular_of_denominator {H δ : ℝ} (hδ : 0 < δ)
    (hd : OnEdges H (fun s => δ ≤ ‖riemannZeta s‖)) :
    ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H := by
  intro ρ hρ he
  have hmem : ρ.re ∈ Icc (Edge.top.lo H) (Edge.top.hi H) := by
    change -1 ≤ ρ.re ∧ ρ.re ≤ 2
    constructor <;> linarith [hρ.2.1, hρ.2.2]
  have heq : Edge.top.path H ρ.re = ρ := by
    apply Complex.ext <;> simp [Edge.path,horizontalPath,he]
  have hh := hd .top ρ.re hmem
  rw [heq,hρ.1,norm_zero] at hh
  exact (not_le_of_gt hδ) hh

private theorem signed_rectangle_norm {c d r l b t R L B T : ℂ} {v w : ℝ}
    (hr : ‖r-R‖ ≤ v) (hl : ‖l-L‖ ≤ v) (hb : ‖b-B‖ ≤ w) (ht : ‖t-T‖ ≤ w) :
    ‖(c*r-c*l+d*(b-t))-(c*R-c*L+d*(B-T))‖ ≤ ‖c‖*(v+v)+‖d‖*(w+w) := by
  have hrl := (norm_sub_le (r-R) (l-L)).trans (add_le_add hr hl)
  have hbt := (norm_sub_le (b-B) (t-T)).trans (add_le_add hb ht)
  calc
    _ = ‖c*((r-R)-(l-L))+d*((b-B)-(t-T))‖ := by congr 1 <;> ring
    _ ≤ _ := norm_add_le _ _
    _ = ‖c‖*‖(r-R)-(l-L)‖+‖d‖*‖(b-B)-(t-T)‖ := by rw [norm_mul,norm_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrl (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hbt (norm_nonneg _))

/-- Finite readings at one specified size, Taylor degree and arithmetic
cutoff certify the Landau sum at the same height. Positivity and the
sampled gap test are explicit hypotheses. -/
theorem finiteLandauRectangle_error {H δ D₁ D₂ E₀ E₁ : ℝ} {M J X : ℕ} (u : ℝ)
    (hH : 1 ≤ H) (hM : 0 < M) (hδ : 0 < δ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hE₀ : 0 ≤ E₀)
    (hd₁ : OnEdges H (fun s => ‖deriv riemannZeta s‖ ≤ D₁))
    (hd₂ : OnEdges H (fun s => ‖deriv (deriv riemannZeta) s‖ ≤ D₂))
    (ha₀ : OnSamples H M (fun s => ‖reading 0 (J,X) s - riemannZeta s‖ ≤ E₀))
    (ha₁ : OnSamples H M (fun s => ‖reading 1 (J,X) s - deriv riemannZeta s‖ ≤ E₁))
    (htest : OnSamples H M (fun s => δ + E₀ + meshWidth H M*D₁ ≤ ‖reading 0 (J,X) s‖)) :
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) ∧
    ‖finiteLandauRectangle H u (M,J,X) - landauSum H u‖ ≤
      (6+2*(H-1))*frequencyFactor u/(2*Real.pi) *
        (quotientRate δ E₀ E₁ D₁ + meshWidth H M/2*integrandRate u δ D₁ D₂) := by
  have hden := denominator_on_edges hH hM hD₁ hd₁ ha₀ htest
  have hreg := regular_of_denominator hδ hden
  refine ⟨hreg,?_⟩
  have hwidth : 0 ≤ meshWidth H M :=
    div_nonneg ((show 0 ≤ (3:ℝ) by norm_num).trans (le_max_left _ _)) (Nat.cast_nonneg _)
  have hdf : OnSamples H M (fun s => δ ≤ ‖reading 0 (J,X) s‖) := by
    intro e k hk
    apply le_trans _ (htest e k hk)
    linarith only [hE₀,mul_nonneg hwidth hD₁]
  have hSE : OnSamples H M (fun s => ‖exactValue u s - finiteEdgeValue u (J,X) s‖ ≤
      frequencyFactor u * quotientRate δ E₀ E₁ D₁) := by
    intro e k hk
    let s := e.path H (point (e.lo H) (e.hi H) M k)
    have hp := OnEdges.samples hH (Edge.coords hH) e k hk
    have hquot := ratio_error hδ (hdf e k hk) (OnEdges.samples hH hden e k hk)
      (ha₁ e k hk) (ha₀ e k hk) (OnEdges.samples hH hd₁ e k hk)
    change ‖weight u s*(deriv riemannZeta s/riemannZeta s) -
      weight u s*(reading 1 (J,X) s/reading 0 (J,X) s)‖ ≤ _
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact mul_le_mul (weight_bound u hp.1 hp.2.1) hquot (norm_nonneg _) (Real.exp_pos _).le
  have hL : 0 ≤ frequencyFactor u * integrandRate u δ D₁ D₂ := by
    unfold frequencyFactor integrandRate
    positivity
  let K := frequencyFactor u *
    (quotientRate δ E₀ E₁ D₁ + meshWidth H M/2 * integrandRate u δ D₁ D₂)
  have hSide (e : Edge) : ‖approxSide e H u M J X - exactSide e H u‖ ≤ (e.hi H-e.lo H)*K := by
    have hc : ContinuousOn (fun t => exactValue u (e.path H t)) (Icc (e.lo H) (e.hi H)) := by
      intro t ht
      let s := e.path H t
      have han := analytic_edges hH e t ht
      have hz : riemannZeta s ≠ 0 := fun he => by
        have hz' : δ ≤ ‖riemannZeta s‖ := hden e t ht
        simp [he] at hz'
        linarith
      have hv : ContinuousAt (exactValue u) s :=
        (weight_deriv u s).continuousAt.mul (han.deriv.div han hz).continuousAt
      exact (hv.comp (e.cont_path H).continuousAt).continuousWithinAt
    have h := leftMesh_sample_error (g := fun t => finiteEdgeValue u (J,X) (e.path H t))
      (E := frequencyFactor u * quotientRate δ E₀ E₁ D₁)
      (L := frequencyFactor u * integrandRate u δ D₁ D₂) (e.ordered hH) hc hM
      (fun _ hx _ hy => edge_integrand_lip u hH hδ hden hd₁ hd₂ e hx hy)
      (fun k hk => hSE e k hk)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (e.ordered hH))
    calc
      _ ≤ frequencyFactor u * quotientRate δ E₀ E₁ D₁ +
          (frequencyFactor u * integrandRate u δ D₁ D₂) * meshWidth H M / 2 :=
        add_le_add (le_refl (frequencyFactor u * quotientRate δ E₀ E₁ D₁))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (e.width_le H M) hL)
            (by norm_num : 0 ≤ (2:ℝ)))
      _ = _ := by dsimp [K]; ring
  have hlo := landauSum_sub_eq_four_sides 1 H u (by norm_num) hH one_regular hreg
  have h0 : landauSum 1 u = 0 := by
    simp [landauSum,ActualZeroOrdinate.sum,ActualZeroReciprocalConstant.cutoff_one_empty]
  rw [h0,sub_zero] at hlo
  let c := (1/(2*Real.pi):ℂ)
  let d := (1/(2*Real.pi*I):ℂ)
  have hc : ‖c‖ = 1/(2*Real.pi) := by
    norm_num [c,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hd : ‖d‖ = 1/(2*Real.pi) := by
    norm_num [d,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hlo]
  change ‖(c*approxSide .right H u M J X-c*approxSide .left H u M J X+
        d*(approxSide .bottom H u M J X-approxSide .top H u M J X))-
      (c*exactSide .right H u-c*exactSide .left H u+d*(exactSide .bottom H u-exactSide .top H u))‖ ≤ _
  apply (signed_rectangle_norm (hSide .right) (hSide .left) (hSide .bottom) (hSide .top)).trans
  rw [hc,hd]
  dsimp [K,Edge.lo,Edge.hi]
  exact le_of_eq (by ring)

#print axioms denominator_on_edges
#print axioms ratio_error
#print axioms finiteLandauRectangle_error

end RiemannResearch.Analysis.FiniteLandauQuadrature
