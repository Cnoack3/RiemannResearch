import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite arithmetic readings on the complete upper Landau rectangle

At each sample s on the rectangle [-1,2] × [1,H] put c = 2+i(Im s+5).
The radius-six disk at c avoids the pole of ζ and contains s. The exact jets
at c are absolutely convergent Dirichlet series, with coefficient (-log d)^k
at integer d. First let the finite integer bound grow for a fixed Taylor
degree. Then let the degree grow. Applying this separately to ζ and ζ'
gives the logarithmic derivative at every nonzero sample on every edge of
a regular rectangle. The construction is pointwise. Finite collections use
the same pair of cutoffs by the finite intersection property.

The inputs are the Taylor expansion of a holomorphic function on a disk and
termwise differentiation of an absolutely convergent Dirichlet series.
See Mathlib.Analysis.Complex.TaylorSeries and Mathlib.NumberTheory.LSeries.Deriv.
The resulting finite inputs are sums over integers, including composites.
No rate or a priori effective cutoff on the two truncations is asserted.
-/

noncomputable section

open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FiniteDirichletTaylor

/-- The outer cutoff is chosen first. The inner cutoff may depend on it. -/
def nested {α β : Type*} (l : Filter α) (m : Filter β) : Filter (α × β) :=
  l.bind (fun a => Filter.map (fun b => (a, b)) m)

theorem eventually_nested {α β : Type*} {l : Filter α} {m : Filter β} {P : α × β → Prop} :
    (∀ᶠ z in nested l m, P z) ↔ ∀ᶠ a in l, ∀ᶠ b in m, P (a, b) := Iff.rfl

instance {α β : Type*} (l : Filter α) (m : Filter β) [l.NeBot] [m.NeBot] :
    (nested l m).NeBot := by
  constructor
  intro h
  have he : ∀ᶠ z in nested l m, False := by simp [h]
  obtain ⟨_, hx⟩ := (eventually_nested.mp he).exists
  obtain ⟨_, hf⟩ := hx.exists
  exact hf

/-- The ordinary iterated limit gives convergence along the nested filter. -/
theorem tendsto_nested {α β E : Type*} [PseudoMetricSpace E]
    {l : Filter α} {m : Filter β} {f : α × β → E} {g : α → E} {z : E}
    (houter : Tendsto g l (𝓝 z))
    (hinner : ∀ a, Tendsto (fun b => f (a, b)) m (𝓝 (g a))) :
    Tendsto f (nested l m) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_nested]
  filter_upwards [Metric.tendsto_nhds.mp houter (ε/2) (half_pos hε)] with a ha
  filter_upwards [Metric.tendsto_nhds.mp (hinner a) (ε/2) (half_pos hε)] with b hb
  exact (dist_triangle (f (a, b)) (g a) z).trans_lt (by linarith)

abbrev cutoffs : Filter (ℕ × ℕ) := nested atTop atTop

/-- The length-X head of the k-th Dirichlet moment at c. -/
def jet (c : ℂ) (k X : ℕ) : ℂ :=
  (-1)^k * ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] (1 : ℕ → ℂ)) c d

theorem jet_tendsto {c : ℂ} (hc : 1 < c.re) (k : ℕ) :
    Tendsto (jet c k) atTop (𝓝 (iteratedDeriv k riemannZeta c)) := by
  have h : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < c.re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hc
  have he : riemannZeta =ᶠ[𝓝 c] LSeries (1 : ℕ → ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hc] with w hw
    exact (LSeries_one_eq_riemannZeta hw).symm
  have hs : Summable (LSeries.term (LSeries.logMul^[k] (1 : ℕ → ℂ)) c) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact h
  rw [he.iteratedDeriv_eq k, LSeries_iteratedDeriv k h]
  exact tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat

def center (s : ℂ) : ℂ := ⟨2,s.im + 5⟩

theorem mem_ball {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) :
    s ∈ Metric.ball (center s) 6 := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖s-center s‖^2 = (s.re-2)^2 + 25 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, center]
    ring
  nlinarith [mul_nonneg (show 0 ≤ s.re+1 by linarith) (show 0 ≤ 5-s.re by linarith)]

theorem zeta_differentiableOn {s : ℂ} (him : 1 ≤ s.im) :
    DifferentiableOn ℂ riemannZeta (Metric.ball (center s) 6) := by
  intro w hw
  have hw1 : w ≠ 1 := by
    intro he
    subst w
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h0 := Complex.abs_im_le_norm (1-center s)
    simp only [Complex.sub_im, Complex.one_im, center, zero_sub, abs_neg,
      abs_of_pos (show 0 < s.im+5 by linarith)] at h0
    change s.im+5 ≤ ‖1-center s‖ at h0
    linarith
  exact (differentiableAt_riemannZeta hw1).differentiableWithinAt

/-- q = 0 gives the zeta reading and q = 1 its first derivative. -/
def reading (q : ℕ) (b : ℕ × ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range b.1, (k.factorial : ℂ)⁻¹ • (s-center s)^k • jet (center s) (k + q) b.2

private theorem reading_tendsto {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (q : ℕ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball (center s) 6))
    (hjet : ∀ k, iteratedDeriv (k + q) riemannZeta (center s) = iteratedDeriv k f (center s)) :
    Tendsto (fun b => reading q b s) cutoffs (𝓝 (f s)) := by
  apply tendsto_nested (Complex.hasSum_taylorSeries_on_ball hf (mem_ball hlo hhi)).tendsto_sum_nat
  intro K
  unfold reading
  apply tendsto_finsetSum
  intro k _
  rw [← hjet k]
  have h := jet_tendsto (c := center s) (by norm_num [center]) (k + q)
  exact tendsto_const_nhds.smul (tendsto_const_nhds.smul h)

theorem zeta_tendsto {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) (him : 1 ≤ s.im) :
    Tendsto (fun b => reading 0 b s) cutoffs (𝓝 (riemannZeta s)) :=
  reading_tendsto hlo hhi 0 riemannZeta (zeta_differentiableOn him) (by simp)

theorem deriv_tendsto {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) (him : 1 ≤ s.im) :
    Tendsto (fun b => reading 1 b s) cutoffs (𝓝 (deriv riemannZeta s)) :=
  reading_tendsto hlo hhi 1 (deriv riemannZeta) (by
    intro w hw
    have ha := (zeta_differentiableOn him).analyticOnNhd Metric.isOpen_ball w hw
    exact ha.deriv.differentiableAt.differentiableWithinAt)
    (by intro k; rw [iteratedDeriv_succ'])

def finiteLogDeriv (b : ℕ × ℕ) (s : ℂ) : ℂ := reading 1 b s / reading 0 b s

theorem finiteLogDeriv_tendsto {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) (him : 1 ≤ s.im)
    (hζ : riemannZeta s ≠ 0) :
    Tendsto (fun b => finiteLogDeriv b s) cutoffs (𝓝 (logDeriv riemannZeta s)) :=
  (deriv_tendsto hlo hhi him).div (zeta_tendsto hlo hhi him) hζ

#print axioms finiteLogDeriv_tendsto

end RiemannResearch.Analysis.FiniteDirichletTaylor
