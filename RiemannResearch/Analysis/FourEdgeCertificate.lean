import RiemannResearch.Analysis.FiniteLandauQuadrature
import RiemannResearch.Analysis.FourEdgeZetaDisk
import RiemannResearch.Analysis.FourEdgeDirichletHead

/-!
# The explicit four-edge finite certificate

All analytic constants and both errors in the finite readings are given
by formulas. Once the finite denominator test holds, the only additional
conditions are the three ranges on height, mesh size and arithmetic cutoff
and positivity of the proposed gap.
-/

noncomputable section
open Complex Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FourEdgeCertificate

open FiniteLandauRectangle FiniteDirichletTaylor FiniteLandauQuadrature
open FourEdgeTaylorBounds FourEdgeDirichletHead ActualZeroOrdinate

def derivativeBound (H : ℝ) := majorant H/margin

def secondDerivativeBound (H : ℝ) := 2*majorant H/margin^2

def valueError (H : ℝ) (J X : ℕ) :=
  majorant H*ratio^J/(1-ratio) +
    (2/Real.sqrt ((X:ℝ)-1))*∑ k ∈ Finset.range J, (2*d0)^k

def derivativeError (H : ℝ) (J X : ℕ) :=
  majorant H/6*ratio^J*((J:ℝ)+1-J*ratio)/(1-ratio)^2 +
    (4/Real.sqrt ((X:ℝ)-1))*∑ k ∈ Finset.range J, ((k:ℝ)+1)*(2*d0)^k

/-- Both errors in the actual integer sums, uniformly over points in
the closed upper rectangle. -/
theorem reading_errors {s : ℂ} {H : ℝ} (ha : -1 ≤ s.re) (hb : s.re ≤ 2)
    (hc : 1 ≤ s.im) (hd : s.im ≤ H) (J X : ℕ) (hX : 2 ≤ X) :
    ‖reading 0 (J,X) s-riemannZeta s‖ ≤ valueError H J X ∧
    ‖reading 1 (J,X) s-deriv riemannZeta s‖ ≤ derivativeError H J X := by
  have hd₀ : ‖s-center s‖ ≤ d0 := by simpa only [dist_eq_norm] using dist_center_le ha hb
  have h0 := value_head_error J X s hd₀ hX
  have h1 := derivative_head_error J X s hd₀ hX
  have t0 := taylor_zero_le ha hb hc hd J
  have t1 := taylor_one_le ha hb hc hd J
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub (reading 0 (J,X) s) (exactReading 0 J s) (riemannZeta s)).trans
    exact (add_le_add h0 t0).trans_eq (by unfold valueError; ring)
  · apply (norm_sub_le_norm_sub_add_norm_sub (reading 1 (J,X) s) (exactReading 1 J s) (deriv riemannZeta s)).trans
    exact (add_le_add h1 t1).trans_eq (by unfold derivativeError; ring)

/-- The actual signed four-edge reading, with its published constants.
The left-endpoint test is finite and does not use any value of ζ. -/
theorem explicit_four_edge_error {H δ : ℝ} {M J X : ℕ} (u : ℝ)
    (hH : 1 ≤ H) (hM : 0 < M) (hX : 2 ≤ X) (hδ : 0 < δ)
    (htest : OnSamples H M (fun s => δ + valueError H J X + meshWidth H M*derivativeBound H
      ≤ ‖reading 0 (J,X) s‖)) :
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) ∧
    ‖finiteLandauRectangle H u (M,J,X) - landauSum H u‖ ≤
      (6+2*(H-1))*frequencyFactor u/(2*Real.pi) *
        (quotientRate δ (valueError H J X) (derivativeError H J X) (derivativeBound H) +
        meshWidth H M/2 * integrandRate u δ (derivativeBound H) (secondDerivativeBound H)) := by
  have hD : OnEdges H (fun s => ‖deriv riemannZeta s‖ ≤ derivativeBound H ∧
      ‖deriv (deriv riemannZeta) s‖ ≤ secondDerivativeBound H) := by
    intro e t ht
    obtain ⟨a,b,c,d⟩ := Edge.coords hH e t ht
    exact derivatives_le a b c d
  have hE : OnEdges H (fun s => ‖reading 0 (J,X) s-riemannZeta s‖ ≤ valueError H J X ∧
      ‖reading 1 (J,X) s-deriv riemannZeta s‖ ≤ derivativeError H J X) := by
    intro e t ht
    obtain ⟨a,b,c,d⟩ := Edge.coords hH e t ht
    exact reading_errors a b c d J X hX
  have hd := OnEdges.samples hH hD Edge.right 0 hM
  have he := OnEdges.samples hH hE Edge.right 0 hM
  exact finiteLandauRectangle_error u hH hM hδ ((norm_nonneg _).trans hd.1)
    ((norm_nonneg _).trans hd.2) ((norm_nonneg _).trans he.1)
    (fun e t ht => (hD e t ht).1) (fun e t ht => (hD e t ht).2)
    (fun e k hk => (OnEdges.samples hH hE e k hk).1)
    (fun e k hk => (OnEdges.samples hH hE e k hk).2) htest

/-- For a fixed regular height and a finite table of frequencies the same
three cutoffs work for every entry. The conclusion concerns the actual signed
error and allows prescribed lower limits on all three cutoffs. -/
theorem exists_common_cutoffs {H ε : ℝ} (hH : 1 ≤ H)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) (hε : 0 < ε)
    (U : Finset ℝ) (M₀ J₀ X₀ : ℕ) :
    ∃ M J X : ℕ, M₀ ≤ M ∧ J₀ ≤ J ∧ X₀ ≤ X ∧
      ∀ u ∈ U, ‖finiteLandauRectangle H u (M,J,X)-landauSum H u‖ < ε := by
  classical
  have hfreq (u : ℝ) : ∀ᶠ k in arithmeticFilter,
      ‖finiteLandauRectangle H u k - landauSum H u‖ < ε := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (finiteLandauRectangle_tendsto hH hreg u) ε hε
  have htab : ∀ᶠ k in arithmeticFilter, ∀ u ∈ U,
      ‖finiteLandauRectangle H u k-landauSum H u‖ < ε := by
    exact (Filter.eventually_all_finset U).mpr (fun u _ => hfreq u)
  have hsize : ∀ᶠ k in arithmeticFilter, M₀ ≤ k.1 ∧ J₀ ≤ k.2.1 ∧ X₀ ≤ k.2.2 := by
    apply eventually_nested.mpr
    filter_upwards [eventually_ge_atTop M₀] with M hM
    apply eventually_nested.mpr
    filter_upwards [eventually_ge_atTop J₀] with J hJ
    filter_upwards [eventually_ge_atTop X₀] with X hX
    exact ⟨hM,hJ,hX⟩
  obtain ⟨⟨M,J,X⟩,hS,hF⟩ := (hsize.and htab).exists
  exact ⟨M,J,X,hS.1,hS.2.1,hS.2.2,hF⟩

#print axioms reading_errors
#print axioms explicit_four_edge_error
#print axioms exists_common_cutoffs

end RiemannResearch.Analysis.FourEdgeCertificate
