import RiemannResearch.Analysis.FourEdgeCertificate

/-!
# Completeness of the finite four-edge certificate on finite tables

At regular heights compactness gives a positive lower bound for the true
boundary denominator. The mesh width and the two explicit reading errors
tend to zero in the prescribed order. Hence all finite tests and all
numerical error budgets in any fixed finite table eventually succeed.
-/

noncomputable section
open Complex Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FourEdgeCertificate

open ActualZeroOrdinate FiniteLandauRectangle FiniteDirichletTaylor
open FourEdgeTaylorBounds FiniteLandauQuadrature

/-- The right-hand side of the four-edge estimate. -/
def certificateBound (H u δ : ℝ) (M J X : ℕ) :=
  (6+2*(H-1))*frequencyFactor u/(2*Real.pi) *
    (quotientRate δ (valueError H J X) (derivativeError H J X) (derivativeBound H) +
      meshWidth H M/2 * integrandRate u δ (derivativeBound H) (secondDerivativeBound H))

private theorem nonzero_edges {H : ℝ} (hH : 1 ≤ H)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) : OnEdges H (fun s => riemannZeta s ≠ 0) := by
  intro e t ht hz
  have hi := (Edge.coords hH e t ht).2.2.1
  have hnt := positive_zero_in_strip hz (by linarith)
  cases e with
  | right =>
    have hre : (Edge.right.path H t).re = 2 := by simp [Edge.path,verticalPath]
    linarith [hnt.2.2]
  | left =>
    have hre : (Edge.left.path H t).re = -1 := by simp [Edge.path,verticalPath]
    linarith [hnt.2.1]
  | bottom =>
    have him : (Edge.bottom.path H t).im = 1 := by simp [Edge.path,horizontalPath]
    have hm : Edge.bottom.path H t ∈ cutoff 1 := mem_cutoff.mpr ⟨hnt,by linarith,him.le⟩
    simp [ActualZeroReciprocalConstant.cutoff_one_empty] at hm
  | top =>
    exact hreg _ hnt (by simp [Edge.path,horizontalPath])

private theorem boundary_lower {H : ℝ} (hH : 1 ≤ H)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) : ∃ γ > 0, OnEdges H (fun s => γ ≤ ‖riemannZeta s‖) := by
  have hEdge (e : Edge) : ∃ γ > 0, ∀ t ∈ Icc (e.lo H) (e.hi H), γ ≤ ‖riemannZeta (e.path H t)‖ := by
    apply isCompact_Icc.exists_forall_le'
    · intro t ht
      have hi := (Edge.coords hH e t ht).2.2.1
      have hn : e.path H t ≠ 1 := fun he => by rw [he, Complex.one_im] at hi; linarith
      have hp : Continuous (e.path H) := e.cont_path H
      exact (((differentiableAt_riemannZeta hn).continuousAt.comp hp.continuousAt).norm).continuousWithinAt
    · intro t ht
      exact norm_pos_iff.mpr (nonzero_edges hH hreg e t ht)
  obtain ⟨a,ha,ha'⟩ := hEdge .right
  obtain ⟨b,hb,hb'⟩ := hEdge .left
  obtain ⟨c,hc,hc'⟩ := hEdge .bottom
  obtain ⟨d,hd,hd'⟩ := hEdge .top
  exact ⟨min a (min b (min c d)), lt_min ha (lt_min hb (lt_min hc hd)), by
    intro e t ht
    cases e with
    | right => exact (min_le_left _ _).trans (ha' t ht)
    | left => exact (min_le_right _ _).trans ((min_le_left _ _).trans (hb' t ht))
    | bottom => exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hc' t ht)))
    | top => exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hd' t ht)))⟩

private theorem finite_lower (S : Finset ℝ)
    (hS : ∀ H ∈ S, ∃ γ > 0, OnEdges H (fun s => γ ≤ ‖riemannZeta s‖)) :
    ∃ γ > 0, ∀ H ∈ S, OnEdges H (fun s => γ ≤ ‖riemannZeta s‖) := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1,by norm_num,by simp⟩
  | @insert H S _ ih =>
    intro hS
    obtain ⟨b,hb,hlb⟩ := hS H (Finset.mem_insert_self _ _)
    obtain ⟨c,hc,hlc⟩ := ih (fun K h => hS K (Finset.mem_insert_of_mem h))
    refine ⟨min b c,lt_min hb hc,?_⟩
    intro K hK e t ht
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact (min_le_left _ _).trans (hlb e t ht)
    · exact (min_le_right _ _).trans (hlc _ hK e t ht)

private theorem sqrt_cutoff : Tendsto (fun X : ℕ => Real.sqrt ((X:ℝ)-1)) atTop atTop := by
  have hn : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun X : ℕ => (X:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hn.eventually (eventually_ge_atTop (b+1))] with X hX
    change b+1 ≤ (X:ℝ) at hX
    linarith
  exact Real.tendsto_sqrt_atTop.comp hs

private theorem value_cutoffs (H : ℝ) :
    Tendsto (fun jx : ℕ × ℕ => valueError H jx.1 jx.2) cutoffs (𝓝 0) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonneg ratio_lt
  apply tendsto_nested (g := fun J : ℕ => majorant H*ratio^J/(1-ratio))
  · simpa using (hg.const_mul (majorant H)).div_const (1-ratio)
  · intro J
    simpa [valueError] using (((sqrt_cutoff.const_div_atTop 2).mul_const
      (∑ k ∈ Finset.range J, (2*d0)^k)).const_add (majorant H*ratio^J/(1-ratio)))

private theorem derivative_cutoffs (H : ℝ) :
    Tendsto (fun jx : ℕ × ℕ => derivativeError H jx.1 jx.2) cutoffs (𝓝 0) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonneg ratio_lt
  have hn : ‖ratio‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg ratio_nonneg] using ratio_lt
  have hng : Tendsto (fun j : ℕ => (j:ℝ)*ratio^j) atTop (𝓝 0) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.tendsto_atTop_zero
  let C := majorant H/6
  let A (J : ℕ) := C*ratio^J*((J:ℝ)+1-J*ratio)/(1-ratio)^2
  apply tendsto_nested (g := A)
  · have hh : Tendsto (fun j : ℕ => C*(ratio^j + ((j:ℝ)*ratio^j)*(1-ratio))/(1-ratio)^2)
        atTop (𝓝 0) := by
      simpa using ((hg.add (hng.mul_const (1-ratio))).const_mul C).div_const ((1-ratio)^2)
    apply hh.congr
    intro j
    dsimp [A]
    ring
  · intro J
    simpa [derivativeError,A,C] using (((sqrt_cutoff.const_div_atTop 4).mul_const
      (∑ k ∈ Finset.range J, ((k:ℝ)+1)*(2*d0)^k)).const_add (A J))

private theorem inner_lift {f : ℕ × ℕ → ℝ} (hf : Tendsto f cutoffs (𝓝 0)) :
    Tendsto (fun k : ℕ × ℕ × ℕ => f k.2) arithmeticFilter (𝓝 0) :=
  tendsto_nested (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds (fun _ => hf)

private theorem width_tendsto (H : ℝ) :
    Tendsto (fun k : ℕ × ℕ × ℕ => meshWidth H k.1) arithmeticFilter (𝓝 0) :=
  tendsto_nested (g := meshWidth H) (tendsto_const_div_atTop_nhds_zero_nat (max 3 (H-1))) (fun _ => tendsto_const_nhds)

/-- The displayed numerical error budget tends to zero at fixed H, u and δ
under the successive cutoff limits. -/
theorem certificateBound_tendsto (H u δ : ℝ) :
    Tendsto (fun k : ℕ × ℕ × ℕ => certificateBound H u δ k.1 k.2.1 k.2.2)
      arithmeticFilter (𝓝 0) := by
  have hv := inner_lift (value_cutoffs H)
  have hd := inner_lift (derivative_cutoffs H)
  have hw := width_tendsto H
  simpa [certificateBound,quotientRate] using
    (((hd.div_const δ).add ((hv.const_mul (derivativeBound H)).div_const (δ^2))).add
      ((hw.div_const 2).mul_const (integrandRate u δ (derivativeBound H) (secondDerivativeBound H)))).const_mul
        ((6+2*(H-1))*frequencyFactor u/(2*Real.pi))

private theorem eventually_large (m j x : ℕ) : ∀ᶠ k in arithmeticFilter, m ≤ k.1 ∧ j ≤ k.2.1 ∧ x ≤ k.2.2 := by
  apply eventually_nested.mpr
  filter_upwards [eventually_ge_atTop m] with M hM
  apply eventually_nested.mpr
  filter_upwards [eventually_ge_atTop j] with J hJ
  filter_upwards [eventually_ge_atTop x] with X hX
  exact ⟨hM,hJ,hX⟩

/-- All heights and frequencies in a finite table have the same positive
gap and the same three finite cutoffs. The explicit certificate itself
passes and is smaller than the specified tolerance at every table entry. -/
theorem exists_common_certificates (S U : Finset ℝ) (hH : ∀ H ∈ S, 1 ≤ H)
    (hreg : ∀ H ∈ S, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) {ε : ℝ} (hε : 0 < ε)
    (M₀ J₀ X₀ : ℕ) :
    ∃ δ > 0, ∃ M J X : ℕ, max 1 M₀ ≤ M ∧ J₀ ≤ J ∧ max 2 X₀ ≤ X ∧
      ∀ H ∈ S, OnSamples H M (fun s => δ + valueError H J X + meshWidth H M*derivativeBound H ≤
        ‖reading 0 (J,X) s‖) ∧
      ∀ u ∈ U, certificateBound H u δ M J X < ε := by
  classical
  obtain ⟨γ,hγ,hl⟩ := finite_lower S (fun H hh => boundary_lower (hH H hh) (hreg H hh))
  let δ := γ/2
  have hδ : 0 < δ := half_pos hγ
  have hroom : 0 < γ-δ := by dsimp [δ]; linarith
  have hgap (H : ℝ) (hh : H ∈ S) : ∀ᶠ k in arithmeticFilter,
      OnSamples H k.1 (fun s => δ + valueError H k.2.1 k.2.2 + meshWidth H k.1*derivativeBound H
        ≤ ‖reading 0 k.2 s‖) := by
    have hhg : Tendsto (fun k : ℕ × ℕ × ℕ => 2*valueError H k.2.1 k.2.2 + meshWidth H k.1*derivativeBound H)
        arithmeticFilter (𝓝 0) := by
      simpa using ((inner_lift (value_cutoffs H)).const_mul 2).add ((width_tendsto H).mul_const (derivativeBound H))
    filter_upwards [hhg.eventually (Iio_mem_nhds hroom), eventually_large 0 0 2] with k hk hsize
    rcases k with ⟨M,J,X⟩
    change 2*valueError H J X + meshWidth H M*derivativeBound H < γ-δ at hk
    intro e n hn
    let s := e.path H (ContourLeftMesh.point (e.lo H) (e.hi H) M n)
    have hhi := hH H hh
    obtain ⟨a,b,c,d⟩ := OnEdges.samples hhi (Edge.coords hhi) e n hn
    have h0 : ‖reading 0 (J,X) s - riemannZeta s‖ ≤ valueError H J X :=
      (reading_errors a b c d J X hsize.2.2).1
    rw [norm_sub_rev] at h0
    have hb : γ ≤ ‖riemannZeta s‖ := OnEdges.samples hhi (hl H hh) e n hn
    have ha := norm_sub_norm_le (riemannZeta s) (reading 0 (J,X) s)
    change δ + valueError H J X + meshWidth H M*derivativeBound H ≤ ‖reading 0 (J,X) s‖
    linarith only [h0,hb,ha,hk]
  have htable : ∀ᶠ k in arithmeticFilter, ∀ H ∈ S,
      OnSamples H k.1 (fun s => δ + valueError H k.2.1 k.2.2 + meshWidth H k.1*derivativeBound H
        ≤ ‖reading 0 k.2 s‖) ∧ ∀ u ∈ U, certificateBound H u δ k.1 k.2.1 k.2.2 < ε :=
    (Filter.eventually_all_finset S).mpr (fun H hh => (hgap H hh).and
      ((Filter.eventually_all_finset U).mpr (fun u _ => (certificateBound_tendsto H u δ).eventually (Iio_mem_nhds hε))))
  obtain ⟨⟨M,J,X⟩,hS,hT⟩ := ((eventually_large (max 1 M₀) J₀ (max 2 X₀)).and htable).exists
  exact ⟨δ,hδ,M,J,X,hS.1,hS.2.1,hS.2.2,hT⟩

#print axioms certificateBound_tendsto
#print axioms exists_common_certificates
end RiemannResearch.Analysis.FourEdgeCertificate
