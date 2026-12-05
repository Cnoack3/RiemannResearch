import RiemannResearch.Analysis.FourEdgeCommonCutoffs
import RiemannResearch.Analysis.ShiftedDyadicRowTable

/-! Signed rows enclosed by the four-edge certificate, with a single common
rational height offset and three common arithmetic cutoffs per table. -/
noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate PrimeCountingWindow FiniteDirichletTaylor FiniteLandauRectangle
open FourEdgeCertificate FiniteLandauQuadrature

private def lane (n : ℕ) (j : Fin n) (i : ℕ) : ℝ := logCell (n^3) j (n^3+i)

def rowMean (n : ℕ) (j : Fin n) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n^3), f (lane n j i)) / ((n^3:ℕ):ℝ)

private theorem residual_eq_mean (H : ℝ) (n : ℕ) (j : Fin n) :
    signedRowResidual H n j = rowMean n j (fun u => (landauSum H u).re) - (landauSum H 0).re := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have ha : (0:ℝ)<1 := by norm_num
  have hz : (landauSum H 0).re = (Ncount 0 H:ℝ) := by simp [landauSum]
  simp only [signedRowResidual,reflectedPrimeRowContour,markedPrimePrefix_eq_landauSum ha hb,
    primePrefix_eq_count ha hb,hz,rowMean,lane]

private theorem mean_mono {n : ℕ} (j : Fin n) {f g : ℝ → ℝ}
    (h : ∀ i < n^3, f (lane n j i) ≤ g (lane n j i)) : rowMean n j f ≤ rowMean n j g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi)))
    (Nat.cast_nonneg _)

private theorem mean_add (n : ℕ) (j : Fin n) (f : ℝ → ℝ) (a : ℝ) :
    rowMean n j (fun u => f u + a) = rowMean n j f + a := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hn' : ((n^3:ℕ):ℝ) ≠ 0 := by positivity
  have hn'' : (n:ℝ)^3 ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (pow_pos hn 3))
  simp [rowMean, Finset.sum_add_distrib, add_div, hn', hn'', mul_div_cancel_left₀]

def correctedFiniteRow (H δ : ℝ) (M J X n : ℕ) (j : Fin n) : ℝ :=
  rowMean n j (fun u => (finiteLandauRectangle H u (M,J,X)).re + certificateBound H u δ M J X)
    - (finiteLandauRectangle H 0 (M,J,X)).re + certificateBound H 0 δ M J X

/-- All comparisons refer only to finite arithmetic readings and their explicit errors. -/
def CertifiedShiftedRows (K : ℕ) (η : ℚ) (δ : ℝ) (M J X : ℕ) : Prop :=
  0 < η ∧ (η:ℝ)<1/(K:ℝ) ∧ 0 < δ ∧ 0<M ∧ 0<J ∧ 2≤X ∧
  ∀ k : Fin (K+1), let H := (2:ℝ)^k.val+η
    OnSamples H M (fun s => δ + valueError H J X + meshWidth H M * derivativeBound H
      ≤ ‖reading 0 (J,X) s‖) ∧ ∀ j : Fin (2^K), correctedFiniteRow H δ M J X (2^K) j < 1

private theorem height_ge_one {η : ℚ} (hη : 0<η) (k : ℕ) :
    1 ≤ (2:ℝ)^k+η := by
  have h0 : 0 < (η : ℝ) := by exact_mod_cast hη
  linarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=k)]

private theorem real_bounds {H δ : ℝ} {M J X : ℕ} (hH : 1≤H) (hM : 0<M) (hX : 2≤X)
    (hδ : 0<δ) (ht : OnSamples H M (fun s => δ+valueError H J X+meshWidth H M*derivativeBound H
      ≤ ‖reading 0 (J,X) s‖)) (u : ℝ) :
    |(finiteLandauRectangle H u (M,J,X)).re - (landauSum H u).re| ≤ certificateBound H u δ M J X := by
  have he := (explicit_four_edge_error u hH hM hX hδ ht).2
  exact (Complex.abs_re_le_norm (finiteLandauRectangle H u (M,J,X) - landauSum H u)).trans he

theorem shifted_of_certified {K M J X : ℕ} {η : ℚ} {δ : ℝ}
    (h : CertifiedShiftedRows K η δ M J X) : ShiftedRowTable K η := by
  obtain ⟨hη,hsize,hδ,hM,_,hX,htab⟩ := h
  refine ⟨hη,hsize,fun k => ?_⟩
  let H := (2:ℝ)^k.val+η
  have hH : 1 ≤ H := height_ge_one hη _
  obtain ⟨ht,hscore⟩ := htab k
  refine ⟨(explicit_four_edge_error 0 hH hM hX hδ ht).1, fun j => ?_⟩
  apply lt_of_le_of_lt _ (hscore j)
  rw [residual_eq_mean,correctedFiniteRow]
  have hc := real_bounds hH hM hX hδ ht
  have hrow := mean_mono j (f:=fun u => (landauSum H u).re)
    (g:=fun u => (finiteLandauRectangle H u (M,J,X)).re+certificateBound H u δ M J X)
    (fun i _ => by linarith only [(abs_le.mp (hc (lane _ j i))).1])
  change rowMean _ j _ - (landauSum H 0).re ≤ _
  linarith only [hrow,(abs_le.mp (hc 0)).2]

private def freqSet (n : ℕ) : Finset ℝ := by
  classical
  exact insert 0 (Finset.univ.biUnion (fun j : Fin n => (Finset.range (n^3)).image (lane n j)))

private theorem freq_mem (n : ℕ) (j : Fin n) {i : ℕ} (hi : i<n^3) : lane n j i ∈ freqSet n := by
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩

theorem all_certified_shifts_of_RH (hrh : RiemannHypothesis) {K : ℕ} (hK : 1≤K) :
    ∃ η : ℚ, ∃ δ : ℝ, ∃ M J X : ℕ, CertifiedShiftedRows K η δ M J X := by
  classical
  obtain ⟨η,hη,hsize,htab⟩ := all_shifted_tables_of_RH hrh hK
  let height (k : Fin (K+1)) := (2:ℝ)^k.val+η
  let S := Finset.univ.image height
  have inS (k) : height k ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hH : ∀ H ∈ S, 1 ≤ H := by
    intro H h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact height_ge_one hη _
  have hreg : ∀ H ∈ S, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H := by
    intro H h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact (htab k).1
  obtain ⟨δ,hδ,M,J,X,hM,hJ,hX,hc⟩ := exists_common_certificates S (freqSet (2^K)) hH hreg
    (show (0:ℝ)<1/8 by norm_num) 1 1 2
  have hm : 0 < M := by omega
  have hx : 2 ≤ X := by omega
  refine ⟨η,δ,M,J,X,hη,hsize,hδ,hm,hJ,hx,fun k => ?_⟩
  let H := height k
  obtain ⟨hs,hb⟩ := hc H (inS k)
  refine ⟨hs,fun j => ?_⟩
  have ha := real_bounds (hH _ (inS k)) hm hx hδ hs
  have h0 : certificateBound H 0 δ M J X < 1/8 := hb 0 (by simp [freqSet])
  have hu := mean_mono j
    (f:=fun u => (finiteLandauRectangle H u (M,J,X)).re+certificateBound H u δ M J X)
    (g:=fun u => (landauSum H u).re + 1/4) (fun i hi => by
      linarith only [(abs_le.mp (ha (lane _ j i))).2, hb _ (freq_mem _ j hi)])
  rw [mean_add] at hu
  have hv := signedRowResidual_nonpos_of_RH hrh H _ j
  rw [residual_eq_mean] at hv
  unfold correctedFiniteRow
  change rowMean _ j _ - (finiteLandauRectangle H 0 (M,J,X)).re + certificateBound H 0 δ M J X < 1
  linarith only [hv,hu,(abs_le.mp (ha 0)).1,h0]

theorem certified_shifted_rows_iff_RH :
    (∀ L : ℕ, ∃ K : ℕ, L≤K ∧ ∃ η : ℚ, ∃ δ : ℝ, ∃ M J X : ℕ,
      CertifiedShiftedRows K η δ M J X) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_shifted_tables_iff_RH.mp
    intro L
    obtain ⟨K,hK,η,δ,M,J,X,ht⟩ := h L
    exact ⟨K,hK,η,shifted_of_certified ht⟩
  · intro hrh L
    exact ⟨max L 1,le_max_left _ _,all_certified_shifts_of_RH hrh (le_max_right _ _)⟩

#print axioms certified_shifted_rows_iff_RH
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
