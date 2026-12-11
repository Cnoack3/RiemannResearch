import RiemannResearch.Analysis.PrimeOrbitCovarianceMass
import RiemannResearch.Analysis.PrimeOrbitCovarianceError

/-! # Nuclear convergence of the logarithmic covariance correction -/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactGaugeOrbitLaw HilbertNuclear
open Z07EmpiricalFMZ

def nuclearEntryWeight (h : HilbertSpace) (ij : Index × Index) : ℝ :=
  ‖h ij.1 * star (h ij.2)‖ * wordWeight (entryWord ij.1 ij.2)^2

private theorem rescale_identity (R n y e c : ℂ) (hc : c ≠ 0) :
    (R*n)*y-e*c = R*(n*y-e)+(R/c-1)*(e*c) := by
  field_simp [hc] <;> ring

/-- The logarithmically centered covariance converges in trace norm when its
absolute quadratic arithmetic-height mass is summable. -/
theorem log_covariance_tendsto_traceNorm (h : HilbertSpace) (hW : Summable (nuclearEntryWeight h)) :
    Tendsto (fun T : ℝ => traceNorm ((Real.log T:ℂ) •
      (covariance h (empiricalProbability T) - covariance h primeHaar) - responseOperator h))
      atTop (𝓝 0) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let r := fun T : ℝ => T*Real.log T/(Ncount 0 T:ℝ)
  have hr : Tendsto r atTop (𝓝 c) := height_log_div_count
  obtain ⟨K,hK,hmode⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  let W := nuclearEntryWeight h
  let b := responseEntry h
  obtain ⟨hb,_⟩ := responseEntry_absolute_mass h
  let E := fun T => ‖r T‖*(K*horizontalLogRate T)
  let D := fun T => ‖r T/c-1‖
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.norm.mul (horizontalLogRate_tendsto_zero.const_mul K)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [div_self hc.ne',sub_self,norm_zero] using ((hr.div_const c).sub_const 1).norm
  have hbudget := (hE.mul_const (∑' ij, W ij)).add (hD.mul_const (∑' ij, ‖b ij‖))
  simp only [zero_mul,add_zero] at hbudget
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp hbudget
  rw [ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hmode,eventually_count_pos,eventually_gt_atTop (1:ℝ)] with T hTmode hN hT
  let A := covariance h (empiricalProbability T)-covariance h primeHaar
  let B := (Real.log T:ℂ) • A - responseOperator h
  have hn : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by linarith)
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrT : (r T:ℂ)*((Ncount 0 T:ℂ)/(T:ℂ)) = (Real.log T:ℂ) := by
    dsimp only [r]; push_cast; field_simp
  have hbound (ij : Index × Index) : ‖B (lp.single 2 ij.2 1) ij.1‖ ≤
      E T*W ij + D T*‖b ij‖ := by
    let i := ij.1
    let j := ij.2
    let w := entryWord i j
    let e := h i*star (h j)
    let y := A (lp.single 2 j 1) i
    have hresp : b ij = e*((c:ℂ)*fmzCoefficient w) := by
      change _= _ * (((2*Real.pi:ℝ):ℂ)*fmzCoefficient (entryWord (i.1,i.2) (j.1,j.2)))
      rw [scaled_entry_coefficient]
      rfl
    have hid : B (lp.single 2 j 1) i =
        (r T:ℂ)*scaledEntryError h T i j + ((r T/c-1:ℝ):ℂ)*b ij := by
      change (Real.log T:ℂ)*y - responseOperator h (lp.single 2 j 1) i =
        (r T:ℂ)*(((Ncount 0 T:ℂ)/(T:ℂ))*y-e*fmzCoefficient w)+_
      rw [responseOperator_entry]
      change (Real.log T:ℂ)*y - b ij = _
      have hresp' : b ij = (e*fmzCoefficient w)*(c:ℂ) := by rw [hresp]; ring
      have hcast : ((r T/c-1:ℝ):ℂ) = (r T:ℂ)/(c:ℂ)-1 := by push_cast; rfl
      rw [hresp',← hrT,hcast]
      exact rescale_identity _ _ _ _ _ hc'
    have hm : ‖scaledEntryError h T i j‖ ≤ (K*horizontalLogRate T)*W ij := by
      rw [scaledEntryError_eq h hN]
      rw [norm_mul]
      have h := mul_le_mul_of_nonneg_left
        (hTmode _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)) (norm_nonneg e)
      exact h.trans_eq (by dsimp only [W,nuclearEntryWeight,e,wordWeight,w,i,j]; ring)
    have hh := mul_le_mul_of_nonneg_left hm (norm_nonneg (r T))
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
    dsimp only [E,D]
    linarith only [hh]
  have hs := (hW.mul_left (E T)).add (hb.mul_left (D T))
  have h := traceNorm_le_absolute_entries B _ hs hbound
  rw [((hW.mul_left (E T)).tsum_add (hb.mul_left (D T))),tsum_mul_left,tsum_mul_left] at h
  exact h

end RiemannResearch.Analysis.PrimeOrbitCovariance
