import RiemannResearch.Analysis.PairedOrderRegression

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate SingletonWindowDensity
open RiemannResearch.RH.ParetoHorizontalZeroBridge
open ActualZeroHorizontalEnergy MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate

/-- Every positive nontrivial zero, including those in bounded initial intervals. -/
def AllSimple : Prop := ∀ T : ℝ, ∀ z ∈ cutoff T, zeroMult z = 1

theorem loss_barrier (rh : RiemannHypothesis) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (hm : zeroMult z ≠ 1) (M : ℂ → ℂ) (a : ℝ) :
    2 ≤ loss T M a := by
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  have hp := multiplicity_pos hz
  have hb : 1 ≤ criticalPairs T := by
    unfold criticalPairs
    refine le_trans ?_ (Finset.single_le_sum (f := fun w : ℂ =>
      if w.re = 1/2 then zeroMult w / 2 else 0) (fun _ _ => Nat.zero_le _) hz)
    rw [if_pos (hall T z hz)]
    omega
  rw [loss_exact_RH rh]
  have h : (1:ℝ) ≤ criticalPairs T := by exact_mod_cast hb
  exact le_trans (by linarith : (2:ℝ) ≤ 2 * criticalPairs T)
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

theorem allSimple_iff_loss (rh : RiemannHypothesis) :
    AllSimple ↔ ∃ᶠ T : ℝ in atTop, ∃ (M : ℂ → ℂ) (a : ℝ), loss T M a < 2 := by
  constructor
  · intro hs
    apply Eventually.frequently
    apply Eventually.of_forall
    intro T
    refine ⟨fun z => (deriv riemannZeta z)⁻¹, 1, ?_⟩
    have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
    have he : loss T (fun z => (deriv riemannZeta z)⁻¹) 1 = 0 := by
      unfold loss
      apply Finset.sum_eq_zero
      intro z hz
      have hrow : z ∈ simpleRows T := Finset.mem_filter.mpr ⟨hz,hall T z hz,hs T z hz⟩
      have hn := raw_slope_ne hrow
      rw [raw_slope, show XiPrime.sline z.im = z from Complex.ext
        ((XiPrime.sline_re _).trans (hall T z hz).symm) (XiPrime.sline_im _)] at hn
      have hd : deriv riemannZeta z ≠ 0 := left_ne_zero_of_mul hn
      simp [response,hd]
    rw [he]
    norm_num
  · intro h T z hz
    obtain ⟨U,⟨M,a,ha⟩,hu⟩ := (h.and_eventually (eventually_ge_atTop T)).exists
    by_contra hm
    obtain ⟨hv,hp,ht⟩ := mem_cutoff.mp hz
    exact (not_lt_of_ge (loss_barrier rh (mem_cutoff.mpr ⟨hv,hp,ht.trans hu⟩) hm M a)) ha

/-- Only the two full moments enter the sufficient test. -/
theorem allSimple_of_moments (rh : RiemannHypothesis)
    (h : ∃ᶠ T : ℝ in atTop, ∃ M : ℂ → ℂ,
      (Ncount 0 T : ℝ) - 2 < (first T M)^2 / second T M) : AllSimple := by
  apply (allSimple_iff_loss rh).mpr
  apply h.mono
  rintro T ⟨M,hM⟩
  refine ⟨M,first T M / second T M,?_⟩
  rw [loss_quadratic]
  have he : 2 * (first T M / second T M) * first T M -
      (first T M / second T M)^2 * second T M = (first T M)^2 / second T M := by
    by_cases hs : second T M = 0
    · simp [hs]
    · field_simp
      <;> ring
  linarith only [he,hM]

#print axioms allSimple_of_moments
end RiemannResearch.Analysis.CriticalSignDetector
