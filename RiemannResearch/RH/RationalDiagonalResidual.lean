import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Instances.Rat
import RiemannResearch.RH.FullZeroResidualCriterion

/-! # A fixed self-adjoint test of full zero residuals

The maximal rational diagonal is independent of zeta. Its unit vectors
asymptotically attain the lower bound for every complex spectral parameter.
Applied to the full zero parameter, this identifies precisely how much
residual remains after approximation of the ordinate.
-/

noncomputable section
open Filter LinearPMap
open scoped Topology ComplexConjugate

namespace RiemannResearch.RH.FullZeroResidual.RationalDiagonal
open RiemannResearch.Analysis.SpectralResidual

abbrev H := lp (fun _ : ℚ => ℂ) 2

def domain : Submodule ℂ H where
  carrier := {v | ∃ w : H, ∀ q : ℚ, w q = (q : ℂ) * v q}
  zero_mem' := ⟨0, fun q => by simp⟩
  add_mem' := by
    rintro v u ⟨w, hw⟩ ⟨z, hz⟩
    exact ⟨w + z, fun q => by simp [hw, hz, mul_add]⟩
  smul_mem' := by
    rintro a v ⟨w, hw⟩
    exact ⟨a • w, fun q => by simp [hw, mul_left_comm]⟩

def diagonal : H →ₗ.[ℂ] H where
  domain := domain
  toFun :=
    { toFun := fun v => v.property.choose
      map_add' := by
        intro v w
        apply lp.ext
        funext q
        rw [(v + w).property.choose_spec, lp.coeFn_add, Pi.add_apply,
          v.property.choose_spec, w.property.choose_spec]
        simp [mul_add]
      map_smul' := by
        intro a v
        apply lp.ext
        funext q
        rw [(a • v).property.choose_spec, lp.coeFn_smul, Pi.smul_apply, v.property.choose_spec]
        simp [mul_left_comm] }

theorem diagonal_apply (v : diagonal.domain) (q : ℚ) :
    diagonal v q = (q : ℂ) * (v : H) q := v.property.choose_spec q

theorem symmetric : diagonal.IsFormalAdjoint diagonal := by
  intro v w
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro q
  simp [diagonal_apply, RCLike.inner_apply, mul_assoc, mul_left_comm]

theorem single_mem (q : ℚ) (a : ℂ) :
    lp.single (E := fun _ : ℚ => ℂ) 2 q a ∈ diagonal.domain := by
  refine ⟨lp.single (E := fun _ : ℚ => ℂ) 2 q ((q : ℂ) * a), ?_⟩
  intro r
  by_cases hr : r = q
  · subst r
    simp
  · simp [Pi.single_eq_of_ne hr]

theorem dense : Dense (diagonal.domain : Set H) := by
  intro v
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v)
  exact Eventually.of_forall fun s => diagonal.domain.sum_mem fun i _ => single_mem i (v i)

/-- A normalized domain vector for every rational spectral point. -/
def basis (q : ℚ) : diagonal.domain :=
  ⟨lp.single (E := fun _ : ℚ => ℂ) 2 q 1, single_mem q 1⟩

theorem basis_norm (q : ℚ) : ‖(basis q : H)‖ = 1 := by
  unfold basis
  rw [lp.norm_single (by norm_num)]
  exact norm_one

theorem basis_eigen (q : ℚ) : diagonal (basis q) = (q : ℂ) • (basis q : H) := by
  apply lp.ext
  funext r
  rw [diagonal_apply]
  by_cases hr : r = q
  · subst r
    simp
  · simp [basis, Pi.single_eq_of_ne hr]

theorem selfAdjoint : IsSelfAdjoint diagonal := by
  have h := LinearPMap.adjoint_isFormalAdjoint dense
  have hcoord (v : diagonal.adjoint.domain) (q : ℚ) :
      diagonal.adjoint v q = (q : ℂ) * (v : H) q := by
    have he := h.symm (basis q) v
    rw [basis_eigen, inner_smul_left] at he
    simpa [basis, lp.inner_single_left, RCLike.inner_apply] using he.symm
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint dense symmetric)
  refine ⟨fun v hv => ⟨diagonal.adjoint ⟨v, hv⟩, hcoord ⟨v, hv⟩⟩, ?_⟩
  intro v w hvw
  apply lp.ext
  funext q
  rw [hcoord, diagonal_apply, hvw]

theorem residual (q : ℚ) (z : ℂ) :
    ‖diagonal (basis q) - z • (basis q : H)‖ = ‖(q : ℂ) - z‖ := by
  rw [basis_eigen, ← sub_smul, norm_smul, basis_norm, mul_one]

theorem unbounded (C : ℝ) :
    ∃ v : diagonal.domain, ‖(v : H)‖ = 1 ∧ C < ‖diagonal v‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨basis n, basis_norm _, ?_⟩
  rw [basis_eigen, norm_smul, basis_norm, mul_one]
  simpa using hn

theorem optimal_residual (z : ℂ) :
    ∃ v : ℕ → diagonal.domain, (∀ n, ‖(v n : H)‖ = 1) ∧
      Tendsto (fun n => ‖diagonal (v n) - z • (v n : H)‖) atTop (𝓝 |z.im|) := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast z.re)
  choose q hq using ha
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 z.re) := by
    simpa only [show (fun n => (q n : ℝ)) = a from funext hq] using ht
  refine ⟨fun n => basis (q n), fun _ => basis_norm _, ?_⟩
  simp_rw [residual]
  have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hq').sub_const z).norm
  have he : (z.re : ℂ) - z = -(z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simpa [Function.comp_def, he, norm_mul] using h

theorem all_zero_residual_iff_RH :
    (∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ∃ v : ℕ → diagonal.domain, (∀ n, ‖(v n : H)‖ = 1) ∧
        Tendsto (fun n => ‖diagonal (v n) - Zeta23.gammaOf ρ • (v n : H)‖)
          atTop (𝓝 0)) ↔ RiemannHypothesis := by
  rw [← all_gammaOf_real_iff_rh]
  constructor
  · intro h ρ hρ
    obtain ⟨v, hv, ht⟩ := h ρ hρ
    have hle : |(Zeta23.gammaOf ρ).im| ≤ 0 := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      intro n
      simpa only [hv n, mul_one] using
        abs_im_mul_norm_le_partial_residual diagonal symmetric (v n) (Zeta23.gammaOf ρ)
    exact abs_nonpos_iff.mp hle
  · intro h ρ hρ
    simpa only [h ρ hρ, abs_zero] using optimal_residual (Zeta23.gammaOf ρ)

end RiemannResearch.RH.FullZeroResidual.RationalDiagonal
