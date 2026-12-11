import RiemannResearch.RH.ParetoLCMPalmBounds
import RiemannResearch.RH.ParetoTrialMellinJets
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A second deleted direction at a multiple critical zero.

The actual unrestricted row has a derivative at every finite stage. At a zero
of order at least two this derivative annihilates all complex legal vectors.
Its reduced-Palm projection gives an explicit rank-one lower bound on the
finite deficit. Convergence of the normalized derivative witness on a fixed
window is a separate question.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open RiemannResearch.Analysis.Cesaro (mellinFirst mellinFirst_norm_le)

/-- Each residue feature is the restriction of a holomorphic series in a
half-plane containing the critical line. -/
theorem classFrequencyFeature_differentiable (N : ℕ) (r : Fin N) :
    Differentiable ℝ (classFrequencyFeature N r) := by
  let m := fun k : ℕ => r.val + (N + 1) * k + 1
  let F := fun (k : ℕ) (s : ℂ) => mellinFirst s (m k) / s
  let U := {s : ℂ | 1 / 4 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm (k : ℕ) : 0 < m k := Nat.succ_pos _
  have hk (k : ℕ) : k + 1 ≤ m k := by
    dsimp [m]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hsum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(5/4 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hF : DifferentiableOn ℂ (fun s : ℂ => ∑' k, F k s) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum ?_ hU ?_
    · intro k s hs
      have hs0 : s ≠ 0 := by
        intro h; subst s; norm_num [U] at hs
      have hm0 : (m k : ℂ) ≠ 0 := by exact_mod_cast (hm k).ne'
      have hm1 : (((m k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_pos (m k)).ne'
      apply DifferentiableAt.differentiableWithinAt
      dsimp only [F, mellinFirst]
      simp_rw [Complex.cpow_def_of_ne_zero hm0, Complex.cpow_def_of_ne_zero hm1]
      fun_prop (disch := assumption)
    · intro k s hs
      change 1 / 4 < s.re at hs
      have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
      have hpos : 0 < s.re := by linarith
      have hbase : ((k + 1 : ℕ) : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hk k
      have hone : 1 ≤ (m k : ℝ) := by exact_mod_cast hm k
      have h1 := mellinFirst_norm_le s hpos (m k) (hm k)
      have h2 := Real.rpow_le_rpow_of_exponent_le hone
        (show -s.re - 1 ≤ -(5 / 4 : ℝ) by linarith)
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((k+1 : ℕ) : ℝ))
        hbase (by norm_num : -(5 / 4 : ℝ) ≤ 0)
      change ‖mellinFirst s (m k) / s‖ ≤ _
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _))
  intro t
  have ht : criticalPoint t ∈ U := by simp [U]; norm_num
  have h : DifferentiableAt ℂ (fun s => ∑' k, F k s) (criticalPoint t) :=
    hF.differentiableAt (hU.mem_nhds ht)
  have hp : DifferentiableAt ℝ criticalPoint t := by unfold MellinFrequency.criticalPoint; fun_prop
  have hh := (h.restrictScalars ℝ).comp t hp
  have he : classFrequencyFeature N r =
      fun u => (∑' k, F k (criticalPoint u)) / (Real.sqrt (classWeight N r.castSucc) : ℂ) := by
    funext u
    simp only [F, tsum_div_const, div_div]
    rfl
  rw [he]
  exact hh.div_const _

theorem chartClassVector_differentiable (N : ℕ) (c : ℝ) :
    Differentiable ℝ (chartClassVector N c) := by
  let t := fun x : ℝ => c + 2 * Real.pi * x / Real.log ((N : ℝ) + 1)
  have ht : Differentiable ℝ t := by unfold t; fun_prop
  have h (r : Fin N) : Differentiable ℝ (fun x => star (classFrequencyFeature N r (t x))) := by
    have h' := (classFrequencyFeature_differentiable N r).comp ht
    exact h'.star
  have hpi : Differentiable ℝ (fun x r => star (classFrequencyFeature N r (t x))) :=
    differentiable_pi.mpr h
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℂ)).symm
  exact (e.differentiable.comp hpi).const_smul ((Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)⁻¹)

private theorem trial_chart_double_zero {N : ℕ} {c : ℝ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N+1)) (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    HasDerivAt (fun x => inner ℂ (chartClassVector N c x) (legalClassVector N f)) 0 0 := by
  let p := fun x : ℝ => criticalPoint (c + 2 * Real.pi * x / Real.log ((N : ℝ)+1))
  have hp : DifferentiableAt ℝ p 0 := by dsimp [p, MellinFrequency.criticalPoint]; fun_prop
  have h0 : p 0 = criticalPoint c := by simp [p]
  have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one (criticalPoint c)
    (MellinFrequency.criticalPoint_ne_one c)
  obtain ⟨g,hg,he⟩ := trial_mellin_zeta_germ hf (s := criticalPoint c) (by simp)
    (MellinFrequency.criticalPoint_ne_one c)
  have haa : AnalyticAt ℂ (paretoMellin f) (criticalPoint c) := (ha.mul hg).congr he.symm
  have hder : deriv (paretoMellin f) (criticalPoint c) = 0 := by
    simpa only [iteratedDeriv_one] using
      trial_mellin_zero_jets hf (s := criticalPoint c) (by simp)
        (MellinFrequency.criticalPoint_ne_one c) (m := 2) hm 1 (by decide)
  have hd : HasDerivAt (paretoMellin f) 0 (p 0) := by
    rw [h0, ← hder]; exact haa.differentiableAt.hasDerivAt
  have hr : HasFDerivAt (paretoMellin f) (0 : ℂ →L[ℝ] ℂ) (p 0) := by
    simpa using hd.complexToReal_fderiv
  have hv : HasDerivAt (fun x => paretoMellin f (p x)) 0 0 := by
    simpa [Function.comp_def] using (hr.comp 0 hp.hasFDerivAt).hasDerivAt
  simp only [chartClassVector, inner_smul_left, classEvaluationVector_inner_legal hf]
  simpa using hv.const_mul (starRingEnd ℂ ((Real.sqrt (Real.log ((N : ℝ)+1)) : ℂ)⁻¹))

/-- The first derivative of the actual unfolded class row annihilates the
complex span of all physical legal trials. -/
theorem complexLegalClassSpace_le_derivative_orthogonal {N : ℕ} {c : ℝ}
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    complexLegalClassSpace N ≤ (ℂ ∙ deriv (chartClassVector N c) 0)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hh := ((chartClassVector_differentiable N c 0).hasDerivAt.inner ℂ
    (hasDerivAt_const (0 : ℝ) (legalClassVector N f.val)))
  simpa using hh.unique (trial_chart_double_zero f.property hm)

/-- The first derivative after removal of the evaluation direction. -/
def palmDerivativeWitness (N : ℕ) (c : ℝ) : ClassFiber N :=
  (palmClassSpace N c).starProjection (deriv (chartClassVector N c) 0)

/-- Squared correlation with the extra deleted direction bounds the diagonal
deficit from below after normalization by the squared witness norm. The
multiplicative formulation includes a zero witness. -/
theorem palmDerivativeWitness_deficit {N : ℕ} {c : ℝ}
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) (x : ℝ) :
    ‖inner ℂ (palmDerivativeWitness N c) (chartClassVector N c x)‖ ^ 2 ≤
      ‖palmDerivativeWitness N c‖ ^ 2 *
      ((palmAtOrigin (unfoldedResidueKernel N c) x x).re - legalQuotientDiagonal N c x) := by
  let P := palmClassSpace N c
  let W := complexLegalClassSpace N
  let v := chartClassVector N c x
  let d := deriv (chartClassVector N c) 0
  let u := P.starProjection d
  let y := P.starProjection v
  have hz : riemannZeta (criticalPoint c) = 0 := by
    by_contra hn
    have hzero := analyticOrderAt_eq_zero.mpr (Or.inr hn)
    rw [hzero] at hm
    norm_num at hm
  have hle : W ≤ P := complexLegalClassSpace_le_palm hz
  have hc : W.starProjection y = W.starProjection v :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) v
  have hu : P.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr
    (P.starProjection_apply_mem _)
  have hw : inner ℂ u (W.starProjection y) = 0 := by
    change inner ℂ (P.starProjection d) (W.starProjection y) = 0
    rw [P.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
        (hle (W.starProjection_apply_mem y))]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (complexLegalClassSpace_le_derivative_orthogonal hm (W.starProjection_apply_mem y))
  have hcor : inner ℂ u v = inner ℂ u (Wᗮ.starProjection y) := by
    rw [Submodule.starProjection_orthogonal_val, inner_sub_right, hw, sub_zero]
    change inner ℂ u v = inner ℂ u (P.starProjection v)
    rw [← P.inner_starProjection_left_eq_right, hu]
  have hg : (palmAtOrigin (unfoldedResidueKernel N c) x x).re -
      legalQuotientDiagonal N c x = ‖Wᗮ.starProjection y‖ ^ 2 := by
    rw [← palmClassSpace_inner, ← legalClassKernel_diag_eq_legalQuotientDiagonal]
    change RCLike.re (inner ℂ y y) - RCLike.re (inner ℂ (W.starProjection v) (W.starProjection v)) = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ),
      ← hc, W.norm_sq_eq_add_norm_sq_starProjection y]
    ring
  change ‖inner ℂ u v‖ ^ 2 ≤ ‖u‖ ^ 2 * _
  rw [hcor, hg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2

end RiemannResearch.RH.Pareto.ResidueMellin
