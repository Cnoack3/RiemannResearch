import RiemannResearch.RH.ParetoSparseLegalDiagonal
import RiemannResearch.RH.ParetoShiftedZetaCompactWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The remaining running LCM estimate at a fixed simple zero
The matrix is the actual physical Gram on all nontrivial divisors. At a
simple zero, the weighted symbol quadratic form divided by the cube of the
log period is exactly the scale of the missing fixed-window estimate.
No estimate tending to zero for that quadratic form is assumed or asserted.
-/
noncomputable section
open Filter MeasureTheory Set Matrix
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin
open RiemannResearch.Analysis.FiniteHilbertGram
open MellinFrequency (criticalPoint criticalPoint_ne_zero criticalPoint_ne_one)

def divisorResponse (L : ℕ) (t : ℝ) : ℝ :=
  gramForm (gramMatrix (fun i : OldIdx L => actualPrimeGenerator i.val))⁻¹
    (fun i => mellinSymbol i.val 1 t)

theorem divisorResponse_nonneg (L : ℕ) (t : ℝ) : 0 ≤ divisorResponse L t := by
  let z := fun i : OldIdx L => mellinSymbol i.val 1 t
  have hp := (gramMatrix_posDef (physical_independent (fun i : OldIdx L => i.val)
    (QCRTScreenedCoordinates.old_gt_one L) Subtype.val_injective)).inv.posSemidef
  rw [divisorResponse,gramForm_components]
  simpa only [star_trivial] using add_nonneg
    (hp.dotProduct_mulVec_nonneg (fun i => (z i).re)) (hp.dotProduct_mulVec_nonneg (fun i => (z i).im))

theorem divisorResponse_continuous (L : ℕ) : Continuous (divisorResponse L) := by
  have hc (i : OldIdx L) : Continuous (fun t => mellinSymbol i.val 1 t) := by
    have hk : (i.val:ℂ) ≠ 0 := by exact_mod_cast (show i.val ≠ 0 by have := QCRTScreenedCoordinates.old_gt_one L i; omega)
    unfold mellinSymbol MellinFrequency.criticalPoint
    fun_prop (disch := first | exact hk | exact Or.inl hk)
  unfold divisorResponse gramForm
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  exact continuous_const.mul (Complex.continuous_re.comp ((hc i).mul (hc j).star))

theorem divisor_diagonal_exact (N : ℕ) (c x : ℝ) :
    let t := chartHeight N c x
    legalQuotientDiagonal N c x = ‖riemannZeta (criticalPoint t)/criticalPoint t‖^2 *
      divisorResponse (N+1) t / Real.log ((N:ℝ)+1) := by
  let k := fun i : OldIdx (N+1) => i.val
  have hs (i : OldIdx (N+1)) : 1 < k i ∧ k i ∣ N+1 :=
    ⟨QCRTScreenedCoordinates.old_gt_one _ _,Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase i.property)⟩
  have hc (d : ℕ) (hd : 1 < d) (h : d ∣ N+1) : ∃ i, k i = d :=
    ⟨⟨d,Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨h,Nat.succ_ne_zero _⟩⟩⟩,rfl⟩
  simpa [divisorResponse,k] using legal_diagonal_eq_gramForm N c x k (fun _ => 1) hs
    (fun _ => one_ne_zero) hc (by simpa using physical_independent k (fun i => (hs i).1) Subtype.val_injective)

def lcmLog (j : ℕ) := Real.log ((compositeIndex j : ℝ)+1)
def simpleZeroBudget (j : ℕ) (c x : ℝ) :=
  x^2 * divisorResponse (compositeIndex j+1) (chartHeight (compositeIndex j) c x) / (lcmLog j)^3

private theorem lcmLog_pos (j : ℕ) : 0 < lcmLog j := by
  apply Real.log_pos; have h := compositePeriod_ge j
  have hp : 0 < compositeIndex j := by dsimp [compositeIndex]; omega
  linarith [show 0 < (compositeIndex j : ℝ) by exact_mod_cast hp]

private theorem budget_nonneg (j : ℕ) (c x : ℝ) : 0 ≤ simpleZeroBudget j c x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (divisorResponse_nonneg _ _)) (pow_nonneg (lcmLog_pos j).le _)

private theorem budget_continuous (j : ℕ) (c : ℝ) : Continuous (simpleZeroBudget j c) := by
  have ht : Continuous (chartHeight (compositeIndex j) c) := by unfold chartHeight; fun_prop
  exact ((continuous_id.pow 2).mul ((divisorResponse_continuous _).comp ht)).div_const _

private theorem log_atTop : Tendsto lcmLog atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun j => show (compositeIndex j : ℝ) ≤ (compositeIndex j : ℝ)+1 by linarith)
    (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))

/-- A simple zero is expressed by its analytic order. Factorization yields
two fixed positive constants, uniformly on every bounded window. -/
theorem lcm_simple_zero_comparison {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1) (R : ℝ) :
    ∃ k > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      k * simpleZeroBudget j c x ≤ legalQuotientDiagonal (compositeIndex j) c x ∧
      legalQuotientDiagonal (compositeIndex j) c x ≤ K * simpleZeroBudget j c x := by
  let s := criticalPoint c
  have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one s (criticalPoint_ne_one c)
  obtain ⟨g,hg,hg0,hfac⟩ := ha.analyticOrderAt_ne_top.mp (by rw [hord]; norm_num)
  have hf : ∀ᶠ z in 𝓝 s, riemannZeta z = (z-s)*g z := by
    filter_upwards [hfac] with z hz
    simpa [s,analyticOrderNatAt,hord,smul_eq_mul] using hz
  let u := fun z : ℂ => g z/z
  have hu : ContinuousAt u s := hg.continuousAt.div continuousAt_id (criticalPoint_ne_zero c)
  have hv : 0 < ‖u s‖ := norm_pos_iff.mpr (div_ne_zero hg0 (criticalPoint_ne_zero c))
  let q := ‖u s‖/2
  let Q := ‖u s‖+1
  have hq : 0 < q := half_pos hv
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (hf.and ((hu.norm.eventually (lt_mem_nhds (show q < ‖u s‖ by dsimp [q]; linarith))).and
      (hu.norm.eventually (gt_mem_nhds (show ‖u s‖ < Q by dsimp [Q]; linarith)))))
  refine ⟨(2*Real.pi*q)^2,by positivity,(2*Real.pi*Q)^2,by positivity,?_⟩
  have ht : Tendsto (fun j => 2*Real.pi*R / lcmLog j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  intro x hx
  let t := chartHeight (compositeIndex j) c x
  have hs : criticalPoint t - s = ((2*Real.pi*x / lcmLog j : ℝ):ℂ)*Complex.I := by
    dsimp [t,s,chartHeight,lcmLog,MellinFrequency.criticalPoint]; push_cast; ring
  have hnorm : ‖criticalPoint t - s‖ = 2*Real.pi*|x| / lcmLog j := by
    rw [hs,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,
      abs_mul,abs_of_pos (lcmLog_pos j),abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hh : criticalPoint t ∈ Metric.ball s δ := by
    rw [Metric.mem_ball,dist_eq_norm,hnorm]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (lcmLog_pos j).le).trans_lt hj
  obtain ⟨he,hlo,hhi⟩ := hball hh
  have hid : legalQuotientDiagonal (compositeIndex j) c x =
      (2*Real.pi*‖u (criticalPoint t)‖)^2 * simpleZeroBudget j c x := by
    rw [divisor_diagonal_exact]
    change ‖riemannZeta (criticalPoint t)/criticalPoint t‖^2 *
      divisorResponse _ t / lcmLog j = _
    rw [he,mul_div_assoc (criticalPoint t-s) (g (criticalPoint t)) (criticalPoint t),
      norm_mul,hnorm]
    dsimp only [u,simpleZeroBudget]
    change (2*Real.pi*|x|/lcmLog j * ‖g (criticalPoint t)/criticalPoint t‖)^2 *
      divisorResponse (compositeIndex j+1) t / lcmLog j =
      (2*Real.pi*‖g (criticalPoint t)/criticalPoint t‖)^2 *
        (x^2*divisorResponse (compositeIndex j+1) t/(lcmLog j)^3)
    simp only [mul_pow,div_pow,sq_abs]
    field_simp [(lcmLog_pos j).ne'] <;> ring
  rw [hid]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (budget_nonneg _ _ _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _
  · apply mul_le_mul_of_nonneg_right _ (budget_nonneg _ _ _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hhi.le (by positivity)) _

/-- Exact open arithmetic estimate on a fixed bounded measurable window.
Finite sections, their ranks and all zeta factors have already been identified. -/
theorem lcm_simple_zero_trace_iff {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1) {W : Set ℝ}
    (hW : MeasurableSet W) (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x) atTop (𝓝 0) ↔
      Tendsto (fun j => ∫ x in W, simpleZeroBudget j c x) atTop (𝓝 0) := by
  obtain ⟨k,hk,K,hK,hcomp⟩ := lcm_simple_zero_comparison hord (max |a| |b|)
  let A := fun j => ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x
  let B := fun j => ∫ x in W, simpleZeroBudget j c x
  have hA (j : ℕ) : 0 ≤ A j := integral_nonneg (fun x => legalQuotientDiagonal_nonneg _ _ x)
  have hB (j : ℕ) : 0 ≤ B j := integral_nonneg (budget_nonneg j c)
  have he : ∀ᶠ j in atTop, k*B j ≤ A j ∧ A j ≤ K*B j := by
    filter_upwards [hcomp] with j hj
    have hh (x : ℝ) (hx : x ∈ W) : |x| ≤ max |a| |b| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans (hsub hx).1),
        (hsub hx).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    have hAi := (integrableOn_legalQuotientDiagonal_Icc (compositeIndex j) c a b).mono_set hsub
    have hBi : IntegrableOn (simpleZeroBudget j c) W :=
      (budget_continuous j c).continuousOn.integrableOn_Icc.mono_set hsub
    constructor
    · simpa only [A,B,integral_const_mul] using
        setIntegral_mono_on (hBi.const_mul k) hAi hW (fun x hx => (hj x (hh x hx)).1)
    · simpa only [A,B,integral_const_mul] using
        setIntegral_mono_on hAi (hBi.const_mul K) hW (fun x hx => (hj x (hh x hx)).2)
  constructor
  · intro h
    apply squeeze_zero' (Eventually.of_forall hB) _
      (by simpa only [zero_div] using h.div_const k)
    exact he.mono fun j hj => (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hj.1)
  · intro h
    apply squeeze_zero' (Eventually.of_forall hA) (he.mono fun j hj => hj.2)
    simpa only [mul_zero] using h.const_mul K

end RiemannResearch.RH.Pareto.SparseComposite
