import RiemannResearch.RH.ParetoSparseLegalDiagonal
import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RiemannResearch.RH.ParetoShiftedZetaCompactWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Sharp natural-LCM trace asymptotics at a fixed simple zero

The matrix is the actual physical Gram on all nontrivial divisors. At a
simple zero the weighted symbol quadratic form, divided by the cube of the
log period, gives the legal trace with an explicit positive leading coefficient.
The remainder tends uniformly to zero on compact windows. Every scalar trace
target is therefore equivalent to the corresponding normalized budget target.

The final subsequence theorem selects increasing natural-LCM periods for any
prescribed centers and positive jet scales. These results do not supply the
nonzero budget limit or the full infinite-rank legal operator limit.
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

/-!
# Sharp simple-zero coefficient for the actual running-LCM legal trace

Source: user-provided DPP Atlas paper argument,
https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd,
section natural LCM simple-zero budget refinement (Page sequence 95).
The local factorization and the actual finite
inverse-Gram identity are already formalized in ParetoNaturalLCMTraceBudget.
This addition identifies the exact leading coefficient, derives budget
boundedness from the ordinary quotient diagonal, and records the correct
nonzero budget target for a vanishing auxiliary-minus-legal trace deficit.

This is an independently derived formal continuation of that argument.
The arithmetic convergence to the resulting budget target remains open.
No claim about legal-to-Palm operator order or trace-norm convergence is made.

-/

/-- The exact leading coefficient at a simple critical-line zero. -/
def simpleZeroCoefficient (c : ℝ) : ℝ :=
  4 * Real.pi ^ 2 *
    ‖deriv riemannZeta (criticalPoint c) / criticalPoint c‖ ^ 2

private theorem simple_zero_factor_data {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g (criticalPoint c) ∧
      g (criticalPoint c) ≠ 0 ∧
      g (criticalPoint c) = deriv riemannZeta (criticalPoint c) ∧
      ∀ᶠ z in 𝓝 (criticalPoint c),
        riemannZeta z = (z - criticalPoint c) * g z := by
  let s := criticalPoint c
  have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one s
    (criticalPoint_ne_one c)
  obtain ⟨g, hg, hg0, hfac⟩ :=
    ha.analyticOrderAt_ne_top.mp (by rw [hord]; norm_num)
  have hf : ∀ᶠ z in 𝓝 s, riemannZeta z = (z - s) * g z := by
    filter_upwards [hfac] with z hz
    simpa [s, analyticOrderNatAt, hord, smul_eq_mul] using hz
  have hd : HasDerivAt riemannZeta (g s) s := by
    have h :=
      (((hasDerivAt_id s).sub_const s).mul
        hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq hf
    simpa only [id_eq, sub_self, one_mul, zero_mul, add_zero] using h
  exact ⟨g, hg, hg0, hd.deriv.symm, hf⟩

theorem simpleZeroCoefficient_pos {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1) :
    0 < simpleZeroCoefficient c := by
  obtain ⟨g, hg, hg0, hder, hf⟩ := simple_zero_factor_data hord
  have hder0 : deriv riemannZeta (criticalPoint c) ≠ 0 := by
    rw [← hder]
    exact hg0
  have hn :
      0 < ‖deriv riemannZeta (criticalPoint c) / criticalPoint c‖ :=
    norm_pos_iff.mpr (div_ne_zero hder0 (criticalPoint_ne_zero c))
  unfold simpleZeroCoefficient
  positivity

/-- The exact legal diagonal has a uniform relative asymptotic on each
fixed bounded window. The multiplier is the actual inverse-Gram budget. -/
theorem lcm_simple_zero_sharp_relative {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      |legalQuotientDiagonal (compositeIndex j) c x -
          simpleZeroCoefficient c * simpleZeroBudget j c x| ≤
        ε * simpleZeroBudget j c x := by
  let s := criticalPoint c
  obtain ⟨g, hg, hg0, hder, hf⟩ := simple_zero_factor_data hord
  let u := fun z : ℂ => g z / z
  let v := fun z : ℂ => (2 * Real.pi * ‖u z‖) ^ 2
  have hu : ContinuousAt u s :=
    hg.continuousAt.div continuousAt_id (criticalPoint_ne_zero c)
  have hv : ContinuousAt v s :=
    (continuousAt_const.mul hu.norm).pow 2
  have hvs : v s = simpleZeroCoefficient c := by
    change (2 * Real.pi * ‖g s / s‖) ^ 2 =
      4 * Real.pi ^ 2 * ‖deriv riemannZeta s / s‖ ^ 2
    rw [hder]
    ring
  have hsmall :
      ∀ᶠ z in 𝓝 s, |v z - simpleZeroCoefficient c| < ε := by
    have ht :
        Tendsto (fun z => |v z - simpleZeroCoefficient c|)
          (𝓝 s) (𝓝 0) := by
      simpa only [Real.norm_eq_abs, hvs, sub_self, abs_zero] using
        (hv.tendsto.sub_const (simpleZeroCoefficient c)).norm
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hf.and hsmall)
  have ht :
      Tendsto (fun j => 2 * Real.pi * R / lcmLog j)
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  intro x hx
  let t := chartHeight (compositeIndex j) c x
  have hs :
      criticalPoint t - s =
        ((2 * Real.pi * x / lcmLog j : ℝ) : ℂ) * Complex.I := by
    dsimp [t, s, chartHeight, lcmLog, MellinFrequency.criticalPoint]
    push_cast
    ring
  have hnorm :
      ‖criticalPoint t - s‖ =
        2 * Real.pi * |x| / lcmLog j := by
    rw [hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (lcmLog_pos j),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hh : criticalPoint t ∈ Metric.ball s δ := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    exact
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (by positivity))
        (lcmLog_pos j).le).trans_lt hj
  obtain ⟨he, herr⟩ := hball hh
  have hid :
      legalQuotientDiagonal (compositeIndex j) c x =
        v (criticalPoint t) * simpleZeroBudget j c x := by
    rw [divisor_diagonal_exact]
    change
      ‖riemannZeta (criticalPoint t) / criticalPoint t‖ ^ 2 *
          divisorResponse _ t / lcmLog j = _
    rw [he,
      mul_div_assoc (criticalPoint t - s)
        (g (criticalPoint t)) (criticalPoint t),
      norm_mul, hnorm]
    dsimp only [v, u, simpleZeroBudget]
    change
      (2 * Real.pi * |x| / lcmLog j *
          ‖g (criticalPoint t) / criticalPoint t‖) ^ 2 *
          divisorResponse (compositeIndex j + 1) t / lcmLog j =
        (2 * Real.pi * ‖g (criticalPoint t) / criticalPoint t‖) ^ 2 *
          (x ^ 2 * divisorResponse (compositeIndex j + 1) t /
            (lcmLog j) ^ 3)
    simp only [mul_pow, div_pow, sq_abs]
    field_simp [(lcmLog_pos j).ne']
    <;> ring
  rw [hid, ← sub_mul, abs_mul,
    abs_of_nonneg (budget_nonneg j c x)]
  exact mul_le_mul_of_nonneg_right herr.le (budget_nonneg j c x)

/-- Boundedness is supplied by the actual ordinary quotient diagonal.
No arithmetic budget-decay hypothesis is used. -/
theorem lcm_simple_zero_budget_bounded {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      simpleZeroBudget j c x ≤ M := by
  obtain ⟨k, hk, K, hK, hcomp⟩ :=
    lcm_simple_zero_comparison hord R
  have hc :
      Tendsto
        (fun j =>
          (1 + |c|) / Real.log ((compositeIndex j : ℝ) + 1))
        atTop (𝓝 0) := by
    simpa only [lcmLog] using
      (tendsto_const_nhds.div_atTop log_atTop :
        Tendsto (fun j => (1 + |c|) / lcmLog j) atTop (𝓝 0))
  have hu :=
    unfoldedOrdinary_slowCenter_eventually_window_le
      compositeIndex compositeIndex_tendsto (fun _ => c) hc R hR
  refine ⟨2 / k, by positivity, ?_⟩
  filter_upwards [hcomp, hu] with j hj hupper
  intro x hx
  have ha :
      legalQuotientDiagonal (compositeIndex j) c x ≤ 2 :=
    (legalQuotientDiagonal_le_ordinary _ _ _).trans (hupper x hx)
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using (hj x hx).1.trans ha

/-- Absolute uniform error follows from the sharp relative expansion
and the unconditional boundedness of the actual budget. -/
theorem lcm_simple_zero_remainder_uniform {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      ‖legalQuotientDiagonal (compositeIndex j) c x -
          simpleZeroCoefficient c * simpleZeroBudget j c x‖ ≤ ε := by
  obtain ⟨M, hM, hb⟩ := lcm_simple_zero_budget_bounded hord R hR
  have hM1 : 0 < M + 1 := by linarith
  have hη : 0 < ε / (M + 1) := div_pos hε hM1
  have hr :=
    lcm_simple_zero_sharp_relative hord R (ε / (M + 1)) hη
  filter_upwards [hr, hb] with j hj hbound
  intro x hx
  rw [Real.norm_eq_abs]
  calc
    _ ≤ (ε / (M + 1)) * simpleZeroBudget j c x := hj x hx
    _ ≤ (ε / (M + 1)) * M :=
      mul_le_mul_of_nonneg_left (hbound x hx) hη.le
    _ ≤ (ε / (M + 1)) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = ε := div_mul_cancel₀ _ hM1.ne'

/-- On every bounded measurable window the actual legal trace has the
sharp simple-zero budget as its asymptotic, with its exact coefficient. -/
theorem lcm_simple_zero_trace_remainder {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {W : Set ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc a b) :
    Tendsto
      (fun j =>
        (∫ x in W, legalQuotientDiagonal (compositeIndex j) c x) -
          simpleZeroCoefficient c *
            (∫ x in W, simpleZeroBudget j c x))
      atTop (𝓝 0) := by
  let R := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hxR (x : ℝ) (hx : x ∈ W) : |x| ≤ R :=
    abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le a).trans (hsub hx).1),
        (hsub hx).2.trans
          ((le_abs_self b).trans (le_max_right _ _))⟩
  let F : ℕ → ℝ → ℝ := fun j x =>
    legalQuotientDiagonal (compositeIndex j) c x -
      simpleZeroCoefficient c * simpleZeroBudget j c x
  have hcont (j : ℕ) : Continuous (F j) :=
    (continuous_legalQuotientDiagonal (compositeIndex j) c).sub
      ((budget_continuous j c).const_mul (simpleZeroCoefficient c))
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ x ∈ W, ‖F j x‖ ≤ ε := by
    filter_upwards
      [lcm_simple_zero_remainder_uniform hord R hR ε hε] with j hj
    intro x hx
    exact hj x (hxR x hx)
  have hfin : volume W ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub)
      isCompact_Icc.measure_lt_top).ne
  have hmeas :
      ∀ᶠ j in atTop,
        AEStronglyMeasurable (F j) (volume.restrict W) :=
    Eventually.of_forall fun j => (hcont j).aestronglyMeasurable
  have hbound :
      ∀ᶠ j in atTop,
        ∀ᵐ x ∂volume.restrict W, ‖F j x‖ ≤ 1 := by
    filter_upwards [hsmall 1 zero_lt_one] with j hj
    exact (ae_restrict_mem hW).mono fun x hx => hj x hx
  have hpoint :
      ∀ᵐ x ∂volume.restrict W,
        Tendsto (fun j => F j x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hW] with x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with j hj
    simpa only [dist_zero_right] using
      (hj x hx).trans_lt (half_lt_self hε)
  have hdom :=
    tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ : ℝ => (0 : ℝ))
      (μ := volume.restrict W)
      (fun _ => (1 : ℝ))
      hmeas hbound (integrableOn_const hfin) hpoint
  have he (j : ℕ) :
      (∫ x in W, F j x) =
        (∫ x in W, legalQuotientDiagonal (compositeIndex j) c x) -
          simpleZeroCoefficient c *
            (∫ x in W, simpleZeroBudget j c x) := by
    have hAi :=
      (integrableOn_legalQuotientDiagonal_Icc
        (compositeIndex j) c a b).mono_set hsub
    have hBi : IntegrableOn (simpleZeroBudget j c) W :=
      (budget_continuous j c).continuousOn.integrableOn_Icc.mono_set hsub
    change
      (∫ x in W,
        legalQuotientDiagonal (compositeIndex j) c x -
          simpleZeroCoefficient c * simpleZeroBudget j c x) = _
    rw [integral_sub hAi (hBi.const_mul (simpleZeroCoefficient c)),
      integral_const_mul]
  simpa only [he, integral_zero] using hdom

/-- The legal trace tends to D exactly when the actual simple-zero
budget tends to D divided by the sharp positive coefficient. -/
theorem lcm_simple_zero_trace_limit_iff {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {W : Set ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc a b)
    (D : ℝ) :
    Tendsto
        (fun j => ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x)
        atTop (𝓝 D) ↔
      Tendsto
        (fun j => ∫ x in W, simpleZeroBudget j c x)
        atTop (𝓝 (D / simpleZeroCoefficient c)) := by
  let A := fun j =>
    ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x
  let B := fun j => ∫ x in W, simpleZeroBudget j c x
  let C := simpleZeroCoefficient c
  have hC : 0 < C := simpleZeroCoefficient_pos hord
  have he : Tendsto (fun j => A j - C * B j) atTop (𝓝 0) :=
    lcm_simple_zero_trace_remainder hord hW hsub
  change Tendsto A atTop (𝓝 D) ↔ Tendsto B atTop (𝓝 (D / C))
  constructor
  · intro h
    have ht := (h.sub he).div_const C
    have hid (j : ℕ) :
        (A j - (A j - C * B j)) / C = B j := by
      field_simp [hC.ne']
      <;> ring
    simpa only [hid, sub_zero] using ht
  · intro h
    have ht := he.add (h.const_mul C)
    have hid (j : ℕ) :
        (A j - C * B j) + C * B j = A j := by ring
    have htarget : (0 : ℝ) + C * (D / C) = D := by
      field_simp [hC.ne']
      <;> ring
    simpa only [hid, htarget] using ht

/-- Exact scalar trace-deficit criterion at a fixed simple zero.
The target for the budget is the auxiliary sine trace minus the desired
deficit, divided by the sharp coefficient. No legal-to-Palm order is assumed. -/
theorem lcm_simple_zero_trace_deficit_limit_iff {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {W : Set ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc a b)
    (D : ℝ) :
    Tendsto
        (fun j =>
          (∫ x in W,
            (palmAtOrigin
              (unfoldedResidueKernel (compositeIndex j) c) x x).re) -
            ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x)
        atTop (𝓝 D) ↔
      Tendsto
        (fun j => ∫ x in W, simpleZeroBudget j c x)
        atTop
        (𝓝 (((∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2) - D) /
          simpleZeroCoefficient c)) := by
  let U := fun j =>
    ∫ x in W,
      (palmAtOrigin (unfoldedResidueKernel (compositeIndex j) c) x x).re
  let A := fun j =>
    ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x
  let B := fun j => ∫ x in W, simpleZeroBudget j c x
  let S := ∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2
  have hpos (j : ℕ) : 0 < compositeIndex j := by
    have h := compositePeriod_ge j
    dsimp [compositeIndex]
    omega
  have hU : Tendsto U atTop (𝓝 S) :=
    unfoldedPalm_set_trace_tendsto
      compositeIndex compositeIndex_tendsto hpos c W hW hsub
  have hiff :
      Tendsto A atTop (𝓝 (S - D)) ↔
        Tendsto B atTop (𝓝 ((S - D) / simpleZeroCoefficient c)) :=
    lcm_simple_zero_trace_limit_iff hord hW hsub (S - D)
  change
    Tendsto (fun j => U j - A j) atTop (𝓝 D) ↔
      Tendsto B atTop (𝓝 ((S - D) / simpleZeroCoefficient c))
  constructor
  · intro h
    apply hiff.mp
    have ht := hU.sub h
    have heq : (fun j => U j - (U j - A j)) = A := by
      funext j
      ring
    simpa only [heq] using ht
  · intro h
    have ht := hU.sub (hiff.mpr h)
    have heq : S - (S - D) = D := by ring
    simpa only [heq] using ht

/-- A vanishing auxiliary-minus-legal trace deficit requires the nonzero
sine-trace budget target, not budget decay. -/
theorem lcm_simple_zero_trace_deficit_zero_iff {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {W : Set ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc a b) :
    Tendsto
        (fun j =>
          (∫ x in W,
            (palmAtOrigin
              (unfoldedResidueKernel (compositeIndex j) c) x x).re) -
            ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x)
        atTop (𝓝 0) ↔
      Tendsto
        (fun j => ∫ x in W, simpleZeroBudget j c x)
        atTop
        (𝓝 ((∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2) /
          simpleZeroCoefficient c)) := by
  simpa only [sub_zero] using
    lcm_simple_zero_trace_deficit_limit_iff hord hW hsub 0

/-- Budget decay leaves the entire limiting auxiliary sine trace as the
trace deficit. Conversely that full deficit forces budget decay. -/
theorem lcm_simple_zero_maximal_trace_deficit_iff {c a b : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {W : Set ℝ} (hW : MeasurableSet W) (hsub : W ⊆ Icc a b) :
    Tendsto
        (fun j =>
          (∫ x in W,
            (palmAtOrigin
              (unfoldedResidueKernel (compositeIndex j) c) x x).re) -
            ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x)
        atTop (𝓝 (∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2)) ↔
      Tendsto
        (fun j => ∫ x in W, simpleZeroBudget j c x)
        atTop (𝓝 0) := by
  let S : ℝ := ∫ x in W, 1 - Real.sinc (Real.pi * x) ^ 2
  have h :
      Tendsto
        (fun j =>
          (∫ x in W, (palmAtOrigin
            (unfoldedResidueKernel (compositeIndex j) c) x x).re) -
            ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x)
        atTop (𝓝 S) ↔
      Tendsto (fun j => ∫ x in W, simpleZeroBudget j c x)
        atTop (𝓝 ((S - S) / simpleZeroCoefficient c)) :=
    lcm_simple_zero_trace_deficit_limit_iff hord hW hsub S
  simpa only [_root_.sub_self, _root_.zero_div] using h


/--
Choose natural-LCM periods for arbitrary prescribed real centers and positive
stagewise scales.  The explicit threshold gives both a slow center and an
arbitrarily growing scale product, with no uniform lower bound on the positive
sequence required.

Source: user-provided DPP Atlas paper argument,
https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd,
Page sequence 95, composite slow-center selection argument.

This is a subsequence-existence statement only.  In particular, it does not
assert convergence of the legal diagonal or discharge an analytic remainder
estimate for varying anchor jets.
-/
theorem exists_strictMono_lcm_schedule
    (c b : ℕ → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ j : ℕ, ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) ≤ lcmLog (n j)) ∧
      Tendsto (fun j => compositeIndex (n j)) atTop atTop ∧
      Tendsto (fun j => (1 + |c j|) / lcmLog (n j)) atTop (𝓝 0) ∧
      Tendsto (fun j => lcmLog (n j) * b j) atTop atTop := by
  classical
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) ≤ lcmLog k := by
    intro j
    exact Filter.eventually_atTop.1
      (log_atTop.eventually
        (eventually_ge_atTop (((j : ℝ) + 1) * (1 + |c j| + 1 / b j))))
  let N : ℕ → ℕ := fun j => Classical.choose (hex j)
  have hN : ∀ j, ∀ k ≥ N j,
      ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) ≤ lcmLog k :=
    fun j => Classical.choose_spec (hex j)
  let n : ℕ → ℕ :=
    Nat.rec (N 0) (fun j previous => max (N (j + 1)) (previous + 1))
  have hthreshold : ∀ j, N j ≤ n j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j =>
        change N (j + 1) ≤ max (N (j + 1)) (n j + 1)
        exact le_max_left _ _
  have hstep : ∀ j, n j < n (j + 1) := by
    intro j
    change n j < max (N (j + 1)) (n j + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self (n j)) (le_max_right _ _)
  have hmono : StrictMono n := strictMono_nat_of_lt_succ hstep
  have hbound : ∀ j : ℕ,
      ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) ≤ lcmLog (n j) :=
    fun j => hN j (n j) (hthreshold j)
  have hjpos (j : ℕ) : 0 < (j : ℝ) + 1 := by positivity
  have hratio (j : ℕ) :
      (1 + |c j|) / lcmLog (n j) ≤ 1 / ((j : ℝ) + 1) := by
    apply (div_le_div_iff₀ (lcmLog_pos (n j)) (hjpos j)).2
    calc
      (1 + |c j|) * ((j : ℝ) + 1) =
          ((j : ℝ) + 1) * (1 + |c j|) := mul_comm _ _
      _ ≤ ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (one_div_nonneg.mpr (hb j).le)) (hjpos j).le
      _ ≤ lcmLog (n j) := hbound j
      _ = 1 * lcmLog (n j) := (one_mul _).symm
  have hgrowth (j : ℕ) : (j : ℝ) + 1 ≤ lcmLog (n j) * b j := by
    have hquot : ((j : ℝ) + 1) / b j ≤ lcmLog (n j) := by
      calc
        ((j : ℝ) + 1) / b j = ((j : ℝ) + 1) * (1 / b j) := by
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ ((j : ℝ) + 1) * (1 + |c j| + 1 / b j) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (c j)]) (hjpos j).le
        _ ≤ lcmLog (n j) := hbound j
    exact (div_le_iff₀ (hb j)).1 hquot
  have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      exact le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hnat)
  have hslow :
      Tendsto (fun j => (1 + |c j|) / lcmLog (n j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero
      (fun j => div_nonneg (by positivity) (lcmLog_pos (n j)).le)
      hratio hinv
  have hproduct : Tendsto (fun j => lcmLog (n j) * b j) atTop atTop :=
    tendsto_atTop_mono hgrowth hnat
  exact ⟨n, hmono, hbound, compositeIndex_tendsto.comp hmono.tendsto_atTop,
    hslow, hproduct⟩


end RiemannResearch.RH.Pareto.SparseComposite
