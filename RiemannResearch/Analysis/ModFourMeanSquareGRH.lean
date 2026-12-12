import RiemannResearch.Analysis.ModFourPrefixEnergy
import RiemannResearch.Analysis.ModFourVarianceGRH
import RiemannResearch.Analysis.MellinDifferenceBounds
import RiemannResearch.Analysis.CesaroFiniteCalculus
import RiemannResearch.Analysis.AnalyticLinearODE
import RiemannResearch.Analysis.ModFourMellinTrial
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.Order.Chebyshev

/-!
# Mean-square and absolute-prefix criteria for Dirichlet beta

Source: the conductor-four variance argument and the repository note
`CHI4_VARIANCE_TO_BETA_GRH_20261211.md`. The analytic proof uses Mathlib's
`NumberTheory/LSeries/SumCoeff.lean` for the absolute L-series of signed
prefixes. It never asserts absolute convergence of the original prime series
in the enlarged half-plane.

Mean-square prefix growth implies an absolute-prefix bound by Cauchy--Schwarz.
That bound makes the Abel-transformed series locally normally convergent.
Agreement with the logarithmic derivative is needed only on Re s > 2;
the product identity then continues throughout Re s > 1/2. The resulting
GRH statement is conditional on the explicit arithmetic growth hypothesis.
-/

noncomputable section
open Filter Set Asymptotics
open scoped Topology
open RiemannResearch.Analysis.Cesaro
open RiemannResearch.ImprimitiveEuler.ModFourTrial
namespace RiemannResearch.Analysis.ModFourPrimeVariance

def PrefixEnergyGrowth : Prop :=
  ∀ a : ℝ, 1 / 2 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, prefixEnergy N ≤ C * (N : ℝ) ^ (2 * a + 1)


/-- The pointwise arithmetic hypothesis supplies the mean-square criterion. -/
theorem prefixEnergyGrowth_of_psiGrowth (h : PsiGrowth) : PrefixEnergyGrowth := by
  intro a ha
  obtain ⟨C, hC, hp⟩ := uniform_psi_bound h a ha
  refine ⟨C^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : 0 < (N : ℝ) := by positivity
  calc
    prefixEnergy N ≤ ∑ _k ∈ Finset.range N, (C * (N : ℝ)^a)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkN : ((k+1 : ℕ) : ℝ) ≤ N := by
        exact_mod_cast (Finset.mem_range.mp hk : k+1 ≤ N)
      have hb : |psi (k+1)| ≤ C * (N : ℝ)^a :=
        (hp (k+1)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hkN (by linarith)) hC.le)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = C^2 * (N : ℝ) ^ (2*a+1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
        two_mul, Real.rpow_add hpos, Real.rpow_one]
      ring

def AbsolutePrefixGrowth : Prop :=
  ∀ a : ℝ, 1 / 2 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.range N, |psi (k + 1)|) ≤ C * (N : ℝ) ^ (a + 1)

theorem absolutePrefixGrowth_of_prefixEnergyGrowth (h : PrefixEnergyGrowth) :
    AbsolutePrefixGrowth := by
  intro a ha
  obtain ⟨C, hC, hM⟩ := h a ha
  refine ⟨Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 1] with N hN hn
  have hpos : 0 < (N : ℝ) := by positivity
  have hCS : (∑ k ∈ Finset.range N, |psi (k + 1)|) ^ 2 ≤
      (N : ℝ) * prefixEnergy N := by
    simpa only [Finset.card_range, sq_abs, prefixEnergy] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range N)
        (f := fun k => |psi (k + 1)|))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (N : ℝ) * prefixEnergy N := hCS
    _ ≤ (N : ℝ) * (C * (N : ℝ) ^ (2 * a + 1)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      simp only [two_mul, Real.rpow_add hpos, Real.rpow_one,
        mul_pow, Real.sq_sqrt hC.le]
      ring

theorem sum_abs_range_eq_sum_norm_Icc (N : ℕ) :
    (∑ k ∈ Finset.range N, |psi (k + 1)|) =
      ∑ n ∈ Finset.Icc 1 N, ‖(psi n : ℂ)‖ := by
  simp only [Complex.norm_real, Real.norm_eq_abs]
  apply Finset.sum_bij (fun k _ => k + 1)
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro k hk l hl hkl
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro k hk
    rfl

theorem sum_norm_isBigO_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth) {a : ℝ}
    (ha : 1 / 2 < a) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖(psi n : ℂ)‖)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (a + 1) := by
  obtain ⟨C, hC, hP⟩ := h a ha
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hP] with N hN
  rw [sum_abs_range_eq_sum_norm_Icc N] at hN
  simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (a + 1))] using hN

theorem summable_psi_weight_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth) {b : ℝ}
    (hb : 1 / 2 < b) :
    Summable (fun n : ℕ => |psi (n + 1)| *
      ((n + 1 : ℕ) : ℝ) ^ (-b - 1)) := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hS : LSeriesSummable (fun n => (psi n : ℂ)) ((b + 1 : ℝ) : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO (sum_norm_isBigO_of_absolutePrefixGrowth h ha)
      (by linarith : 0 ≤ a + 1) (by simpa using add_lt_add_right hab 1)
  have ht : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k => (psi k : ℂ)) ((b + 1 : ℝ) : ℂ) (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr hS.norm
  convert ht using 1
  funext n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
    Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  simp only [Complex.ofReal_re]
  rw [show -b - 1 = -(b + 1) by ring,
    Real.rpow_neg (by positivity), div_eq_mul_inv]

private theorem absolutePrefix_term_bound {b R : ℝ} {s : ℂ} (n : ℕ)
    (hb : 0 < b) (hs : b ≤ s.re) (hR : ‖s‖ ≤ R) :
    ‖mellinFirst s (n + 1) * (psi (n + 1) : ℂ)‖ ≤
      R * (|psi (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-b - 1)) := by
  have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) * |psi (n + 1)| :=
      mul_le_mul_of_nonneg_right
        (mellinFirst_norm_le s (hb.trans_le hs) (n + 1) (Nat.succ_pos n))
        (abs_nonneg _)
    _ ≤ (R * ((n + 1 : ℕ) : ℝ) ^ (-b - 1)) * |psi (n + 1)| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul hR
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity)
        ((norm_nonneg _).trans hR)
    _ = _ := by ring

theorem transformed_locallyUniform_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth) :
    TendstoLocallyUniformlyOn
      (fun N s => partialSum (fun n => mellinFirst s n * (psi n : ℂ)) N)
      transform atTop halfPlane := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  change 1 / 2 < z.re at hz
  obtain ⟨b, hb, hbz⟩ := exists_between hz
  have hb0 : 0 < b := by linarith
  let R := ‖z‖ + 1
  let U := {w : ℂ | b < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have hU : U ∈ 𝓝[halfPlane] z := by
    apply mem_nhdsWithin_of_mem_nhds
    exact inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbz)
      ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < R by unfold R; linarith))
  refine ⟨U, hU, ?_⟩
  apply tendstoUniformlyOn_tsum_nat_eventually
    (f := fun n s => mellinFirst s (n + 1) * (psi (n + 1) : ℂ))
    ((summable_psi_weight_of_absolutePrefixGrowth h hb).mul_left R)
  filter_upwards with n
  intro s hs
  exact absolutePrefix_term_bound n hb0 hs.1.le hs.2.le

theorem transformed_tendsto_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun N => partialSum (fun n => mellinFirst s n * (psi n : ℂ)) N)
      atTop (𝓝 (transform s)) :=
  (transformed_locallyUniform_of_absolutePrefixGrowth h).tendsto_at hs

theorem transform_analytic_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth) :
    AnalyticOnNhd ℂ transform halfPlane := by
  apply DifferentiableOn.analyticOnNhd _ halfPlane_open
  apply (transformed_locallyUniform_of_absolutePrefixGrowth h).differentiableOn _ halfPlane_open
  filter_upwards with N
  unfold partialSum
  apply Differentiable.differentiableOn
  apply Differentiable.fun_sum
  intro n _
  unfold mellinFirst
  exact ((differentiable_id.neg.const_cpow
    (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))).sub
      (differentiable_id.neg.const_cpow
        (Or.inl (by exact_mod_cast Nat.succ_ne_zero (n + 1))))).mul_const _

/- The following is appended inside the ModFourPrimeVariance namespace. -/

theorem psi_le_absolutePrefix (N : ℕ) :
    |psi N| ≤ ∑ k ∈ Finset.range N, |psi (k+1)| := by
  cases N with
  | zero => simp [psi]
  | succ N =>
    exact Finset.single_le_sum (f := fun k => |psi (k+1)|) (fun k _ => abs_nonneg (psi (k+1)))
      (Finset.mem_range.mpr (Nat.lt_succ_self N))

private theorem boundary_norm_le_of_prefix_bound {C : ℝ} {N : ℕ} {s : ℂ}
    (hn : 0 < N) (hs : 2 < s.re)
    (hp : |psi N| ≤ C * (N : ℝ) ^ (2 : ℝ)) :
    ‖((N+1 : ℕ) : ℂ) ^ (-s) * (psi N : ℂ)‖ ≤
      C * (N : ℝ) ^ (-(s.re-2)) := by
  have h0 : 0 < (N : ℝ) := by positivity
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re,
    Complex.norm_real, Real.norm_eq_abs]
  have hpow : ((N+1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos h0 (by simp) (by linarith)
  calc
    _ ≤ (N : ℝ) ^ (-s.re) * (C * (N : ℝ) ^ (2 : ℝ)) :=
      mul_le_mul hpow hp (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(s.re-2) = -s.re+2 by ring, Real.rpow_add h0]
      ring

theorem ordered_boundary_tendsto_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth)
    {s : ℂ} (hs : 2 < s.re) :
    Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℂ) ^ (-s) * (psi N : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, hc, hp⟩ := h 1 (by norm_num)
  have hbd : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(s.re-2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re-2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero_norm' _ hbd
  filter_upwards [hp, eventually_ge_atTop 1] with N hN hn
  apply boundary_norm_le_of_prefix_bound hn hs
  exact (psi_le_absolutePrefix N).trans
    (by simpa only [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] using hN)

theorem transform_eq_neg_logDeriv_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth)
    {s : ℂ} (hs : 2 < s.re) :
    transform s = -deriv chiFour.LFunction s / chiFour.LFunction s := by
  have hd := (transformed_locallyUniform_of_absolutePrefixGrowth h).tendsto_at
    (show s ∈ halfPlane from show 1 / 2 < s.re by linarith)
  have ho : Tendsto (fun N => ordered N s) atTop (𝓝 (transform s)) := by
    simpa only [← ordered_abel, add_zero] using
      hd.add (ordered_boundary_tendsto_of_absolutePrefixGrowth h hs)
  exact tendsto_nhds_unique ho (ordered_tendsto_right (by linarith))

private theorem meanSquare_beta_nonprincipal : chiFour ≠ 1 :=
  Zeta23.ThmE.ne_one_of_primitive (by decide) chiFour_isPrimitive

private theorem meanSquare_beta_analytic : AnalyticOnNhd ℂ chiFour.LFunction halfPlane :=
  (Zeta23.ThmE.LFunction_analyticOnNhd meanSquare_beta_nonprincipal).mono (subset_univ _)

private theorem meanSquare_halfPlane_connected : IsPreconnected halfPlane :=
  (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected

/-- The product identity continues from Re s > 2 without division at a putative zero. -/
theorem beta_ode_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv chiFour.LFunction s + transform s * chiFour.LFunction s = 0 := by
  have hA : AnalyticOnNhd ℂ (fun z => deriv chiFour.LFunction z +
      transform z * chiFour.LFunction z) halfPlane :=
    meanSquare_beta_analytic.deriv.add
      ((transform_analytic_of_absolutePrefixGrowth h).mul meanSquare_beta_analytic)
  have he : (fun z => deriv chiFour.LFunction z + transform z * chiFour.LFunction z)
      =ᶠ[𝓝 (3 : ℂ)] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    change 2 < z.re at hz
    have heq := transform_eq_neg_logDeriv_of_absolutePrefixGrowth h hz
    have hn : chiFour.LFunction z ≠ 0 := by
      rw [chiFour.LFunction_eq_LSeries (by linarith)]
      exact chiFour.LSeries_ne_zero_of_one_lt_re (by linarith)
    rw [heq, div_mul_cancel₀ _ hn, add_neg_cancel]
  exact hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    meanSquare_halfPlane_connected (show (3 : ℂ) ∈ halfPlane by norm_num [halfPlane]) he
    (show s ∈ halfPlane from hs)

theorem beta_ne_zero_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth)
    {s : ℂ} (hs : 1 / 2 < s.re) : chiFour.LFunction s ≠ 0 := by
  apply meanSquare_beta_analytic.ne_zero_of_deriv_eq_mul
    (transform_analytic_of_absolutePrefixGrowth h).neg halfPlane_open
    meanSquare_halfPlane_connected _ (show (2 : ℂ) ∈ halfPlane by norm_num [halfPlane])
    (Zeta23.ThmE.LFunction_two_ne_zero meanSquare_beta_nonprincipal) hs
  intro z hz
  change deriv chiFour.LFunction z = -transform z * chiFour.LFunction z
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (beta_ode_of_absolutePrefixGrowth h hz)

/-- Square-root growth is required only on average over signed prefixes. -/
theorem beta_grh_of_absolutePrefixGrowth (h : AbsolutePrefixGrowth) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 := by
  apply le_antisymm
  · exact le_of_not_gt fun hs => beta_ne_zero_of_absolutePrefixGrowth h hs hz
  · by_contra! hs
    have hr := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) chiFour_isPrimitive
      s ⟨hz, h0, h1⟩
    apply beta_ne_zero_of_absolutePrefixGrowth h (s := 1 - star s) _ hr.1
    simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    linarith

theorem beta_grh_of_prefixEnergyGrowth (h : PrefixEnergyGrowth) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_absolutePrefixGrowth (absolutePrefixGrowth_of_prefixEnergyGrowth h) hz h0 h1

#print axioms beta_grh_of_prefixEnergyGrowth

/-- One positive window length and one integer covering factor per cutoff suffice. -/
def MeanSquareWindowBudget : Prop :=
  ∀ a : ℝ, 1 / 2 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ H J : ℕ, 0 < H ∧ N ≤ J * H ∧
      (J : ℝ)^2 * variance N H ≤ C * (N : ℝ) ^ (2 * a + 1)

theorem prefixEnergyGrowth_of_meanSquareWindowBudget (h : MeanSquareWindowBudget) :
    PrefixEnergyGrowth := by
  intro a ha
  obtain ⟨C, hC, hV⟩ := h a ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [hV] with N hN
  obtain ⟨H, J, hH, hJ, hB⟩ := hN
  exact (prefixEnergy_le_variance hH hJ).trans hB

theorem beta_grh_of_meanSquareWindowBudget (h : MeanSquareWindowBudget) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_prefixEnergyGrowth (prefixEnergyGrowth_of_meanSquareWindowBudget h) hz h0 h1

#print axioms beta_grh_of_meanSquareWindowBudget

end RiemannResearch.Analysis.ModFourPrimeVariance
