import RiemannResearch.Analysis.MellinDifferenceBounds
import RiemannResearch.Analysis.CesaroFiniteCalculus
import RiemannResearch.Analysis.AnalyticLinearODE
import RiemannResearch.Analysis.ModFourPrimeVariance
import RiemannResearch.Analysis.ModFourMellinTrial
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From signed variance to GRH for the actual Dirichlet beta function

Source: user-provided variance argument following 6d9eec26. The growth estimate
is conditional. The limits are taken in increasing integer order. Only the
Abel-transformed series uses absolute summability to the left of Re s = 1.
The identity theorem continues a product, never a quotient through a possible zero.
-/

noncomputable section
open Filter Set
open scoped Topology ArithmeticFunction
open RiemannResearch.Analysis.Cesaro
open RiemannResearch.ImprimitiveEuler.ModFourTrial
namespace RiemannResearch.Analysis.ModFourPrimeVariance

def twist (n : ℕ) : ℂ := chiFour (n : ZMod 4) * (Λ n : ℂ)

theorem partialSum_twist (N : ℕ) : partialSum twist N = (psi N : ℂ) := by
  unfold psi coefficients partialSum twist
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, value_eq_actual_character, chiFour, mul_comm]

def ordered (N : ℕ) (s : ℂ) := partialSum (fun n => (n : ℂ) ^ (-s) * twist n) N

theorem ordered_abel (N : ℕ) (s : ℂ) :
    ordered N s = partialSum (fun n => mellinFirst s n * (psi n : ℂ)) N +
      ((N+1 : ℕ) : ℂ) ^ (-s) * (psi N : ℂ) := by
  unfold ordered
  rw [finite_abel]
  simp only [mellinFirst, partialSum_twist]


/-- Square-root cancellation with an arbitrarily small exponent loss. -/
def PsiGrowth : Prop :=
  ∀ a : ℝ, 1 / 2 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, |psi N| ≤ C * (N : ℝ) ^ a

/-- Exact full-window Cauchy budget. A single length per cutoff and exponent suffices. -/
def VarianceBudget : Prop :=
  ∀ a : ℝ, 1 / 2 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ H : ℕ, 0 < H ∧
      ((N + H - 1 : ℕ) : ℝ) * variance N H ≤
        ((H : ℝ) * (C * (N : ℝ) ^ a)) ^ 2

theorem psiGrowth_of_varianceBudget (h : VarianceBudget) : PsiGrowth := by
  intro a ha
  obtain ⟨C, hC, hV⟩ := h a ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [hV] with N hN
  obtain ⟨H, hH, hB⟩ := hN
  have hsq := (psi_cauchy N H).trans hB
  rw [mul_pow, ← sq_abs (psi N)] at hsq
  have hl := le_of_mul_le_mul_left hsq (by positivity : 0 < (H : ℝ)^2)
  exact le_of_sq_le_sq hl (by positivity)

/-- The usual near-macroscopic criterion with explicit constant factors. -/
def LongWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ H : ℕ, 0 < H ∧ H ≤ N ∧ c * N ≤ (H : ℝ) ∧
      variance N H ≤ (N : ℝ) * H * (C * (N : ℝ) ^ ε)

theorem psiGrowth_of_longWindows (h : LongWindows) : PsiGrowth := by
  intro a ha
  obtain ⟨c, C, hc, hC, hV⟩ := h (2 * a - 1) (by linarith)
  refine ⟨Real.sqrt (2 * C / c), by positivity, ?_⟩
  filter_upwards [hV, eventually_ge_atTop 1] with N hN hn
  obtain ⟨H, hH, hHN, hlow, hB⟩ := hN
  have hp : 0 < (N : ℝ) := by positivity
  have hm : (N : ℝ) ^ (2 * a - 1) = ((N : ℝ) ^ a) ^ 2 / N := by
    rw [two_mul, Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_one, sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < c * (N : ℝ) by positivity)
  calc
    _ ≤ (H : ℝ) * psi N ^ 2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
    _ ≤ _ := psi_sq_le_of_variance_le _ hH hHN hB
    _ = _ := by rw [hm]; field_simp

def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

theorem halfPlane_open : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

/-- Only the first differences are summed as an unordered series. -/
def transform (s : ℂ) : ℂ :=
  ∑' n : ℕ, mellinFirst s (n + 1) * (psi (n + 1) : ℂ)

private theorem bound_difference {a b C R : ℝ} {n : ℕ} {s : ℂ}
    (hn : 0 < n) (hb : 0 < b) (hs : b ≤ s.re) (hr : ‖s‖ ≤ R)
    (hc : 0 < C) (hp : |psi n| ≤ C * (n : ℝ) ^ a) :
    ‖mellinFirst s n * (psi n : ℂ)‖ ≤ R * C * (n : ℝ) ^ (a - b - 1) := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (‖s‖ * (n : ℝ) ^ (-s.re - 1)) * (C * (n : ℝ) ^ a) :=
      mul_le_mul (mellinFirst_norm_le s (hb.trans_le hs) n hn) hp (abs_nonneg _) (by positivity)
    _ ≤ (R * (n : ℝ) ^ (-b - 1)) * (C * (n : ℝ) ^ a) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hr
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity)
        ((norm_nonneg _).trans hr)) (by positivity)
    _ = _ := by rw [show a - b - 1 = -b - 1 + a by ring, Real.rpow_add h0]; ring

private theorem bound_boundary {a b C : ℝ} {N : ℕ} {s : ℂ}
    (hn : 0 < N) (hb : 0 < b) (hs : b ≤ s.re)
    (hp : |psi N| ≤ C * (N : ℝ) ^ a) :
    ‖((N+1 : ℕ) : ℂ) ^ (-s) * (psi N : ℂ)‖ ≤ C * (N : ℝ) ^ (-(b-a)) := by
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (N : ℝ) := by positivity
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re,
    Complex.norm_real, Real.norm_eq_abs]
  have hpow : ((N+1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-b) := by
    refine le_trans (Real.rpow_le_rpow_of_nonpos h0 (by simp) (by linarith : -s.re ≤ 0)) ?_
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc
    _ ≤ (N : ℝ) ^ (-b) * (C * (N : ℝ) ^ a) :=
      mul_le_mul hpow hp (abs_nonneg _) (by positivity)
    _ = _ := by rw [show -(b-a) = -b+a by ring, Real.rpow_add h0]; ring

theorem ordered_locallyUniform (h : PsiGrowth) :
    TendstoLocallyUniformlyOn ordered transform atTop halfPlane := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  change 1 / 2 < z.re at hz
  obtain ⟨b, hb, hbz⟩ := exists_between hz
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨C, hc, hp⟩ := h a ha
  have hb0 : 0 < b := by linarith
  let R := ‖z‖ + 1
  let U := {w : ℂ | b < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have hU : U ∈ 𝓝[halfPlane] z := by
    apply mem_nhdsWithin_of_mem_nhds
    exact inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbz)
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < R by unfold R; linarith))
  refine ⟨U, hU, ?_⟩
  have hsum : Summable (fun n : ℕ => R * C * ((n + 1 : ℕ) : ℝ) ^ (a - b - 1)) := by
    have ht : Summable (fun n : ℕ => R * C * (n : ℝ) ^ (a - b - 1)) :=
      (Real.summable_nat_rpow.mpr (by linarith : a-b-1 < -1)).mul_left _
    exact (summable_nat_add_iff 1).mpr ht
  have hu : TendstoUniformlyOn
      (fun N s => partialSum (fun n => mellinFirst s n * (psi n : ℂ)) N)
      transform atTop U := by
    apply tendstoUniformlyOn_tsum_nat_eventually
      (f := fun n s => mellinFirst s (n+1) * (psi (n+1) : ℂ)) hsum
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hp] with n hn
    intro s hs
    exact bound_difference (Nat.succ_pos n) hb0 hs.1.le hs.2.le hc hn
  have hbd : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(b-a))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hu _ he, hbd.eventually (gt_mem_nhds he), hp,
    eventually_ge_atTop 1] with N hN ht hpN hn
  intro s hs
  rw [ordered_abel]
  refine lt_of_le_of_lt (dist_triangle _ (partialSum
    (fun n => mellinFirst s n * (psi n : ℂ)) N) _) ?_
  rw [dist_eq_norm, dist_eq_norm, show ∀ x y : ℂ, x - (x + y) = -y from fun x y => by ring, norm_neg]
  rw [← dist_eq_norm]
  have hl := (bound_boundary (show 0 < N from hn) hb0 hs.1.le hpN).trans_lt ht
  exact (add_lt_add (hN s hs) hl).trans_eq (add_halves ε)

theorem transform_analytic (h : PsiGrowth) : AnalyticOnNhd ℂ transform halfPlane := by
  apply DifferentiableOn.analyticOnNhd _ halfPlane_open
  apply (ordered_locallyUniform h).differentiableOn _ halfPlane_open
  filter_upwards with N
  unfold ordered partialSum
  apply Differentiable.differentiableOn
  apply Differentiable.fun_sum
  intro n _
  exact (differentiable_id.neg.const_cpow
    (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))).mul_const _

private theorem beta_nonprincipal : chiFour ≠ 1 :=
  Zeta23.ThmE.ne_one_of_primitive (by decide) chiFour_isPrimitive

private theorem beta_analytic : AnalyticOnNhd ℂ chiFour.LFunction halfPlane :=
  (Zeta23.ThmE.LFunction_analyticOnNhd beta_nonprincipal).mono (subset_univ _)

private theorem halfPlane_connected : IsPreconnected halfPlane :=
  (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected

/-- Agreement with Mathlib's absolute L-series is used only on Re s > 1. -/
theorem ordered_tendsto_right {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => ordered N s) atTop
      (𝓝 (-deriv chiFour.LFunction s / chiFour.LFunction s)) := by
  have h : LSeriesSummable twist s := chiFour.LSeriesSummable_twist_vonMangoldt hs
  have ht : HasSum (LSeries.term twist s) (LSeries twist s) := h.LSeriesHasSum
  have he : LSeries twist s = -deriv chiFour.LFunction s / chiFour.LFunction s := by
    rw [chiFour.LFunction_eq_LSeries hs, chiFour.deriv_LFunction_eq_deriv_LSeries hs]
    exact chiFour.LSeries_twist_vonMangoldt_eq hs
  rw [← he]
  apply (ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with N
  simp only [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, add_zero,
    ordered, partialSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv, mul_comm]

/-- Continue the product identity, without dividing at a candidate zero. -/
theorem beta_ode (h : PsiGrowth) {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv chiFour.LFunction s + transform s * chiFour.LFunction s = 0 := by
  have hA : AnalyticOnNhd ℂ (fun z => deriv chiFour.LFunction z +
      transform z * chiFour.LFunction z) halfPlane :=
    beta_analytic.deriv.add ((transform_analytic h).mul beta_analytic)
  have he : (fun z => deriv chiFour.LFunction z + transform z * chiFour.LFunction z)
      =ᶠ[𝓝 (2 : ℂ)] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    change 1 < z.re at hz
    have heq := tendsto_nhds_unique
      ((ordered_locallyUniform h).tendsto_at (show z ∈ halfPlane from
        show 1 / 2 < z.re by linarith)) (ordered_tendsto_right hz)
    have hn : chiFour.LFunction z ≠ 0 := by
      rw [chiFour.LFunction_eq_LSeries hz]
      exact chiFour.LSeries_ne_zero_of_one_lt_re hz
    rw [heq, div_mul_cancel₀ _ hn, add_neg_cancel]
  exact hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    halfPlane_connected (show (2 : ℂ) ∈ halfPlane by norm_num [halfPlane]) he
    (show s ∈ halfPlane from hs)

theorem beta_ne_zero (h : PsiGrowth) {s : ℂ} (hs : 1 / 2 < s.re) :
    chiFour.LFunction s ≠ 0 := by
  apply beta_analytic.ne_zero_of_deriv_eq_mul (transform_analytic h).neg halfPlane_open
    halfPlane_connected _ (show (2 : ℂ) ∈ halfPlane by norm_num [halfPlane])
    (Zeta23.ThmE.LFunction_two_ne_zero beta_nonprincipal) hs
  intro z hz
  change deriv chiFour.LFunction z = -transform z * chiFour.LFunction z
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (beta_ode h hz)

/-- GRH for the primitive conductor-four character, conditional on the stated growth. -/
theorem beta_grh_of_psiGrowth (h : PsiGrowth) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 := by
  apply le_antisymm
  · exact le_of_not_gt fun hs => beta_ne_zero h hs hz
  · by_contra! hs
    have hr := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) chiFour_isPrimitive
      s ⟨hz, h0, h1⟩
    apply beta_ne_zero h (s := 1 - star s) _ hr.1
    simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    linarith

theorem beta_grh_of_variance (h : VarianceBudget) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_psiGrowth (psiGrowth_of_varianceBudget h) hz h0 h1

theorem beta_grh_of_longWindows (h : LongWindows) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_psiGrowth (psiGrowth_of_longWindows h) hz h0 h1

#print axioms beta_grh_of_variance
#print axioms beta_grh_of_longWindows

end RiemannResearch.Analysis.ModFourPrimeVariance
