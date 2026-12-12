import RiemannResearch.Analysis.CesaroFiniteCalculus
import RiemannResearch.Analysis.MellinDifferenceBounds
import RiemannResearch.RH.WeilExplicitFormula.Statement.Seam
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.LogDeriv
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed prime-power means for ζ and nonprincipal Dirichlet characters

A common source packages a Dirichlet polynomial coefficient and the
correction to its logarithmic derivative. For ζ we center Λ(n) by one,
so the correction is ζ itself. For nonprincipal χ it vanishes. Both
Mellin differences and both terminal terms are retained exactly.

The classical logarithmic-derivative formulae on Re s > 1 come from
Mathlib, NumberTheory/LSeries/Dirichlet. The two summations by parts
use the project's CesaroFiniteCalculus.
-/

noncomputable section
open Filter Set Asymptotics
open scoped Topology ArithmeticFunction
open RiemannResearch.Analysis.Cesaro
namespace RiemannResearch.Analysis.SignedPrimeCesaro

structure Source where
  coeff : ℕ → ℂ
  L : ℂ → ℂ
  regular : ℂ → ℂ
  growth : ∀ n : ℕ, 0 < n → ‖coeff n‖ ≤ (n : ℝ)
  analytic : AnalyticOnNhd ℂ L {1}ᶜ
  correction : AnalyticOnNhd ℂ regular {1}ᶜ
  initial : ∀ s : ℂ, 1 < s.re → L s ≠ 0
  absolute : ∀ s : ℂ, 1 < s.re → LSeriesSummable coeff s
  formula : ∀ s : ℂ, 1 < s.re → LSeries coeff s = -deriv L s / L s - regular s

/-- Center Λ before summing. The subtracted Dirichlet series on Re s > 1
is ζ(s), which is regular at each strip zero. -/
def zeta : Source where
  coeff := (fun n => (Λ n : ℂ)) - (1 : ℕ → ℂ)
  L := riemannZeta
  regular := riemannZeta
  growth := by
    intro n hn
    apply (norm_sub_le (Λ n : ℂ) 1).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      norm_one]
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n),
      Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ))]
  analytic := Zeta23.riemannZeta_analyticOnNhd_compl_one
  correction := Zeta23.riemannZeta_analyticOnNhd_compl_one
  initial := fun _ hs => riemannZeta_ne_zero_of_one_lt_re hs
  absolute := fun _ hs => (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub
      (LSeriesSummable_one_iff.mpr hs)
  formula := by
    intro s hs
    rw [LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
      (LSeriesSummable_one_iff.mpr hs),
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      LSeries_one_eq_riemannZeta hs]

/-- The nonprincipal character case requires no pole correction. -/
def character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : Source where
  coeff := fun n => χ (n : ZMod q) * (Λ n : ℂ)
  L := χ.LFunction
  regular := fun _ => 0
  growth := by
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (DirichletCharacter.norm_le_one χ _)).trans
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n),
      Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ))]
  analytic := (Zeta23.ThmE.LFunction_analyticOnNhd hχ).mono (subset_univ _)
  correction := analyticOnNhd_const
  initial := by
    intro s hs
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  absolute := fun _ hs => χ.LSeriesSummable_twist_vonMangoldt hs
  formula := by
    intro s hs
    rw [sub_zero, χ.LFunction_eq_LSeries hs, χ.deriv_LFunction_eq_deriv_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs

variable (D : Source)

/-- Average of the complex prime-power prefixes. -/
def signedMean (N : ℕ) : ℂ := mean (partialSum D.coeff) N

def massTerm (b : ℝ) (n : ℕ) : ℝ :=
  ‖signedMean D (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-b - 1)

def Weighted (b : ℝ) : Prop := Summable (massTerm D b)

def transform (s : ℂ) : ℂ :=
  ∑' n : ℕ, mellinSecond s (n + 1) * signedMean D (n + 1)

/-- Both boundary terms are kept, including the contribution of the last raw prefix. -/
theorem double_abel (N : ℕ) (s : ℂ) :
    partialSum (fun n => (n : ℂ) ^ (-s) * D.coeff n) N =
      partialSum (fun n => mellinSecond s n * signedMean D n) N +
        mellinFirst s (N + 1) * partialSum (partialSum D.coeff) N +
        ((N + 1 : ℕ) : ℂ) ^ (-s) * partialSum D.coeff N := by
  rw [finite_abel (fun n : ℕ => (n : ℂ) ^ (-s)) D.coeff]
  change partialSum (fun n => mellinFirst s n * partialSum D.coeff n) N + _ = _
  rw [mellin_pairing_prefix, ← nat_mul_mean (partialSum D.coeff) N]
  unfold signedMean
  ring

private theorem prefix_norm (N : ℕ) :
    ‖partialSum D.coeff N‖ ≤ (N : ℝ)^2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖D.coeff (k+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (N : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by
        exact_mod_cast (Finset.mem_range.mp hk : k + 1 ≤ N)
      exact (D.growth (k+1) (Nat.succ_pos k)).trans hkN
    _ = _ := by simp [sq]

private theorem double_prefix_norm (N : ℕ) :
    ‖partialSum (partialSum D.coeff) N‖ ≤ (N : ℝ) * (N : ℝ)^2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖partialSum D.coeff (k+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (N : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply (prefix_norm D (k+1)).trans
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (Finset.mem_range.mp hk : k + 1 ≤ N)
    _ = _ := by simp

private theorem boundary_tendsto {s : ℂ} (hs : 2 < s.re) :
    Tendsto (fun N : ℕ => mellinFirst s (N+1) * partialSum (partialSum D.coeff) N +
      ((N + 1 : ℕ) : ℂ) ^ (-s) * partialSum D.coeff N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (‖s‖ + 1) * (N : ℝ) ^ (-(s.re - 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := ‖s‖ + 1)).mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 0 < (N : ℝ) := by positivity
  have hle : (N : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
  calc
    _ ≤ (‖s‖ * (N : ℝ) ^ (-s.re - 1)) * ((N : ℝ) * (N : ℝ)^2) +
        (N : ℝ) ^ (-s.re) * (N : ℝ)^2 := by
      apply add_le_add
      · exact mul_le_mul ((mellinFirst_norm_le s (by linarith) (N+1) (Nat.succ_pos N)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn hle (by linarith))
            (norm_nonneg _))) (double_prefix_norm D N) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hn hle (by linarith))
          (prefix_norm D N) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(s.re-2) = -s.re+2 by ring, Real.rpow_add hn, Real.rpow_sub hn,
        Real.rpow_one, Real.rpow_two]
      field_simp

private theorem term_bound {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : b ≤ s.re) (n : ℕ) :
    ‖mellinSecond s (n+1) * signedMean D (n+1)‖ ≤
      ‖s * (s + 1)‖ * massTerm D b n := by
  have hn : 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [norm_mul, massTerm]
  calc
    _ ≤ (‖s * (s + 1)‖ * ((n+1 : ℕ) : ℝ) ^ (-b - 1)) * ‖signedMean D (n+1)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (mellinSecond_norm_le s (hb.trans_le hs) (n+1) (Nat.succ_pos n)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
          (norm_nonneg _))
    _ = _ := by ring

variable {D} {b : ℝ}

private theorem locally_uniform (hb : 0 < b) (h : Weighted D b) :
    TendstoLocallyUniformlyOn
      (fun N s => partialSum (fun n => mellinSecond s n * signedMean D n) N)
      (transform D) atTop {s : ℂ | b < s.re} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let R := ‖z * (z+1)‖ + 1
  let U := {w : ℂ | b < w.re} ∩ {w : ℂ | ‖w * (w+1)‖ < R}
  have hU : U ∈ 𝓝[{s : ℂ | b < s.re}] z := by
    apply mem_nhdsWithin_of_mem_nhds
    apply inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
    exact (isOpen_lt (by fun_prop : Continuous (fun w : ℂ => ‖w * (w+1)‖))
      continuous_const).mem_nhds (show ‖z * (z+1)‖ < R by unfold R; linarith)
  refine ⟨U, hU, ?_⟩
  apply tendstoUniformlyOn_tsum_nat_eventually
    (f := fun n s => mellinSecond s (n+1) * signedMean D (n+1))
    ((show Summable (massTerm D b) from h).mul_left R)
  filter_upwards with n
  intro s hs
  exact (term_bound D hb hs.1.le n).trans (mul_le_mul_of_nonneg_right hs.2.le
    (by unfold massTerm; positivity))

private theorem analytic_transform (hb : 0 < b) (h : Weighted D b) :
    AnalyticOnNhd ℂ (transform D) {s : ℂ | b < s.re} := by
  have ho : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (locally_uniform hb h).differentiableOn _ ho
  filter_upwards with N
  unfold partialSum
  apply Differentiable.differentiableOn
  apply Differentiable.fun_sum
  intro n _
  have hd (k : ℕ) : Differentiable ℂ (fun s => mellinFirst s (k+1)) := by
    unfold mellinFirst
    exact (differentiable_id.neg.const_cpow
      (Or.inl (by exact_mod_cast Nat.succ_ne_zero k))).sub
        (differentiable_id.neg.const_cpow
          (Or.inl (by exact_mod_cast Nat.succ_ne_zero (k+1))))
  unfold mellinSecond
  exact (((hd n).sub (hd (n+1))).const_mul ((n + 1 : ℕ) : ℂ)).mul_const (signedMean D (n + 1))

private theorem ordered_tendsto (D : Source) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => partialSum (fun n => (n : ℂ) ^ (-s) * D.coeff n) N) atTop
      (𝓝 (-deriv D.L s / D.L s - D.regular s)) := by
  have ht := (D.absolute s hs).LSeriesHasSum
  rw [← D.formula s hs]
  apply (ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with N
  simp only [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, add_zero, partialSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv, mul_comm]

/-- A connected union of two convex sets reaches the full critical strip
from the right half-plane while avoiding the exceptional point 1. -/
theorem product_identity (hb : 0 < b) (h : Weighted D b)
    {s : ℂ} (hs : b < s.re) (hs' : s.re < 1) :
    deriv D.L s + (transform D s + D.regular s) * D.L s = 0 := by
  let U : Set ℂ := {z | b < z.re} ∩ {z | 0 < z.im}
  let V : Set ℂ := {z | b < z.re} ∩ {z | z.re < 1}
  have hc : IsPreconnected (U ∪ V) := by
    apply IsPreconnected.union' (s := U) (t := V) _
      ((convex_halfSpace_re_gt b).inter (convex_halfSpace_im_gt 0)).isPreconnected
      ((convex_halfSpace_re_gt b).inter (convex_halfSpace_re_lt 1)).isPreconnected
    refine ⟨s.re + Complex.I, ?_⟩
    simp [U, V, hs, hs']
  have hsub : U ∪ V ⊆ {z : ℂ | b < z.re} := by
    rintro z (hz | hz) <;> exact hz.1
  have hne : U ∪ V ⊆ ({1}ᶜ : Set ℂ) := by
    rintro z hz (he : z = 1)
    subst z
    simp [U, V] at hz
  have hf := D.analytic.mono hne
  have ha : AnalyticOnNhd ℂ (fun z => deriv D.L z +
      (transform D z + D.regular z) * D.L z) (U ∪ V) :=
    hf.deriv.add ((((analytic_transform hb h).mono hsub).add (D.correction.mono hne)).mul hf)
  have he : (fun z => deriv D.L z + (transform D z + D.regular z) * D.L z)
      =ᶠ[𝓝 (3 + Complex.I)] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 + Complex.I).re by norm_num)] with z hz
    change 2 < z.re at hz
    have hlim := (locally_uniform hb h).tendsto_at
      (show z ∈ {w : ℂ | b < w.re} from show b < z.re by linarith)
    have ho : Tendsto (fun N => partialSum (fun n => (n : ℂ) ^ (-z) * D.coeff n) N)
        atTop (𝓝 (transform D z)) := by
      simpa only [double_abel, add_assoc, add_zero] using hlim.add (boundary_tendsto D hz)
    have heq := tendsto_nhds_unique ho (ordered_tendsto D (by linarith))
    rw [heq, sub_add_cancel, div_mul_cancel₀ _ (D.initial z (by linarith)), add_neg_cancel]
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc
    (show (3 + Complex.I) ∈ U ∪ V from Or.inl (by norm_num [U]; linarith)) he
    (show s ∈ U ∪ V from Or.inr ⟨hs,hs'⟩)

/-- Absolute Mellin majorant with signed cancellation inside the mean. -/
theorem logDeriv_bound (hb : 0 < b) (h : Weighted D b)
    {s : ℂ} (hs : b < s.re) (hs' : s.re < 1) :
    ‖logDeriv D.L s‖ ≤ ‖s * (s+1)‖ * (∑' n, massTerm D b n) + ‖D.regular s‖ := by
  have hsum := (show Summable (massTerm D b) from h).mul_left ‖s * (s+1)‖
  have ht := term_bound D hb hs.le
  have hbound : ‖transform D s‖ ≤ ‖s * (s+1)‖ * ∑' n, massTerm D b n := by
    unfold transform
    rw [← tsum_mul_left]
    have hm := hsum.of_nonneg_of_le (fun n => norm_nonneg _) ht
    exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum ht hsum)
  refine le_trans ?_ (add_le_add hbound (le_refl ‖D.regular s‖))
  rw [logDeriv_apply]
  by_cases hn : D.L s = 0
  · rw [hn, div_zero, norm_zero]
    positivity
  rw [eq_neg_of_add_eq_zero_left (product_identity hb h hs hs'),
    neg_div, mul_div_cancel_right₀ _ hn, norm_neg]
  exact norm_add_le _ _

theorem finite_order (D : Source) {ρ : ℂ} (h1 : ρ.re < 1) :
    analyticOrderAt D.L ρ ≠ ⊤ := by
  have hρ : ρ ∈ ({1}ᶜ : Set ℂ) := by
    intro he
    change ρ = 1 at he
    simp [he] at h1
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine D.analytic.analyticOrderAt_ne_top_of_isPreconnected
    Zeta23.isConnected_compl_one.isPreconnected h2 hρ ?_
  rw [(D.analytic 2 h2).analyticOrderAt_eq_zero.mpr (D.initial 2 (by norm_num))]
  exact ENat.zero_ne_top

/-- A finite sum bound on the signed means supplies the Mellin majorant. -/
theorem weighted_of_mean_mass {a : ℝ} (ha : 0 < a) (hab : a < b)
    (h : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖signedMean D n‖)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (a + 1)) : Weighted D b := by
  have hS : LSeriesSummable (signedMean D) ((b + 1 : ℝ) : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO h
      (by linarith : 0 ≤ a + 1) (by simpa using add_lt_add_right hab 1)
  have ht : Summable (fun n : ℕ =>
      ‖LSeries.term (signedMean D) ((b + 1 : ℝ) : ℂ) (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr hS.norm
  unfold Weighted
  convert ht using 1
  funext n
  rw [massTerm, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  simp only [Complex.ofReal_re]
  rw [show -b - 1 = -(b + 1) by ring, Real.rpow_neg (by positivity), div_eq_mul_inv]

end RiemannResearch.Analysis.SignedPrimeCesaro
