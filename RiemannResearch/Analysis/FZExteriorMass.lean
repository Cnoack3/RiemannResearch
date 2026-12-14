import RiemannResearch.Analysis.ActualZeroInghamHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroTailDensityTransfer
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic

/-!
# Removing the exterior horizontal marks from circle discrepancy

The input for the unconditional result is the checked reflected Ingham
estimate in ActualZeroInghamHorizontalEnergy. For its profile see Chourasiya
and Simonič https://arxiv.org/abs/2507.15184, Theorem 1. A separate
calculation uses a one-log density hypothesis at a fixed interior slope.
See RH/FZEndpointEstimates.md for the target with both endpoints weighted.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- Weight of one occurrence. -/
def tilt (T c : ℝ) (i : Copies T) := Real.exp (c * Real.log T * copyDisplacement T i)

/-- Strict exterior. Equality is assigned to the core. -/
def exterior (T c δ : ℝ) :=
  badWeightedSum T δ (fun t => Real.exp (c * Real.log T * t))

/-- The boundary term and the complete finite tail before majorization. -/
theorem exterior_identity (T c δ : ℝ) (hδ : δ ≤ 1 / 2) :
    exterior T c δ = Real.exp (c * Real.log T * δ) * strictTail T δ +
      ∫ t in δ..(1 / 2), strictTail T t *
        (c * Real.log T * Real.exp (c * Real.log T * t)) :=
  badExp_layerCake T δ (c * Real.log T) hδ

theorem exterior_closed {T c a K δ : ℝ} (hT : 1 < T)
    (hc : 0 ≤ c) (hca : c < a) (hd : δ ≤ 1 / 2)
    (h : ∀ t ∈ Icc δ (1 / 2), strictTail T t ≤ K * Real.exp (-(a * Real.log T) * t)) :
    exterior T c δ ≤ K *
      (Real.exp (-((a-c) * Real.log T) * δ) + c / (a-c) *
        (Real.exp (-((a-c) * Real.log T) * δ) - Real.exp (-((a-c) * Real.log T) * (1/2)))) := by
  let l := c * Real.log T
  let q := a * Real.log T
  have hL := Real.log_pos hT
  have hl : 0 ≤ l := mul_nonneg hc hL.le
  have hq : 0 < q-l := sub_pos.mpr (mul_lt_mul_of_pos_right hca hL)
  have hi := badWeightedSum_le_of_expTail T δ K q
    (fun t => Real.exp (l*t)) (fun t => l*Real.exp (l*t)) hd (by fun_prop)
    (fun t => by
      simpa only [Function.comp_def,mul_one,one_mul,mul_comm] using
        (Real.hasDerivAt_exp (l*t)).comp t ((hasDerivAt_id t).const_mul l))
    (Real.exp_pos _).le (fun _ _ => mul_nonneg hl (Real.exp_pos _).le) h
  have he : (fun x : ℝ => Real.exp (-q*x)*(l*Real.exp (l*x))) =
      (fun x => l * Real.exp (-(q-l)*x)) := by
    funext x
    rw [mul_left_comm,← Real.exp_add]
    ring_nf
  rw [he,intervalIntegral.integral_const_mul,
    Real.integral_neg_exp δ (1/2) (q-l) hq.ne',← Real.exp_add,
    show l*δ + -q*δ = -(q-l)*δ by ring,
    show q-l = (a-c)*Real.log T by unfold q l; ring] at hi
  refine hi.trans_eq ?_
  have ha : 0 < a-c := sub_pos.mpr hca
  dsimp [l]
  field_simp
  <;> ring

theorem exterior_scaled {T c a K δ : ℝ} (hT : 1 < T)
    (hc : 0 ≤ c) (hca : c < a) (hK : 0 ≤ K) (hd : 0 ≤ δ)
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤ K * Real.exp (-(a * Real.log T) * t)) :
    exterior T c δ ≤ K * (1 + c / (a-c)) * Real.exp (-((a-c)*Real.log T)*δ) := by
  have hden := sub_pos.mpr hca
  by_cases hs : δ ≤ 1/2
  · refine (exterior_closed hT hc hca hs (fun t ht => h t ⟨hd.trans ht.1,ht.2⟩)).trans ?_
    linarith only [mul_nonneg (mul_nonneg hK (div_nonneg hc hden.le))
      (Real.exp_nonneg (-((a-c)*Real.log T)*(1/2)))]
  · rw [exterior,badWeightedSum_eq_zero_of_half_le _ _ _ (le_of_not_ge hs)]
    positivity

/-- A height-dependent cutoff in unscaled displacement. -/
def radiusCut (p : ℕ) (a c T g : ℝ) :=
  ((p : ℝ) * Real.log (Real.log T) + g) / ((a-c) * Real.log T)

theorem radiusCut_cancel {T c a : ℝ} (hT : 1 < T) (hca : c < a) (p : ℕ) (g : ℝ) :
    Real.log T ^ p * Real.exp (-((a-c)*Real.log T)*radiusCut p a c T g) =
      Real.exp (-g) := by
  have hL := Real.log_pos hT
  have ha := sub_pos.mpr hca
  rw [radiusCut,neg_mul,mul_div_cancel₀ _ (mul_pos ha hL).ne',neg_add,
    Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hL,← mul_assoc,
    mul_inv_cancel₀ (pow_pos hL _).ne',one_mul]

/-- All phases and all real heights. The logarithmic loss disappears on
the strict exterior. The cutoff can move by any nonnegative extra g. -/
theorem ingham_exterior {c : ℝ} (hc : 0 ≤ c) (hca : c < 4/3) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, max 2 (Real.exp 1) ≤ T → ∀ g : ℝ, 0 ≤ g →
      exterior T c (radiusCut 3 (4/3) c T g) ≤ D*T*Real.exp (-g) := by
  obtain ⟨C,hC,ht⟩ := exists_strictTail_ingham_exponential
  have hden := sub_pos.mpr hca
  refine ⟨C * (1 + c / (4/3-c)),by positivity,?_⟩
  intro T hT g hg
  have hT' : 1 < T := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2)
    ((le_max_left _ _).trans hT)
  have ht0 := zero_lt_one.trans hT'
  have hL := Real.log_pos hT'
  have hLL := Real.log_nonneg (show 1 ≤ Real.log T by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hT))
  refine (exterior_scaled hT' hc hca (K:=C*T*Real.log T^3) (by positivity)
    (δ:=radiusCut 3 (4/3) c T g) (by unfold radiusCut; positivity)
    (fun t hx => by simpa only [neg_mul] using ht T hT t hx.1)).trans_eq ?_
  rw [← radiusCut_cancel hT' hca 3 g]
  ring

#print axioms ingham_exterior


/-- A one-log input is optional. Its slope only enters the cutoff and
constant. This lemma makes no inference from the endpoint family. -/
theorem selberg_exterior {a c : ℝ} (h : UniformSelbergDensity a)
    (hc : 0 ≤ c) (hca : c < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      exterior T c (radiusCut 1 a c T g) ≤ D*T*Real.exp (-g) := by
  obtain ⟨C,H,hC,hH,hd⟩ := h
  have hden := sub_pos.mpr hca
  refine ⟨2 * C * (1 + c / (a-c)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (Real.exp 1)] with T hT ht
  have hT' := hH.trans_le hT
  have ht0 := zero_lt_one.trans hT'
  have hL := Real.log_pos hT'
  have hLL := Real.log_nonneg (show 1 ≤ Real.log T by
    simpa using Real.log_le_log (Real.exp_pos 1) ht)
  intro g hg
  refine (exterior_scaled hT' hc hca (K:=2*C*T*Real.log T) (by positivity)
    (δ:=radiusCut 1 a c T g) (by unfold radiusCut; positivity)
    (fun t hx => strictTail_of_selbergDensity T C a t ht0 hx (hd T hT))).trans_eq ?_
  rw [← radiusCut_cancel hT' hca 1 g]
  ring

end RiemannResearch.Analysis.FZInterval
