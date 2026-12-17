import RiemannResearch.RH.MobiusNegativeTail
import RiemannResearch.RH.MertensEnergyRH
import RiemannResearch.Analysis.FirstMellinSeries
import Mathlib.Tactic
/-!
# A cofinal absolute Mertens moment suffices for global simplicity
Source: supplied *Random prime powers and zeta ordinates*, §6, and the
existing MertensEnergyRH expansion. This is an arithmetic sufficient
condition. No reciprocal estimate near the critical line is assumed.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.MobiusNegativeTail
open MertensWeightedEnergy RiemannResearch.Analysis.Cesaro

def absoluteMoment (δ : ℝ) : ℝ :=
  ∑' n : ℕ, |mertensPrefix (n+1)| * ((n:ℝ)+1)^(-1 - (1 / 2 + δ))


def MomentFinite (δ : ℝ) : Prop :=
  Summable (fun n : ℕ => |mertensPrefix (n+1)| * ((n:ℝ)+1)^(-1 - (1 / 2 + δ)))

theorem inv_right {s : ℂ} (hs : 1 < s.re) :
    mertensTransform s = (riemannZeta s)⁻¹ :=
  mertensTransform_eq_inv_zeta (s.re/2) (by apply hasFiniteEnergy_of_half_lt; linarith)
    hs (by linarith)

theorem moment_continuation {δ : ℕ → ℝ} (hp : ∀ i, 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (he : ∀ i, MomentFinite (δ i)) :
    AnalyticOnNhd ℂ mertensTransform {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  change 1 / 2 < s.re at hs
  obtain ⟨i,hi⟩ := (hδ.eventually (gt_mem_nhds (by linarith : 0 < s.re - 1 / 2))).exists
  let σ := 1 / 2 + δ i
  have ha : Summable (fun n : ℕ =>
      ‖(mertensPrefix (n+1) : ℂ)‖ * ((n:ℝ)+1)^(-1-σ)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, σ, MomentFinite] using he i
  have h := firstMellinSeries_analyticOnNhd (fun n => (mertensPrefix n : ℂ)) σ
    (by dsimp [σ]; linarith [hp i]) ha s (by dsimp [σ]; linarith)
  have heq : firstMellinSeries (fun n => (mertensPrefix n : ℂ)) = mertensTransform := by
    funext z
    simp only [firstMellinSeries, mertensTransform, mul_comm]
  rw [heq] at h
  exact h

/-- Continue the product, retaining the removable value of the pole. -/
theorem moment_product (ha : AnalyticOnNhd ℂ mertensTransform {s : ℂ | 1 / 2 < s.re})
    {s : ℂ} (hs : 1 / 2 < s.re) :
    RiemannResearch.RH.Burnol.regularZetaRatio s * mertensTransform s = (s-1)/s := by
  have h0 {z : ℂ} (hz : 1 / 2 < z.re) : z ≠ 0 := by
    intro he
    simp only [he, Complex.zero_re] at hz
    linarith
  have hl : AnalyticOnNhd ℂ
      (fun z => RiemannResearch.RH.Burnol.regularZetaRatio z * mertensTransform z)
      {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    exact (RiemannResearch.RH.Burnol.analyticAt_regularZetaRatio (h0 hz)).mul
      (ha z hz)
  have hr : AnalyticOnNhd ℂ (fun z : ℂ => (z-1)/z)
      {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    exact (analyticAt_id.sub analyticAt_const).div analyticAt_id (h0 hz)
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : (fun z => RiemannResearch.RH.Burnol.regularZetaRatio z * mertensTransform z)
      =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ => (z-1)/z) := by
    filter_upwards [ho.mem_nhds (x := (2 : ℂ)) (by norm_num)] with z hz
    change 1 < z.re at hz
    have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
    rw [RiemannResearch.RH.Burnol.regularZetaRatio_eq (by linarith) hz1,
      inv_right hz,
      mul_assoc, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_le_re hz.le), mul_one]
  exact (hl.eqOn_of_preconnected_of_eventuallyEq hr
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (z₀ := (2 : ℂ)) (by change 1 / 2 < (2 : ℂ).re; norm_num) he).eq_of_mem hs

theorem moment_bound {s : ℂ} (hs0 : 0 < s.re) (ha : MomentFinite (s.re - 1 / 2)) :
    ‖mertensTransform s‖ ≤ ‖s‖ * absoluteMoment (s.re - 1 / 2) := by
  unfold absoluteMoment mertensTransform
  unfold MomentFinite at ha
  rw [show 1 / 2 + (s.re - 1 / 2) = s.re by ring] at ha ⊢
  have hh := ha.hasSum.mul_left ‖s‖
  apply tsum_of_norm_bounded hh
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) * |mertensPrefix (n+1)| :=
        mul_le_mul_of_nonneg_right
          (mellinFirst_norm_le s hs0 (n+1) (Nat.succ_pos _)) (abs_nonneg _)
      _ = _ := by
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show -s.re - 1 = -1 - s.re by ring]
        ring

theorem simple_of_cofinal_moment (δ : ℕ → ℝ) (hp : ∀ i, 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (he : ∀ i, MomentFinite (δ i))
    (hm : Tendsto (fun i => (δ i) ^ 2 * absoluteMoment (δ i)) atTop (𝓝 0))
    {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ : ρ.re = 1 / 2) :
    deriv riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by intro h; norm_num [h] at hρ
  let z (i : ℕ) := ρ + (δ i : ℂ)
  have ht : Tendsto z atTop (𝓝 ρ) := by
    simpa [z,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ).const_add ρ
  have hs (i : ℕ) : 1 / 2 < (z i).re := by
    simp only [z, Complex.add_re,Complex.ofReal_re,hρ]; linarith [hp i]
  refine simple_of_subquadratic hρ1 hz (F := fun i => mertensTransform (z i)) one_ne_zero ht ?_ ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (isOpen_ne.mem_nhds hρ1)] with i hi
    have h := moment_product (moment_continuation hp hδ he) (hs i)
    have hn : z i ≠ 0 := by
      intro e
      have hh := hs i
      norm_num [e] at hh
    rw [RiemannResearch.RH.Burnol.regularZetaRatio_eq (by linarith [hs i]) hi, mul_assoc] at h
    exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hi) hn)
      ((mul_one _).trans h.symm)
  · have hh := ht.norm.mul hm
    rw [mul_zero] at hh
    apply squeeze_zero_norm _ hh
    intro i
    have heq : (z i).re-1 / 2 = δ i := by simp [z,hρ]
    have h := moment_bound (s := z i) (by linarith [hs i]) (by rw [heq]; exact he i)
    rw [heq] at h
    rw [norm_mul, norm_pow, show z i-ρ = (δ i : ℂ) by simp [z], Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

/-- Joint conclusion. Only convergence and the indicated scaled limit are
required on a single positive sequence tending to zero. -/
theorem rh_simple_of_cofinal_moment (δ : ℕ → ℝ) (hp : ∀ i, 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (he : ∀ i, MomentFinite (δ i))
    (hm : Tendsto (fun i => (δ i) ^ 2 * absoluteMoment (δ i)) atTop (𝓝 0)) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ)+1)) → ρ ≠ 1 → deriv riemannZeta ρ ≠ 0 := by
  have rh : RiemannHypothesis := by
    apply RiemannResearch.RH.PrimeTreeEuler.riemannHypothesis_iff_rootExtends.mpr
    refine ⟨mertensTransform, moment_continuation hp hδ he, ?_⟩
    intro s hs
    rw [inv_right hs]
    exact RiemannResearch.RH.PrimeTreeEuler.tendsto_treeRoot hs
  exact ⟨rh,fun ρ hz hnt hρ => simple_of_cofinal_moment δ hp hδ he hm hz (rh ρ hz hnt hρ)⟩

end RiemannResearch.RH.MobiusNegativeTail
