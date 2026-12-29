import RiemannResearch.Analysis.JacobiTruncatedEnergy
import RiemannResearch.Analysis.JacobiWaveProduct
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.JacobiPrimeEnergy
import RiemannResearch.Analysis.JacobiModelRescale
import RiemannResearch.Analysis.JacobiArcError
import RiemannResearch.Analysis.JacobiArcGeometry
import RiemannResearch.Analysis.JacobiPrimeWaves
import RiemannResearch.Analysis.JacobiFourierModel
import RiemannResearch.Analysis.JacobiLagSeries
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.RH.RamanujanOrdinatePhases
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Fixed capture for the recovered Jacobi coefficients

Source: JacobiFixedCapture.md. We integrate the product error before
taking the limit. All estimates are independent of the chosen stable
packets. No minor-arc bound is used.
-/
noncomputable section
open Finset MeasureTheory Filter AddCircle Zeta23
open RiemannResearch.RH.Pareto RiemannResearch.NumberTheory.GRHProgressions
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi TwinPowerTransfer TwinDelta CalibratedTwins
local notation "𝕋₁" => AddCircle (1 : ℝ)

theorem quarter_separation {X : ℕ} (hx : 6 ≤ X) :
    2 * quarterCut X ^ 2 < X ∧ quarterCut X ≤ X := by
  have hf : (quarterCut X : ℝ) ≤ (X:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 4
  rw [← Real.rpow_mul_natCast (by positivity)] at hh
  norm_num at hh
  have h : quarterCut X ^ 4 ≤ X := by exact_mod_cast hh
  have he : 2 * quarterCut X ^ 2 < X := by
    by_cases hq : quarterCut X < 2
    · have : quarterCut X ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · nlinarith [show 4 ≤ quarterCut X ^ 2 by nlinarith]
  exact ⟨he,by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (quarterCut X)]⟩

private def lagTone (q a : ℕ) (v : ℝ) : ℂ :=
  fourier (-((2:ℕ):ℤ)) (arcCenter q a + (v : 𝕋₁))

private theorem prime_coordinates {X : ℕ} (h : 2 * quarterCut X ^ 2 < X) (t : ℝ) :
    normalizedPrime X t = (massScale X : ℂ) * arcSum X (quarterCut X)
      (fun q a v => lagTone q a v * (onArc X t q a v * conj (onArc X 0 q a v))) := by
  have hz (x : 𝕋₁) : primePlus X x = conj (primeMinus X (mellinTest X 0) x) := by
    simp [primePlus, primeMinus, mellinTest, map_sum]
  simp only [normalizedPrime, primeArc, hz]
  rw [major_integral h _ (by unfold primeMinus; fun_prop)]
  rfl

private theorem arc_comparison {X Q : ℕ} {f g : ℕ → ℕ → ℝ → ℂ}
    {U V E D : ℕ → ℕ → ℝ → ℝ} {d b : ℝ}
    (h : ∀ q ∈ Icc 1 Q, ∀ a ∈ reducedResidues q,
      Continuous (f q a) ∧ Continuous (g q a) ∧ Continuous (U q a) ∧
      Continuous (V q a) ∧ Continuous (E q a) ∧ Continuous (D q a) ∧
      ∀ v, ‖f q a v - g q a v‖ ≤
        d * (U q a v + V q a v) + b * (E q a v + D q a v)) :
    ‖arcSum X Q f - arcSum X Q g‖ ≤
      d * (arcSum X Q U + arcSum X Q V) + b * (arcSum X Q E + arcSum X Q D) := by
  unfold arcSum
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  obtain ⟨hf,hg,hu,hv,he,hd,hb⟩ := h q hq a ha
  have hu' : Continuous (fun v => d * (U q a v + V q a v)) := (hu.add hv).const_mul d
  have he' : Continuous (fun v => b * (E q a v + D q a v)) := (he.add hd).const_mul b
  rw [← integral_sub hf.integrableOn_Icc hg.integrableOn_Icc,
    ← integral_add hu.integrableOn_Icc hv.integrableOn_Icc,
    ← integral_add he.integrableOn_Icc hd.integrableOn_Icc,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add hu'.integrableOn_Icc he'.integrableOn_Icc]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (hf.sub hg).norm.integrableOn_Icc
    (hu'.add he').integrableOn_Icc hb)

/-- The mass-normalized major wave differs from the signed model by o(1). -/
theorem prime_model_error_seq (grh : Goldbach.GRH) {H : ℝ} {τ : ℕ → ℝ}
    (ht : ∀ X, |τ X| ≤ H) :
    Tendsto (fun X => normalizedPrime X (τ X) - signedModel X (τ X)) atTop (𝓝 0) := by
  let P := fun X s q a v => ‖onArc X s q a v‖ ^ 2
  let E := fun X s q a v => ‖arcError X q a s v‖ ^ 2
  let f := fun X q a v => lagTone q a v * (onArc X (τ X) q a v * conj (onArc X 0 q a v))
  let g := fun X q a v => lagTone q a v * (centerWave X q (τ X) v * conj (centerWave X q 0 v))
  let R := fun X => arcSum X (quarterCut X) (f X) - arcSum X (quarterCut X) (g X)
  obtain ⟨C,hC,h⟩ := error_budget grh
  let K := C * (4 + 2*H)^2 + C * (4 + 2*|(0:ℝ)|)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hP : ∀ᶠ X in atTop, arcSum X (quarterCut X) (P X (τ X)) +
      arcSum X (quarterCut X) (P X 0) ≤ 4 * (X:ℝ) := by
    filter_upwards [eventually_ge_atTop 6] with X hx
    have hp (s) := wave_budget (by omega : 2 ≤ X) (quarter_separation hx).1 s
    exact (add_le_add (hp (τ X)) (hp 0)).trans (by linarith)
  have hE : ∀ᶠ X in atTop, arcSum X (quarterCut X) (E X (τ X)) +
      arcSum X (quarterCut X) (E X 0) ≤ K * (X:ℝ) ^ (3/4:ℝ) * Real.log X ^ 2 := by
    filter_upwards [eventually_ge_atTop 6] with X hx
    have he := h X (quarterCut X) hx (quarter_separation hx).2
    have hf : (quarterCut X : ℝ) ≤ (X:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 3
    rw [← Real.rpow_mul_natCast (by positivity)] at hh
    norm_num at hh
    have hc : C * (4 + 2*|τ X|)^2 * (Real.log X)^2 * (quarterCut X:ℝ)^3 ≤
        C * (4 + 2*H)^2 * (Real.log X)^2 * (quarterCut X:ℝ)^3 := by
      gcongr
      exact ht X
    refine (add_le_add ((he (τ X)).trans hc) (he 0)).trans ?_
    calc
      _ = K * (quarterCut X : ℝ)^3 * Real.log X ^ 2 := by unfold K; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK) (sq_nonneg _)
  have hR : ∀ᶠ X in atTop, ∀ d : ℝ, 0 < d →
      ‖R X‖ ≤ d * (arcSum X (quarterCut X) (P X (τ X)) + arcSum X (quarterCut X) (P X 0)) +
        (1 + d⁻¹) * (arcSum X (quarterCut X) (E X (τ X)) + arcSum X (quarterCut X) (E X 0)) := by
    filter_upwards [eventually_ge_atTop 6] with X hx d hd
    refine arc_comparison (f := f X) (g := g X) ?_
    intro q hq a ha
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    let : NeZero q := ⟨hq0.ne'⟩
    have hqX := (mem_Icc.mp hq).2.trans (quarter_separation hx).2
    have hu (s) : Continuous (onArc X s q a) :=
      (primeMinus_cont X s).comp (show Continuous (fun v : ℝ => arcCenter q a + (v:𝕋₁)) by
        fun_prop)
    have he (s) : Continuous (arcError X q a s) := by
      rw [show arcError X q a s = _ from funext (reduced_error hqX (mem_filter.mp ha).2 s)]
      exact resid_cont hx s (a:ZMod q)
    have hm (s) : Continuous (centerWave X q s) := by
      have hm' : Continuous (fun v => onArc X s q a v - arcError X q a s v) :=
        (hu s).sub (he s)
      simpa only [onArc,arcError,sub_sub_cancel] using hm'
    have hw : Continuous (lagTone q a) := by unfold lagTone; fun_prop
    refine ⟨hw.mul ((hu (τ X)).mul (Complex.continuous_conj.comp (hu 0))),
      hw.mul ((hm (τ X)).mul (Complex.continuous_conj.comp (hm 0))),
      (hu (τ X)).norm.pow 2, (hu 0).norm.pow 2, (he (τ X)).norm.pow 2, (he 0).norm.pow 2, ?_⟩
    intro v
    dsimp only [f,g]
    rw [← mul_sub]
    exact wave_product_error hd _ _ _ _ _ (le_of_eq (Circle.norm_coe _))
  refine (normalized_wave_product_tendsto (R := R) hK hP hE hR).congr' ?_
  filter_upwards [eventually_ge_atTop 6] with X hx
  unfold R
  rw [prime_coordinates (quarter_separation hx).1, signedModel_centers (by omega : 0 < X), mul_sub]
  rfl

theorem prime_model_error (grh : Goldbach.GRH) (t : ℝ) :
    Tendsto (fun X => normalizedPrime X t - signedModel X t) atTop (𝓝 0) :=
  prime_model_error_seq grh (H := |t|) (τ := fun _ => t) (fun _ => le_rfl)

/-- The normalized major wave converges uniformly on each fixed band. -/
theorem actual_uniform_limit (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) (H : ℝ) (hH : 0 ≤ H) :
    TendstoUniformlyOn
      (fun X t => normalizedMajor (fun n => read n (η n) (P n)) quarterCut X t)
      (fun t => (lagSeries : ℂ) * dyadicProfile t) atTop (Set.Icc (-H) H) := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let F := fun t => (lagSeries : ℂ) * dyadicProfile t
  let bad := fun X t => ε ≤ ‖normalizedPrime X t - F t‖
  have hc : ∀ X, ∃ t : ℝ, |t| ≤ H ∧ ((∃ u, |u| ≤ H ∧ bad X u) → bad X t) := by
    intro X
    by_cases hb : ∃ u, |u| ≤ H ∧ bad X u
    · obtain ⟨u,hu,hb⟩ := hb
      exact ⟨u,hu,fun _ => hb⟩
    exact ⟨0, by rwa [abs_zero], fun h => (hb h).elim⟩
  choose τ hτ hs using hc
  have he : Tendsto (fun X => normalizedPrime X (τ X) - F (τ X)) atTop (𝓝 0) := by
    simpa only [F, sub_add_sub_cancel,zero_add] using
      (prime_model_error_seq grh hτ).add (signedModel_uniform τ)
  have hn := he.norm
  rw [norm_zero] at hn
  filter_upwards [hn.eventually (Iio_mem_nhds hε), actual_normalizedPrime rh hp]
    with X hX hA t ht
  have hlt : ‖normalizedPrime X t - F t‖ < ε := by
    by_contra! h
    exact (not_le.mpr hX) (hs X ⟨t, abs_le.mpr ht, h⟩)
  rw [hA,dist_comm,dist_eq_norm]
  exact hlt

theorem actual_truncated_energy (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) (H : ℝ) (hH : 0 ≤ H) :
    Tendsto (fun X => scaledArc X (read X (η X) (P X)) (majorSet X (quarterCut X)) H)
      atTop (𝓝 (∫ t in Set.Icc (-H) H, ‖(lagSeries : ℂ) * dyadicProfile t‖ ^ 2)) :=
  fixed_energy_of_uniform (R := fun X => read X (η X) (P X)) (Q := quarterCut)
    (S := lagSeries) (actual_uniform_limit rh grh hp H hH)

theorem actual_normalized_limit (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) (t : ℝ) :
    Tendsto (fun X => normalizedMajor (fun n => read n (η n) (P n)) quarterCut X t)
      atTop (𝓝 ((lagSeries : ℂ) * dyadicProfile t)) := by
  have h : Tendsto (fun X => normalizedPrime X t) atTop
      (𝓝 ((lagSeries : ℂ) * dyadicProfile t)) := by
    obtain ⟨K,hK⟩ := modelFactor_bound t
    simpa only [signedModel,sub_add_cancel,zero_add] using
      (prime_model_error grh t).add (signed_profile lag_hasSum hK (modelFactor_limit t))
  exact h.congr' ((actual_normalizedPrime rh hp).mono fun X hx => (hx t).symm)

theorem actual_fixedCapture (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    FixedCapture (fun n => read n (η n) (P n)) quarterCut (3 * Real.pi * lagSeries ^ 2) :=
  fixedCapture_of_profile (actual_normalized_limit rh grh hp)

/-- The sole additional arithmetic input here is the strict minor-arc cut. -/
theorem twins_of_strict_saving (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hs : MinorSaving (fun n => read n (η n) (P n)) quarterCut T (3 * Real.pi * lagSeries ^ 2)) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ X in atTop, c ≤ twinMass X) ∧ Twins :=
  actual_mass_of_saving rh hp ht (actual_fixedCapture rh grh hp) hs

run_cmd do
  for decl in [``actual_uniform_limit, ``actual_truncated_energy, ``prime_model_error,
      ``actual_normalized_limit, ``actual_fixedCapture,
      ``twins_of_strict_saving] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
