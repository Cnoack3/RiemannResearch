import RiemannResearch.RH.ParetoPrimeFeatureLeadingDensity
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ZetaBounds
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact finite-order rates for the actual prime-period feature

The order hypothesis concerns the actual analytic quotient zeta(s)/s. Its
nonvanishing local factor and exact iterated-derivative coefficient are derived
internally. The actual prime Mellin feature then has log exponent 2*m+1, with
the same coefficient after integration over every fixed bounded measurable
window. No factorization, Taylor remainder, or limit provider is assumed.
-/
noncomputable section

namespace RiemannResearch.RH.Pareto
open Filter MeasureTheory Set
open scoped Topology BigOperators
open MellinFrequency (criticalPoint criticalPoint_ne_zero criticalPoint_ne_one)

/-- The actual zeta quotient in the exact residue Mellin identity. -/
def actualMellinZetaQuotient (s : ℂ) : ℂ := riemannZeta s / s

theorem actualMellinZetaQuotient_analyticAt (c : ℝ) :
    AnalyticAt ℂ actualMellinZetaQuotient (criticalPoint c) :=
  (analyticAt_riemannZeta (criticalPoint_ne_one c)).div analyticAt_id (criticalPoint_ne_zero c)

/-- Dividing by the nonvanishing analytic coordinate preserves the exact
zeta multiplicity at every critical-line point. -/
theorem actualMellinZetaQuotient_analyticOrderAt (c : ℝ) :
    analyticOrderAt actualMellinZetaQuotient (criticalPoint c) =
      analyticOrderAt riemannZeta (criticalPoint c) := by
  have hζ := analyticAt_riemannZeta (criticalPoint_ne_one c)
  have hu : AnalyticAt ℂ (fun s : ℂ => 1 / s) (criticalPoint c) :=
    analyticAt_const.div analyticAt_id (criticalPoint_ne_zero c)
  have ho : analyticOrderAt (fun s : ℂ => 1 / s) (criticalPoint c) = 0 :=
    hu.analyticOrderAt_eq_zero.mpr (one_div_ne_zero (criticalPoint_ne_zero c))
  have he : actualMellinZetaQuotient = riemannZeta * (fun s : ℂ => 1 / s) := by
    funext s
    simp only [actualMellinZetaQuotient, Pi.mul_apply, div_eq_mul_inv, one_mul]
  rw [he, analyticOrderAt_mul hζ hu, ho, add_zero]

private theorem analytic_factor_coefficient {f g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g z₀)
    (he : f =ᶠ[𝓝 z₀] (fun z => (z-z₀)^m * g z)) :
    g z₀ = iteratedDeriv m f z₀ / (m.factorial : ℂ) := by
  have hpoly : AnalyticAt ℂ (fun z : ℂ => (z-z₀)^m) z₀ := by fun_prop
  have hpow (k : ℕ) :
      iteratedDeriv k (fun z : ℂ => (z-z₀)^m) z₀ =
        if k = m then (m.factorial : ℂ) else 0 := by
    rw [iteratedDeriv_comp_sub_const k (fun z : ℂ => z^m) z₀]
    change iteratedDeriv k (fun z : ℂ => z^m) (z₀-z₀) = _
    rw [sub_self]
    by_cases hkm : k = m <;>
      simpa only [hkm, if_true, if_false, Nat.cast_zero] using
        (iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := k) (m := m))
  have hD : iteratedDeriv m f z₀ = (m.factorial : ℂ) * g z₀ := by
    rw [he.iteratedDeriv_eq m]
    change iteratedDeriv m ((fun z : ℂ => (z-z₀)^m) * g) z₀ = _
    rw [iteratedDeriv_mul hpoly.contDiffAt hg.contDiffAt, Finset.sum_eq_single m]
    · simp only [hpow, if_true, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, iteratedDeriv_zero]
    · intro k _ hkm
      rw [hpow, if_neg hkm, mul_zero, zero_mul]
    · intro hm
      exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [hD]
  field_simp [hm]
  <;> ring

/-- Exact analytic factorization, including its computed nonzero leading
coefficient, for the actual quotient at any specified finite order. -/
theorem actualMellinZetaQuotient_factor (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (criticalPoint c) ∧ g (criticalPoint c) ≠ 0 ∧
      g (criticalPoint c) =
        iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ) ∧
      actualMellinZetaQuotient =ᶠ[𝓝 (criticalPoint c)]
        (fun s => (s-criticalPoint c)^m * g s) := by
  obtain ⟨g, hg, hgnz, hfactor⟩ :=
    (actualMellinZetaQuotient_analyticAt c).analyticOrderAt_eq_natCast.mp hm
  have he : actualMellinZetaQuotient =ᶠ[𝓝 (criticalPoint c)]
      (fun s => (s-criticalPoint c)^m * g s) := by
    filter_upwards [hfactor] with s hs
    simpa only [smul_eq_mul] using hs
  exact ⟨g, hg, hgnz, analytic_factor_coefficient hg he, he⟩

theorem actualMellinZetaQuotient_leadingCoefficient_ne_zero (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m) :
    iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ) ≠ 0 := by
  obtain ⟨g, _, hgnz, hcoef, _⟩ := actualMellinZetaQuotient_factor c m hm
  rwa [← hcoef]

private theorem criticalPoint_shift_norm (c h : ℝ) :
    ‖criticalPoint (c+h) - criticalPoint c‖ = |h| := by
  have he : criticalPoint (c+h) - criticalPoint c = (h : ℂ) * Complex.I := by
    simp only [MellinFrequency.criticalPoint, Complex.ofReal_add]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private theorem order_power (L : ℝ) (m : ℕ) :
    L^(2*m+1) = (L^m)^2 * L := by
  rw [show 2*m+1 = m*2+1 by omega, pow_succ, pow_mul]

private theorem even_power_product (a x : ℝ) (m : ℕ) :
    ((a*x)^m)^2 = a^(2*m) * x^(2*m) := by
  rw [← pow_mul, Nat.mul_comm m 2, mul_pow]

private theorem physicalNormalizationConstant_pos :
    0 < Real.log (2*Real.pi) - Real.eulerMascheroniConstant := by
  have h := (actualPrimeGenerator_scaled_norm_bounds 1 (by decide)).1
  norm_num only [Nat.cast_one, div_one, one_mul] at h
  linarith only [h, sq_nonneg ‖actualPrimeGenerator 1‖]

/-- The actual quotient scaling follows from its internally derived analytic
factor. This includes m = 0 and the unfolded origin without a punctured limit. -/
theorem actualMellinZetaQuotient_order_scaled_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m) (x : ℝ) :
    Tendsto (fun j => (Real.log (P j : ℝ) : ℂ)^m * actualMellinZetaQuotient
      (criticalPoint (c + 2*Real.pi*x / Real.log (P j : ℝ)))) atTop
      (𝓝 ((((2*Real.pi*x : ℝ) : ℂ) * Complex.I)^m *
        (iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)))) := by
  obtain ⟨g, hg, _, hcoef, hfactor⟩ := actualMellinZetaQuotient_factor c m hm
  let L (j : ℕ) := Real.log (P j : ℝ)
  let s (j : ℕ) := criticalPoint (c + 2*Real.pi*x / L j)
  let α : ℂ := ((2*Real.pi*x : ℝ) : ℂ) * Complex.I
  have hL (j : ℕ) : 0 < L j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  have hr : Tendsto (fun j => 2*Real.pi*x / L j) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  have ht : Tendsto (fun j => c + 2*Real.pi*x / L j) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add hr
  have hc : Continuous criticalPoint := by unfold MellinFrequency.criticalPoint; fun_prop
  have hs : Tendsto s atTop (𝓝 (criticalPoint c)) := (hc.tendsto c).comp ht
  have hgLimit : Tendsto (fun j => g (s j)) atTop (𝓝 (g (criticalPoint c))) :=
    hg.continuousAt.tendsto.comp hs
  have h := (tendsto_const_nhds (x := α^m)).mul hgLimit
  rw [hcoef] at h
  apply h.congr'
  filter_upwards [hs.eventually hfactor] with j hj
  change α^m * g (s j) = (L j : ℂ)^m * actualMellinZetaQuotient (s j)
  rw [hj]
  have hd : s j - criticalPoint c = α / (L j : ℂ) := by
    dsimp only [s, α, MellinFrequency.criticalPoint]
    push_cast
    ring
  rw [hd, div_pow]
  field_simp [Complex.ofReal_ne_zero.mpr (hL j).ne']
  <;> ring

/-- Exact finite-order density rate of the actual physically normalized
prime-period Mellin feature. -/
theorem actualPrimeUnfoldedFeature_finite_order_density_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m) (x : ℝ) :
    Tendsto (fun j => Real.log (P j : ℝ)^(2*m+1) * ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 (((2*Real.pi)^(2*m) *
        ‖iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)‖^2 /
        (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)) * x^(2*m))) := by
  let C := Real.log (2*Real.pi) - Real.eulerMascheroniConstant
  let t (j : ℕ) := c + 2*Real.pi*x / Real.log (P j : ℝ)
  let s (j : ℕ) := criticalPoint (t j)
  let D := iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)
  have hC : 0 < C := physicalNormalizationConstant_pos
  have hE : Tendsto (fun j => (Real.log (P j : ℝ)^m)^2 * ‖riemannZeta (s j) / s j‖^2)
      atTop (𝓝 (((2*Real.pi*x)^m)^2 * ‖D‖^2)) := by
    have h := (actualMellinZetaQuotient_order_scaled_tendsto P hP hp c m hm x).norm.pow 2
    have he : ‖((((2*Real.pi*x : ℝ) : ℂ) * Complex.I)^m) * D‖^2 =
        ((2*Real.pi*x)^m)^2 * ‖D‖^2 := by
      rw [norm_mul, mul_pow, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one, ← abs_pow, sq_abs]
    change Tendsto _ _ (𝓝 (‖((((2*Real.pi*x : ℝ) : ℂ) * Complex.I)^m) * D‖^2)) at h
    rw [he] at h
    apply h.congr' (Eventually.of_forall fun j => ?_)
    change ‖(Real.log (P j : ℝ) : ℂ)^m * (riemannZeta (s j) / s j)‖^2 =
      (Real.log (P j : ℝ)^m)^2 * ‖riemannZeta (s j) / s j‖^2
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by exact_mod_cast (hp j).one_lt))]
  have hn : Tendsto (fun j => (P j : ℝ) * ‖actualPrimeGenerator (P j)‖^2) atTop (𝓝 C) :=
    actualPrimeGenerator_scaled_norm_tendsto.comp hP
  have hsym := prime_scaled_mellin_symbol_tendsto P hP (fun j => (hp j).pos) t
  change Tendsto _ _ (𝓝 (((2*Real.pi)^(2*m) * ‖D‖^2 / C) * x^(2*m)))
  rw [show ((2*Real.pi)^(2*m) * ‖D‖^2 / C) * x^(2*m) =
      (1/C) * (((2*Real.pi*x)^m)^2 * ‖D‖^2) by rw [even_power_product]; ring]
  apply ((hsym.div hn hC.ne').mul hE).congr' (Eventually.of_forall fun j => ?_)
  change (((P j : ℝ) * ‖1/(P j : ℂ) - (P j : ℂ)^(-s j)‖^2) /
      ((P j : ℝ) * ‖actualPrimeGenerator (P j)‖^2)) *
      ((Real.log (P j : ℝ)^m)^2 * ‖riemannZeta (s j) / s j‖^2) = _
  rw [actualPrimeUnfoldedFeature_norm_sq_eq (hp j) c x]
  change _ = Real.log (P j : ℝ)^(2*m+1) *
    ((‖1/(P j : ℂ) - (P j : ℂ)^(-s j)‖^2 / ‖actualPrimeGenerator (P j)‖^2) *
      ‖riemannZeta (s j) / s j‖^2 / Real.log (P j : ℝ))
  have hpR : (P j : ℝ) ≠ 0 := by exact_mod_cast (hp j).pos.ne'
  have hL : 0 < Real.log (P j : ℝ) := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hG : ‖actualPrimeGenerator (P j)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (actualPrimeGenerator_ne_zero (hp j))
  rw [mul_div_mul_left _ _ hpR, order_power]
  field_simp [hL.ne', hG]
  <;> ring

/-- The exact finite-order coefficient integrated over an arbitrary fixed
bounded measurable window. The dominating bound is constructed from the
internally derived analytic factor and the actual Mellin feature estimate. -/
theorem actualPrimeUnfoldedFeature_finite_order_set_trace_tendsto (P : ℕ → ℕ)
    (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime) (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m)
    {W : Set ℝ} (hW : MeasurableSet W) {a b : ℝ} (hsub : W ⊆ Icc a b) :
    Tendsto (fun j => Real.log (P j : ℝ)^(2*m+1) * ∫ x in W, ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 (((2*Real.pi)^(2*m) *
        ‖iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)‖^2 /
        (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)) * ∫ x in W, x^(2*m))) := by
  let A := (2*Real.pi)^(2*m) *
    ‖iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)‖^2 /
    (Real.log (2*Real.pi) - Real.eulerMascheroniConstant)
  let L (j : ℕ) := Real.log (P j : ℝ)
  let R := |a| + |b| + 1
  have hL (j : ℕ) : 0 < L j := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hxR {x : ℝ} (hx : x ∈ W) : |x| ≤ R := by
    obtain ⟨hxa, hxb⟩ := hsub hx
    apply abs_le.mpr
    constructor
    · dsimp only [R]
      linarith only [hxa, neg_abs_le a, abs_nonneg b]
    · dsimp only [R]
      linarith only [hxb, le_abs_self b, abs_nonneg a]
  obtain ⟨g, hg, _, _, hfactor⟩ := actualMellinZetaQuotient_factor c m hm
  let B := ‖g (criticalPoint c)‖ + 1
  have hgb : ∀ᶠ s in 𝓝 (criticalPoint c), ‖g s‖ < B :=
    hg.continuousAt.norm.tendsto.eventually (Iio_mem_nhds (by dsimp only [B]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfactor.and hgb)
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  have hshift : Tendsto (fun j => 2*Real.pi*R / L j) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  have hsmall : ∀ᶠ j in atTop, 2*Real.pi*R / L j < δ :=
    hshift.eventually (Iio_mem_nhds hδ)
  let M := 16 * ((2*Real.pi*R)^m * B)^2
  have hdom : ∀ᶠ j in atTop, ∀ x ∈ W,
      L j^(2*m+1) * ‖actualPrimeUnfoldedFeature (P j) c x‖^2 ≤ M := by
    filter_upwards [hsmall] with j hj
    intro x hx
    let s := criticalPoint (c + 2*Real.pi*x / L j)
    have hd : ‖s - criticalPoint c‖ ≤ 2*Real.pi*R / L j := by
      change ‖criticalPoint (c + 2*Real.pi*x / L j) - criticalPoint c‖ ≤ _
      rw [criticalPoint_shift_norm, abs_div, abs_mul,
        abs_of_pos (show 0 < 2*Real.pi by positivity), abs_of_pos (hL j)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hxR hx) (by positivity)) (hL j).le
    have hmem : s ∈ Metric.ball (criticalPoint c) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hd.trans_lt hj
    obtain ⟨hfactor_s, hbound_s⟩ := hball hmem
    have hscaled_dist : L j * ‖s-criticalPoint c‖ ≤ 2*Real.pi*R := by
      calc
        _ ≤ L j * (2*Real.pi*R / L j) := mul_le_mul_of_nonneg_left hd (hL j).le
        _ = _ := by field_simp [(hL j).ne']
    have hpowers : (L j * ‖s-criticalPoint c‖)^m ≤ (2*Real.pi*R)^m :=
      pow_le_pow_left₀ (mul_nonneg (hL j).le (norm_nonneg _)) hscaled_dist m
    have hscaled : L j^m * ‖actualMellinZetaQuotient s‖ ≤ (2*Real.pi*R)^m * B := by
      calc
        _ = L j^m * (‖s-criticalPoint c‖^m * ‖g s‖) := by
          rw [hfactor_s, norm_mul, norm_pow]
        _ = (L j * ‖s-criticalPoint c‖)^m * ‖g s‖ := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul hpowers hbound_s.le (norm_nonneg _) (pow_nonneg (by positivity) m)
    have hsq : (L j^m * ‖actualMellinZetaQuotient s‖)^2 ≤ ((2*Real.pi*R)^m * B)^2 :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (hL j).le m) (norm_nonneg _)) hscaled 2
    have hf := actualPrimeUnfoldedFeature_norm_sq_le_mellin (hp j) c x
    change ‖actualPrimeUnfoldedFeature (P j) c x‖^2 ≤
      16 * ‖actualMellinZetaQuotient s‖^2 / L j at hf
    calc
      _ ≤ L j^(2*m+1) * (16 * ‖actualMellinZetaQuotient s‖^2 / L j) :=
        mul_le_mul_of_nonneg_left hf (pow_nonneg (hL j).le (2*m+1))
      _ = 16 * (L j^m * ‖actualMellinZetaQuotient s‖)^2 := by
        rw [order_power]
        field_simp [(hL j).ne']
        <;> ring
      _ ≤ M := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hfin : volume W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  have h : Tendsto (fun j => ∫ x in W, L j^(2*m+1) * ‖actualPrimeUnfoldedFeature (P j) c x‖^2)
      atTop (𝓝 (∫ x in W, A*x^(2*m))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => M)
    · exact Eventually.of_forall fun j =>
        ((actualPrimeUnfoldedFeature_integrable (hp j) c).integrableOn.const_mul
          (L j^(2*m+1))).aestronglyMeasurable
    · filter_upwards [hdom] with j hj
      filter_upwards [ae_restrict_mem hW] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg (hL j).le (2*m+1)) (sq_nonneg _))]
      exact hj x hx
    · exact integrableOn_const hfin
    · exact ae_of_all _ fun x =>
        actualPrimeUnfoldedFeature_finite_order_density_tendsto P hP hp c m hm x
  simpa only [integral_const_mul, A, L] using h

end RiemannResearch.RH.Pareto
