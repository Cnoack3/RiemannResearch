import RiemannResearch.RH.ParetoAbsoluteTransport
import RiemannResearch.Analysis.ReflectedParetoMomentBound

/-! # Real-valued rate for the optimal reflected Pareto coupling -/
noncomputable section
open Filter Zeta23
open scoped BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

private theorem shifted_radial_site (ρ : ℂ) (k : ℕ) :
    paretoWeight (k+1) * (rootAmplitude ρ (k+1) - 1)^2 =
      ReflectedPareto.radialSite ((k+1+1 : ℕ) : ℝ) |ρ.re-1/2| := by
  have hc (u : ℝ) : Real.cosh (u * |ρ.re-1/2|) = Real.cosh (u*(ρ.re-1/2)) := by
    by_cases h : 0 ≤ ρ.re-1/2
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.cosh_neg]
  unfold paretoWeight rootAmplitude ReflectedPareto.radialSite
  push_cast
  rw [hc, show (k:ℝ)+1+2 = (k:ℝ)+1+1+1 by ring]
  ring

/-- The real infinite cost is the same series as the extended nonnegative
quadratic cost, including every physical coordinate and removing only its zero first term. -/
theorem actual_root_radialCost_eq (T : ℝ) (i : Copies T) :
    radialCost (rootAmplitude i.1.1) =
      ENNReal.ofReal (ReflectedPareto.radialCost (copyDisplacement T i)) := by
  let f (n : ℕ) := ENNReal.ofReal (paretoWeight n * (rootAmplitude i.1.1 n - 1)^2)
  have hf0 : f 0 = 0 := by simp [f, rootAmplitude]
  have he := tsum_eq_zero_add' (f := f) ENNReal.summable
  rw [hf0, zero_add] at he
  change (∑' n, f n) = _
  rw [he]
  have hn (k : ℕ) : f (k+1) =
      ENNReal.ofReal (ReflectedPareto.radialSite ((k+1+1 : ℕ) : ℝ) (copyDisplacement T i)) := by
    exact congrArg ENNReal.ofReal (shifted_radial_site i.1.1 k)
  simp_rw [hn]
  apply (ENNReal.ofReal_tsum_of_nonneg _ _).symm
  · intro k
    unfold ReflectedPareto.radialSite
    positivity
  · exact ReflectedPareto.radialSite_summable_of_lt_half (abs_nonneg _) (displacement_lt_half i.1.2)

theorem actualCumulativeCost_eq_ofReal (T : ℝ) :
    actualCumulativeCost T = ENNReal.ofReal
      (∑ i : Copies T, ReflectedPareto.radialCost (copyDisplacement T i)) := by
  simp only [actualCumulativeCost, actual_root_radialCost_eq, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => ReflectedPareto.radialCost_nonneg (copyDisplacement T i))]

theorem actualCumulativeCost_ne_top (T : ℝ) : actualCumulativeCost T ≠ ⊤ := by
  rw [actualCumulativeCost_eq_ofReal]
  exact ENNReal.ofReal_ne_top

/-- Empirical quadratic Wasserstein distance. At an empty cutoff its value
is zero under the standard Lean division convention. At positive count the
infimum coupling formula identifies it with the distance between the two row laws. -/
def actualWasserstein (T : ℝ) : ℝ :=
  Real.sqrt ((actualCumulativeCost T).toReal / (Ncount 0 T : ℝ))

theorem actualWasserstein_eq (T : ℝ) :
    actualWasserstein T =
      Real.sqrt ((∑ i : Copies T, ReflectedPareto.radialCost (copyDisplacement T i)) /
        (Ncount 0 T : ℝ)) := by
  rw [actualWasserstein, actualCumulativeCost_eq_ofReal, ENNReal.toReal_ofReal
    (Finset.sum_nonneg (fun i _ => ReflectedPareto.radialCost_nonneg (copyDisplacement T i)))]

/-- A positive uniform Selberg slope and classical edge clearance give the
complete reflected empirical distance O((log T)⁻²); no GUE or RH is assumed. -/
theorem actualWasserstein_inverse_log_sq {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, actualWasserstein T ≤ K/(Real.log T)^2 := by
  simpa only [actualWasserstein_eq] using
    ReflectedPareto.eventual_sqrt_meanRadialCost_inverse_log_sq ha hκ hD hclear

/-- At a populated cutoff, count rescaling exactly removes empirical normalization. -/
theorem scaled_actualWasserstein_eq {T : ℝ} (hN : 0 < (Ncount 0 T : ℝ)) :
    Real.sqrt (Ncount 0 T : ℝ) * actualWasserstein T =
      Real.sqrt (actualCumulativeCost T).toReal := by
  rw [actualWasserstein, Real.sqrt_div ENNReal.toReal_nonneg]
  field_simp [(Real.sqrt_pos.mpr hN).ne']

/-- Count-rescaled Wasserstein distance is arbitrarily small at arbitrarily
high cutoffs exactly when every nontrivial zero lies on the critical line. -/
theorem cofinal_scaled_actualWasserstein_small_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧
      Real.sqrt (Ncount 0 T : ℝ) * actualWasserstein T < ε) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply ActualParetoTransport.cofinal_actualCumulativeCost_small_iff_RH.mp
    intro ε hε B
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp ActualZeroOrdinate.eventually_count_pos
    obtain ⟨T, hT, ht⟩ := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε) (max B B₀)
    have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hB₀ T ((le_max_right _ _).trans hT)
    rw [scaled_actualWasserstein_eq hN] at ht
    have hs : (actualCumulativeCost T).toReal < ε := by
      nlinarith only [mul_pos (sub_pos.mpr ht)
        (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (actualCumulativeCost T).toReal) (Real.sqrt_pos.mpr hε)),
        Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (actualCumulativeCost T).toReal), Real.sq_sqrt hε.le]
    refine ⟨T, (le_max_left _ _).trans hT, ?_⟩
    calc
      actualCumulativeCost T = ENNReal.ofReal (actualCumulativeCost T).toReal :=
        (ENNReal.ofReal_toReal (actualCumulativeCost_ne_top T)).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hs
  · intro hRH ε hε B
    refine ⟨B, le_rfl, ?_⟩
    simpa [actualWasserstein, ActualParetoTransport.cumulativeCost_eq_zero_of_RH hRH B] using hε

end RiemannResearch.RH.Pareto.ReflectedTransport
end
