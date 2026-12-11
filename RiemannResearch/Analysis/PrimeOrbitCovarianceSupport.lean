import RiemannResearch.Analysis.PrimeOrbitCovarianceTraceRate

/-! # Exact vanishing criterion for the logarithmic covariance response -/
noncomputable section
open Filter Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus HilbertNuclear CompactGaugeOrbitLaw
open SquareSummableSynthesis PrimeTorusHaar PoissonHaar

/-- The logarithmic response vanishes exactly when each prime has at most one
nonzero exponent coefficient. This assertion holds for every square-summable profile. -/
theorem responseOperator_eq_zero_iff (h : HilbertSpace) :
    responseOperator h = 0 ↔ ∀ (p : Nat.Primes) (k l : ℕ), k ≠ l → h (p,k) = 0 ∨ h (p,l) = 0 := by
  constructor
  · intro he p k l hkl
    have he' := responseOperator_entry h (p,k) (p,l)
    rw [he] at he'
    have hz : (h (p,k) * star (h (p,l))) * blockResponse p p k l = 0 := he'.symm
    have hp : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.property.pos
    have hlog : Real.log (p:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
    have hr : primeRadius p ≠ 0 := by unfold primeRadius; positivity
    have hd : (k:ℤ)-l ≠ 0 := by omega
    have hn : blockResponse p p k l ≠ 0 := by
      simp only [blockResponse,if_pos rfl,centeredPoissonMultiplier,if_neg hd]
      apply mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlog))
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)
    simpa only [mul_eq_zero,star_eq_zero] using (mul_eq_zero.mp hz).resolve_right hn
  · intro hs
    apply ext_single
    rintro ⟨q,l⟩
    ext ⟨p,k⟩
    rw [responseOperator_entry]
    change h (p,k) * star (h (q,l)) * blockResponse p q k l = 0
    by_cases hp : p=q
    · subst q
      by_cases he : k=l
      · simp [blockResponse,centeredPoissonMultiplier,he]
      · rcases hs p k l he with h₁ | h₂ <;> simp [*]
    · simp [blockResponse,hp]

/-- In the trace-norm convergence class, an error of smaller order than
`1/log T` is equivalent to having at most one active exponent at each prime. -/
theorem logarithmic_trace_error_vanishes_iff (h : HilbertSpace) (hW : Summable (nuclearEntryWeight h)) :
    Tendsto (fun T : ℝ => traceNorm ((Real.log T:ℂ) •
      (covariance h (empiricalProbability T) - covariance h primeHaar))) atTop (𝓝 0) ↔
      ∀ (p : Nat.Primes) (k l : ℕ), k ≠ l → h (p,k) = 0 ∨ h (p,l) = 0 := by
  rw [← responseOperator_eq_zero_iff]
  let F := fun T : ℝ => (Real.log T:ℂ) • (covariance h (empiricalProbability T) - covariance h primeHaar)
  let R := responseOperator h
  have hdiff : Tendsto (fun T => traceNorm (F T - R)) atTop (𝓝 0) := log_covariance_tendsto_traceNorm h hW
  constructor
  · intro hh
    change Tendsto (fun T => traceNorm (F T)) atTop (𝓝 0) at hh
    have hlim := hdiff.add hh
    rw [add_zero] at hlim
    have hb : traceNorm R ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun T => by
      calc traceNorm R = traceNorm (R-F T+F T) := by rw [sub_add_cancel]
           _ ≤ traceNorm (R-F T) + traceNorm (F T) := traceNorm_add_le _ _
           _ = _ := by rw [traceNorm_sub_comm])
    have hn := (opNorm_le_traceNorm R).trans hb
    have hn' : ‖R‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hn bot_le)
    exact norm_eq_zero.mp (le_antisymm hn' (norm_nonneg _))
  · intro he
    simpa only [R,he,sub_zero] using hdiff

end RiemannResearch.Analysis.PrimeOrbitCovariance
