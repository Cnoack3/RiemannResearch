import RiemannResearch.Analysis.FMZDirectionalShells
import RiemannResearch.Analysis.FMZDyadicPrimeLaw

/-!
# First correction to the critical dyadic phase tail

The shell limit in section 2 of the user-provided FMZ Sobolev endpoint note
admits an explicit first correction. If `n = j + 1` and
`A j = n * 2^n * tailMass j`, then `n * (2 - A j) → 2`.
Consequently the logarithmically scaled phase tail has correction
`2 * c * log c / n`; at `c = 1` this first correction vanishes.

Source: user-provided shell construction, with the geometric first moment
used here to strengthen its stated error estimate.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.FMZDyadicShells

/-- Exact first-order defect of the normalized dyadic shell mass. -/
theorem normalized_tail_defect_eq (j : ℕ) :
    ((j : ℝ) + 1) * (2 - ((j : ℝ) + 1) * 2^(j+1) * tailMass j) =
      ∑' h : ℕ, (h : ℝ) * (1 / 2 : ℝ)^h *
        (((j : ℝ) + 1) / ((j : ℝ) + 1 + h)) := by
  let r : ℝ := 1 / 2
  let n : ℝ := (j : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 ≤ r := by norm_num [r]
  have hg : HasSum (fun h : ℕ => r^h) 2 := by
    convert (hasSum_geometric_of_lt_one hr (by norm_num [r])) using 1 <;>
      norm_num [r]
  let f := fun h : ℕ => r^h * (n / (n + h))
  have fp (h : ℕ) : 0 ≤ f h :=
    mul_nonneg (pow_nonneg hr _) (div_nonneg hn.le (by positivity))
  have fl (h : ℕ) : f h ≤ r^h := by
    have hh : n / (n + h) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (pow_nonneg hr h)
  have hf : Summable f := hg.summable.of_norm_bounded fun h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fp h)]
    exact fl h
  rw [normalized_tail_eq]
  change n * (2 - ∑' h, f h) = ∑' h : ℕ, (h : ℝ) * r^h * (n / (n + h))
  rw [← hg.tsum_eq, ← hg.summable.tsum_sub hf, ← tsum_mul_left]
  apply tsum_congr
  intro h
  have hd : n + h ≠ 0 := by positivity
  dsimp [f]
  field_simp
  ring

/-- The earlier error bound `2/(j+1)` has the exact leading constant two. -/
theorem normalized_tail_first_correction :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (2 - ((j : ℝ) + 1) * 2^(j+1) * tailMass j)) atTop (𝓝 2) := by
  let g := fun h : ℕ => (h : ℝ) * (1 / 2 : ℝ)^h
  have hg : HasSum g 2 := by
    have hh := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hc : (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))^2 = 2 := by norm_num
    rw [hc] at hh
    exact hh
  let f := fun (j h : ℕ) => g h *
    (((j : ℝ) + 1) / ((j : ℝ) + 1 + h))
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp (h : ℕ) : Tendsto (fun j => f j h) atTop (𝓝 (g h)) := by
    have hh : Tendsto (fun j : ℕ => (h : ℝ) / ((j : ℝ) + 1 + h))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hj)
    have hh' : Tendsto (fun j : ℕ => 1 - (h : ℝ) / ((j : ℝ) + 1 + h))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    convert hh'.const_mul (g h) using 1
    · funext j
      dsimp [f]
      have hd : (j : ℝ) + 1 + h ≠ 0 := by positivity
      field_simp
      ring
    · simp
  have hb : ∀ᶠ j : ℕ in atTop, ∀ h, ‖f j h‖ ≤ g h := by
    apply Eventually.of_forall
    intro j h
    have hh : ((j : ℝ) + 1) / ((j : ℝ) + 1 + h) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      simp
    change |g h * (((j : ℝ) + 1) / ((j : ℝ) + 1 + h))| ≤ g h
    rw [abs_of_nonneg (by dsimp [g]; positivity)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh
      (show 0 ≤ g h by dsimp [g]; positivity)
  simp_rw [normalized_tail_defect_eq]
  simpa only [hg.tsum_eq] using
    (tendsto_tsum_of_dominated_convergence hg.summable hp hb)

/-- The first correction to the nonzero logarithmic tail limit is explicit.
In particular, the first correction cancels at the scale `c = 1`. -/
theorem logarithmic_tail_first_correction {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (c * 2^(j+1) * Real.log (2*c*2^(j+1)) * tailMass j -
        2*c*Real.log 2)) atTop (𝓝 (2*c*Real.log c)) := by
  convert (normalized_tail_tendsto.const_mul (c * Real.log (2*c))).sub
    (normalized_tail_first_correction.const_mul (c * Real.log 2)) using 1
  · funext j
    rw [Real.log_mul (by positivity : 2*c ≠ 0)
      (by positivity : (2 : ℝ)^(j+1) ≠ 0), Real.log_pow]
    push_cast
    ring
  · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hc.ne']
    ring

open RiemannResearch.Fourier

/-- The refinement holds for the actual one-dimensional lattice test. -/
theorem dyadicTest_logarithmic_first_correction {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (c * 2^(j+1) * Real.log (2*c*2^(j+1)) *
        modeTail dyadicTest (fun k => c*‖k‖) (c*2^(j+1)) -
          2*c*Real.log 2)) atTop (𝓝 (2*c*Real.log c)) := by
  simpa only [dyadicTest_tail hc] using logarithmic_tail_first_correction hc

/-- Symmetrizing the test preserves the correction as well as the tail. -/
theorem dyadicRealTest_logarithmic_first_correction {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (c * 2^(j+1) * Real.log (2*c*2^(j+1)) *
        modeTail dyadicRealTest (fun k => c*‖k‖) (c*2^(j+1)) -
          2*c*Real.log 2)) atTop (𝓝 (2*c*Real.log c)) := by
  simpa only [dyadicRealTest_phaseTail] using dyadicTest_logarithmic_first_correction hc

end RiemannResearch.Analysis.FMZDyadicShells

namespace RiemannResearch.Analysis.FMZDirectionalShells
open RiemannResearch.Fourier FMZDyadicShells

/-- The full-dimensional construction has the same exact first correction. -/
theorem every_direction_logarithmic_first_correction {d : ℕ} {α : Fin d → ℝ}
    (ha : α ≠ 0) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (frequencyScale α * 2^(j+1) * Real.log (2*frequencyScale α*2^(j+1)) *
        modeTail (test α (fun n => n+1)) (frequency α)
          (frequencyScale α*2^(j+1)) - 2*frequencyScale α*Real.log 2))
      atTop (𝓝 (2*frequencyScale α*Real.log (frequencyScale α))) := by
  simpa only [full_tail ha] using
    logarithmic_tail_first_correction (frequencyScale_pos ha)

/-- info: 'RiemannResearch.Analysis.FMZDirectionalShells.every_direction_logarithmic_first_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms every_direction_logarithmic_first_correction

end RiemannResearch.Analysis.FMZDirectionalShells
