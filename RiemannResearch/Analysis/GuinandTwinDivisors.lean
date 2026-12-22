import RiemannResearch.Analysis.GuinandTwinEstimate
import RiemannResearch.Analysis.GuinandTwinBand
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.CalibratedMultiplicity
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The signed large-divisor term in the localized twin test

Source: the mixed lower bound in GuinandTwinBand.pdf, equation (3).
We center the divisor logarithm at half of log m. This gives continuous
weights at the moving square-root cutoff. The prime rows omit proper
prime powers but impose no primality test on the partner among valid sites.
-/

noncomputable section
open Filter
open scoped Topology ContDiff ArithmeticFunction ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.GuinandTwinBand
open CalibratedTwins

def small (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * max (Real.log m / 2 - Real.log d) 0

def large (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * max (Real.log d - Real.log m / 2) 0

open ArithmeticFunction in
theorem midpoint {m : ℕ} (hm : 1 < m) : small m - large m = Λ m := by
  have hz : (∑ d ∈ m.divisors, (μ d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [hm.ne']
  have h (d : ℕ) :
      (μ d : ℝ) * max (Real.log m / 2 - Real.log d) 0 -
      (μ d : ℝ) * max (Real.log d - Real.log m / 2) 0 =
      (μ d : ℝ) * (Real.log m / 2) - (μ d : ℝ) * log d := by
    rw [log_apply]
    rcases le_total (Real.log m / 2) (Real.log d) with hd | hd
    · rw [max_eq_right (by linarith : Real.log m / 2 - Real.log d ≤ 0),
        max_eq_left (by linarith : 0 ≤ Real.log d - Real.log m / 2)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ Real.log m / 2 - Real.log d),
        max_eq_right (by linarith : Real.log d - Real.log m / 2 ≤ 0)]
      ring
  rw [small, large, ← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sum_moebius_mul_log_eq]
  ring

open scoped Classical in
def starts (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter (fun n => n.Prime ∧ Valid (n+2))

def blockSum (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ starts X, f (n+2) / Real.log (n+2 : ℕ)

theorem valid_count (X : ℕ) : count (starts X) = count (sites X) := by
  classical
  unfold count
  congr 1
  ext n
  simp only [starts, sites, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,_⟩, hp,hq⟩
    exact ⟨⟨⟨hl,hu⟩,prime_site hl hp,prime_site (by omega) hq⟩,hp,hq⟩
  · rintro ⟨⟨⟨hl,hu⟩,_,hs⟩,hp,hq⟩
    exact ⟨⟨⟨hl,hu⟩,hp,site_valid hs (by omega)⟩,hp,hq⟩

theorem signed_divisors (X : ℕ) :
    blockSum X small - blockSum X large = (count (sites X) : ℝ) := by
  classical
  rw [← valid_count, ← score_exact, score, blockSum, blockSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hp,hv⟩ := (Finset.mem_filter.mp hn).2
  have hi : indicator n = 1 := if_pos hp
  rw [← sub_div, midpoint hv.1, hi, one_mul, ← jump_indicator hv, CalibratedMultiplicity.psi_jump]

theorem first_plus_large (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    Tendsto (fun X : ℕ => |first φ X + blockSum X large - blockSum X small|)
      atTop (𝓝 0) := by
  apply (first_error_zero rh hf hs h0).congr'
  filter_upwards with X
  rw [← signed_divisors]
  congr 1
  ring

/-- The remaining strict comparison is purely arithmetic. -/
theorem first_iff_divisors (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop, 1 / 2 < first φ X ↔ blockSum X large < blockSum X small := by
  filter_upwards [first_window_iff rh hf hs h0] with X h
  rw [h]
  conv_rhs => rw [← sub_pos, signed_divisors, Nat.cast_pos]

end RiemannResearch.Analysis.GuinandTwinBand
