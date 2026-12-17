import RiemannResearch.Analysis.FZResonantAbsolute
import RiemannResearch.Analysis.FZResonantSquare
import RiemannResearch.Analysis.FZPrimeScale
import Lean.Util.CollectAxioms

/-!
# Prime discrepancy constants in the actual moment bounds

Compact Orbit, discrepancy constants. Combine the two evaluated series
with the actual prime profile lower theorem. The latter is a strict lower
envelope, not convergence of empirical moments.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval

def primeFirstConstant (p a q : ℕ) :=
  ∑' j : ℕ, amplitude p q * radius p a ^ j / (Real.pi * (j : ℝ) ^ 2) * (1 - (-1) ^ j)

def primeSecondConstant (p a q : ℕ) :=
  ∑' j : ℕ, amplitude p q ^ 2 / 2 * (radius p a ^ 2) ^ j / (j : ℝ) ^ 2

theorem resonant_moments {p a q : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q) :
    moment 1 (resonant p a q) = primeFirstConstant p a q ∧
    moment 2 (resonant p a q) = primeSecondConstant p a q := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  have hK := (amp_pos hp hq).le
  constructor
  · simpa only [moment, Real.rpow_one, resonant, primeFirstConstant] using
      (bias_absolute_series hr hl hK hq).tsum_eq.symm
  · simpa only [moment, Real.rpow_two, sq_abs, resonant, primeSecondConstant] using
      (bias_square_series hr hl hK hq).tsum_eq.symm

/-- The two moment estimates and the sharp star lower bound hold beyond a single
threshold depending on all three requested strict lower constants. -/
theorem simultaneous_prime_discrepancy {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {b₁ b₂ bs : ℝ}
    (h₁ : b₁ < primeFirstConstant p a q)
    (h₂ : b₂ < Real.sqrt (primeSecondConstant p a q))
    (hs : bs < sharpConstant p a q) :
    ∀ᶠ T : ℝ in atTop,
      b₁ < moment 1 (M (scale p a q) T) ∧
      b₂ < Real.sqrt (moment 2 (M (scale p a q) T)) ∧
      bs < Real.log T * starD (scale p a q) T := by
  obtain ⟨he,hf⟩ := resonant_moments hp ha hq
  have h1 := prime_lp_lower hp ha hq hc (s := 1) le_rfl (b := b₁)
    (by simpa only [he, div_one, Real.rpow_one] using h₁)
  have h2 := prime_lp_lower hp ha hq hc (by norm_num : (1 : ℝ) ≤ 2) (b := b₂)
    (by rw [hf, ← Real.sqrt_eq_rpow]; exact h₂)
  filter_upwards [h1,h2,prime_star_lower hp ha hq hc hs] with T ht hu hv
  simpa only [div_one, Real.rpow_one, ← Real.sqrt_eq_rpow] using And.intro ht (And.intro hu hv)

open Lean in
run_cmd do
  for decl in [``resonant_moments,
               ``simultaneous_prime_discrepancy] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.FZInterval
