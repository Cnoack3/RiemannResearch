import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.MellinPrimeResolvent
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A linear Fourier test on the actual zeta ordinates

Apply FMZFixedRationalSynthesis at integers. The finite prefix includes
the central label and its shifted site. The observation height tends to
infinity only after the label has been fixed. Multiplicity is retained.
-/

namespace RiemannResearch.Analysis.MellinPrimeResolvent
noncomputable section
open Filter Finset ActualZeroOrdinate
open scoped Topology

def zeroCoeff (T : ℝ) (m : ℕ) : ℝ :=
  if 1 < m then -(2 * Real.pi * Real.sqrt m) *
    (ordinateSum T (Real.log m) / (T : ℂ)).re / Real.log m else 0

theorem zeroCoeff_limit (m : ℕ) :
    Tendsto (fun T => zeroCoeff T m) atTop (𝓝 (coeff m)) := by
  by_cases hm : 1 < m
  · have h := tendsto_rational_ordinate_div_vonMangoldt (n := m) (m := 1) le_rfl hm
    simp only [Nat.cast_one, div_one, one_dvd, if_true, Nat.div_one] at h
    have hr := (Complex.continuous_re.tendsto _).comp h
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hh := (hr.const_mul (-(2 * Real.pi * Real.sqrt m))).div_const (Real.log m)
    simp only [Function.comp_def, Complex.neg_re, Complex.ofReal_re, neg_mul_neg,
      mul_div_cancel₀ _ (by positivity : 2 * Real.pi * Real.sqrt m ≠ 0)] at hh
    simpa only [zeroCoeff, if_pos hm, coeff] using hh
  · have hz : coeff m = 0 := by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [coeff]
    simp only [zeroCoeff, if_neg hm, hz]
    exact tendsto_const_nhds

def zeroMass (T : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else zeroCoeff T m + zeroCoeff T (m + 2)

theorem zeroMass_limit (m : ℕ) :
    Tendsto (fun T => zeroMass T m) atTop (𝓝 (mass m)) := by
  by_cases hm : m = 0
  · simp only [zeroMass, mass, if_pos hm]
    exact tendsto_const_nhds
  simp only [zeroMass, mass, if_neg hm]
  exact (zeroCoeff_limit m).add (zeroCoeff_limit (m + 2))

def zeroTest (n : ℕ) (T : ℝ) : ℝ :=
  ∑ m ∈ range (2 * n + 1), zeroMass T m /
    (64 * ((m : ℝ) - n) ^ 2 + ((m : ℝ) / n) ^ 2)

theorem zeroTest_limit (n : ℕ) :
    Tendsto (zeroTest n) atTop (𝓝 (∑ m ∈ range (2 * n + 1), term n m)) := by
  unfold zeroTest term
  apply tendsto_finsetSum
  intro m _
  exact (zeroMass_limit m).div_const _

theorem zeroTest_separation {n : ℕ} (hn : 1 < n) :
    ∀ᶠ T in atTop, (n.Prime ∧ (n + 2).Prime → 15 / 8 < zeroTest n T) ∧
      (¬ (n.Prime ∧ (n + 2).Prime) → zeroTest n T < 27 / 16) := by
  by_cases hp : n.Prime ∧ (n + 2).Prime
  · have h₁ : term n n ≤ ∑ m ∈ range (2 * n + 1), term n m :=
      single_le_sum (fun i _ => term_nonneg n i) (mem_range.mpr (by omega))
    rw [term_diag hn, (mass_dichotomy hn).1 hp] at h₁
    have h₂ : 15 / 8 < ∑ m ∈ range (2 * n + 1), term n m := by linarith
    filter_upwards [(zeroTest_limit n).eventually (lt_mem_nhds h₂)] with T hT
    exact ⟨fun _ => hT, fun h => False.elim (h hp)⟩
  · have h₁ := total_bound hn (2 * n + 1)
    have h₂ : (∑ m ∈ range (2 * n + 1), term n m) < 27 / 16 := by
      linarith only [h₁, (mass_dichotomy hn).2 hp]
    filter_upwards [(zeroTest_limit n).eventually (gt_mem_nhds h₂)] with T hT
    exact ⟨fun h => False.elim (hp h), fun _ => hT⟩

theorem zeroTest_iff {n : ℕ} (hn : 1 < n) :
    (∀ᶠ T in atTop, 7 / 4 < zeroTest n T) ↔ n.Prime ∧ (n + 2).Prime := by
  constructor
  · intro h
    obtain ⟨T,hT,hsep⟩ := (h.and (zeroTest_separation hn)).exists
    by_contra hp
    linarith only [hT, hsep.2 hp]
  · intro hp
    filter_upwards [zeroTest_separation hn] with T hsep
    linarith only [hsep.1 hp]

end
end RiemannResearch.Analysis.MellinPrimeResolvent

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinPrimeResolvent.zeroCoeff_limit,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.zeroMass_limit,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.zeroTest_limit,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.zeroTest_separation,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.zeroTest_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
