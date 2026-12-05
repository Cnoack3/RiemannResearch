import RiemannResearch.Analysis.ReflectedPrimeRowContour
import RiemannResearch.Analysis.ReflectedRowTraceGrowth

/-!
# A diagonal table of signed prime-row estimates

At level K use 2^K prime rows and query the K+1 height prefixes 2^k with
k ≤ K. Subtract the zero-frequency signed contour from each row. The
finite table contains no height-dependent constants. A nonpositive table
at arbitrarily large levels is equivalent to RH. Even a fixed additive
allowance is sufficient. The forward implication fixes a height first and
uses the corresponding column in every later table. No uniform threshold
for simultaneous phase alignment over growing prefixes is required.

The contour is the right-regularized signed Landau rectangle. The index
set is finite, while evaluating an entry still uses the complete contour.
The final theorem permits replacement of a residual by any reading with
uniform error at most one eventually. Proving the table inequalities for
the actual arithmetic readings remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ZeroOrdinate ActualZeroOrdinate PrimeCountingWindow

/-- Row contour in excess of the zero-frequency contour at the same height. -/
def signedRowResidual (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  reflectedPrimeRowContour 1 H n j - primePrefix 1 H

theorem signedRowResidual_eq (H : ℝ) (n : ℕ) (j : Fin n) :
    signedRowResidual H n j = reflectedPrimeRowTrace H n j - (Ncount 0 H : ℝ) := by
  rw [signedRowResidual, reflectedPrimeRowContour_eq_trace (by norm_num : (0:ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty, primePrefix_eq_count (by norm_num : (0:ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty]

theorem signedRowResidual_nonpos_of_RH (h : RiemannHypothesis) (H : ℝ) (n : ℕ) (j : Fin n) :
    signedRowResidual H n j ≤ 0 := by
  rw [signedRowResidual_eq, sub_nonpos]
  exact reflectedPrimeRowTrace_le_count h H j

theorem rowLevel_lt_two_pow (k : ℕ) : k < 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem exists_dyadic_row_height (H : ℝ) : ∃ k : ℕ, H ≤ (2:ℝ)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt H
  have hh : (k:ℝ) < (2:ℝ)^k := by exact_mod_cast rowLevel_lt_two_pow k
  exact ⟨k,(hk.trans hh).le⟩

/-- Each test only uses the finite table at its requested level. -/
def DyadicRowTable (f : ℝ → (n : ℕ) → Fin n → ℝ) (B : ℝ) (K : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ K → ∀ j : Fin (2^K), f ((2:ℝ)^k) (2^K) j ≤ B

def CofinalDyadicRowTable (f : ℝ → (n : ℕ) → Fin n → ℝ) (B : ℝ) : Prop :=
  ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ DyadicRowTable f B K

/-- A uniform upper bound on the dyadic heights detects every actual zero. -/
theorem RH_of_critical_dyadic_row_heights
    (h : ∀ k : ℕ, ∀ ρ ∈ ActualZeroOrdinate.cutoff ((2:ℝ)^k), ρ.re = 1/2) :
    RiemannHypothesis := by
  have hc : (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  apply hc.mp
  intro H ρ hρ
  obtain ⟨k,hk⟩ := exists_dyadic_row_height H
  obtain ⟨hz,hp,hh⟩ := ActualZeroOrdinate.mem_cutoff.mp hρ
  exact h k ρ (ActualZeroOrdinate.mem_cutoff.mpr ⟨hz,hp,hh.trans hk⟩)

theorem RH_of_cofinalDyadicRowTable {B : ℝ}
    (h : CofinalDyadicRowTable signedRowResidual B) : RiemannHypothesis := by
  apply RH_of_critical_dyadic_row_heights
  intro k
  apply (fixedReflectedRowTraceBound_iff_critical ((2:ℝ)^k)).mp
  refine ⟨B+(Ncount 0 ((2:ℝ)^k):ℝ), ?_⟩
  intro N
  obtain ⟨K,hK,hcert⟩ := h (max k N)
  have hk : k ≤ K := (le_max_left _ _).trans hK
  have hn : N ≤ 2^K := ((le_max_right _ _).trans hK).trans (rowLevel_lt_two_pow K).le
  refine ⟨2^K,hn,?_⟩
  intro j
  have hu := hcert k hk j
  rw [signedRowResidual_eq] at hu
  exact (sub_le_iff_le_add).mp hu

/-- The dyadic table requires only a one-sided comparison of signed contours. -/
theorem cofinalDyadicRowTable_iff_RH {B : ℝ} (hB : 0 ≤ B) :
    CofinalDyadicRowTable signedRowResidual B ↔ RiemannHypothesis := by
  refine ⟨RH_of_cofinalDyadicRowTable, ?_⟩
  intro h L
  exact ⟨L,le_rfl,fun k _ j => (signedRowResidual_nonpos_of_RH h _ _ j).trans hB⟩

theorem cofinalDyadicContourComparison_iff_RH :
    CofinalDyadicRowTable signedRowResidual 0 ↔ RiemannHypothesis :=
  cofinalDyadicRowTable_iff_RH le_rfl

/-- Uniform bounded perturbations of a table preserve its boundedness
criterion. The numerical allowance can be fixed to the error bound. -/
theorem cofinalDyadicRowTable_approx_iff_RH (f : ℝ → (n : ℕ) → Fin n → ℝ) (E : ℝ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, ∀ j : Fin n, |f H n j - signedRowResidual H n j| ≤ E) :
    CofinalDyadicRowTable f E ↔ RiemannHypothesis := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  constructor
  · intro h
    apply RH_of_cofinalDyadicRowTable (B := 2*E)
    intro L
    obtain ⟨K,hK,hu⟩ := h (max L N)
    have hn : N ≤ 2^K := ((le_max_right _ _).trans hK).trans (rowLevel_lt_two_pow K).le
    refine ⟨K,(le_max_left _ _).trans hK,?_⟩
    intro k hk j
    have hl := (abs_le.mp (hN _ hn ((2:ℝ)^k) j)).1
    linarith only [hl, hu k hk j]
  · intro h L
    let K := max L N
    have hn : N ≤ 2^K := (le_max_right L N).trans (rowLevel_lt_two_pow K).le
    refine ⟨K,le_max_left L N,?_⟩
    intro k _ j
    have hu := (abs_le.mp (hN _ hn ((2:ℝ)^k) j)).2
    linarith only [hu, signedRowResidual_nonpos_of_RH h ((2:ℝ)^k) (2^K) j]

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalDyadicContourComparison_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalDyadicContourComparison_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
