import RiemannResearch.Analysis.FiniteLandauRectangle
import RiemannResearch.Analysis.ReflectedRowContourDiagonal

/-!
# A signed prime-row criterion using finite sums on all four edges

The height of the top edge is H + 1/(a+1) with natural a. For every
sufficiently large a this is a regular height with exactly the desired
inclusive prefix through H. Each of the four edges is sampled on a left
mesh. The integrand uses finite Taylor polynomials assembled from finite
Dirichlet sums. The real part at zero frequency is subtracted from the
average over the middle prime cells. At a fixed dyadic level the four
natural parameters can be shared by every entry of the finite table.

The order of refinement is height offset, mesh size, Taylor degree, then
length of the Dirichlet sums. Later cutoffs may depend on all earlier ones.
RH is equivalent to frequent passage of the table at unbounded levels in
this nested filter. Under RH every level eventually passes at any fixed
positive tolerance. Neither an effective cutoff nor a diagonal rate follows
from these convergence arguments. The expressions are finite identities
in real and complex arithmetic. Numerical certification needs separate
roundoff bounds and their own verified implementations.

See FiniteLandauRectangle for the analytic convergence and
ReflectedRowContourDiagonal for the fixed-prefix detection argument.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate PrimeCountingWindow FiniteDirichletTaylor FiniteLandauRectangle

abbrev RowCutoffs := ℕ × ℕ × ℕ × ℕ
abbrev rowArithmeticFilter : Filter RowCutoffs := nested atTop arithmeticFilter

def raisedHeight (H : ℝ) (a : ℕ) : ℝ := H + 1 / ((a:ℝ) + 1)

private theorem raisedHeight_mem {H b : ℝ} (hb : H < b) :
    ∀ᶠ a : ℕ in atTop, raisedHeight H a ∈ Set.Ioo H b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(b-H))
  filter_upwards [eventually_ge_atTop N] with a ha
  have ha' : (N:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < (a:ℝ) + 1 := by positivity
  have hlt : 1 / (b-H) < (a:ℝ) + 1 := by linarith
  have hh := (div_lt_iff₀ (sub_pos.mpr hb)).mp hlt
  have hbound : 1 / ((a:ℝ) + 1) < b-H :=
    (div_lt_iff₀ hp).mpr (by nlinarith only [hh])
  exact ⟨lt_add_of_pos_right _ (one_div_pos.mpr hp), by unfold raisedHeight; linarith⟩

/-- Finite arithmetic contour with an inclusive-height approximation. -/
def arithmeticPrimePrefix (H u : ℝ) (b : RowCutoffs) : ℂ :=
  finiteLandauRectangle (raisedHeight H b.1) u b.2

theorem arithmeticPrimePrefix_tendsto {H : ℝ} (hH : 1 ≤ H) (u : ℝ) :
    Tendsto (arithmeticPrimePrefix H u) rowArithmeticFilter (𝓝 (markedPrimePrefix 1 H u)) := by
  rw [markedPrimePrefix_eq_landauSum (by norm_num : (0:ℝ)<1)
    ActualZeroReciprocalConstant.cutoff_one_empty]
  obtain ⟨b,hb,hgap⟩ := PrimeCountingWindow.exists_right_gap H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change ∀ᶠ z in nested (atTop : Filter ℕ) arithmeticFilter,
    dist (arithmeticPrimePrefix H u z) (landauSum H u) < ε
  rw [eventually_nested]
  filter_upwards [raisedHeight_mem hb] with a ha
  obtain ⟨hcut,hreg⟩ := hgap _ ha
  have hr : 1 ≤ raisedHeight H a := hH.trans ha.1.le
  have ht := finiteLandauRectangle_tendsto hr (hreg (by linarith)) u
  have he : landauSum (raisedHeight H a) u = landauSum H u := by
    simp only [landauSum, ActualZeroOrdinate.sum, hcut]
  rw [he] at ht
  exact Metric.tendsto_nhds.mp ht ε hε

/-- Finite sums on the same four edges for every prime and for frequency zero. -/
def arithmeticSignedRowResidual (H : ℝ) (n : ℕ) (j : Fin n) (b : RowCutoffs) : ℝ :=
  (∑ r ∈ Finset.range (n^3), (arithmeticPrimePrefix H (logCell (n^3) j (n^3+r)) b).re) /
    (n^3 : ℕ) - (arithmeticPrimePrefix H 0 b).re

theorem arithmeticSignedRowResidual_tendsto {H : ℝ} (hH : 1 ≤ H) {n : ℕ} (j : Fin n) :
    Tendsto (arithmeticSignedRowResidual H n j) rowArithmeticFilter
      (𝓝 (signedRowResidual H n j)) := by
  have he (u : ℝ) : Tendsto (fun b => (arithmeticPrimePrefix H u b).re)
      rowArithmeticFilter (𝓝 (markedPrimePrefix 1 H u).re) :=
    (Complex.continuous_re.tendsto _).comp (arithmeticPrimePrefix_tendsto hH u)
  have hs := tendsto_finsetSum (Finset.range (n^3)) (fun r _ => he (logCell (n^3) j (n^3+r)))
  have hz := he 0
  rw [markedPrimePrefix_zero (by norm_num : (0:ℝ)<1)
    ActualZeroReciprocalConstant.cutoff_one_empty, Complex.ofReal_re] at hz
  exact (hs.div_const ((n^3:ℕ):ℝ)).sub hz

/-- One common quadruple of truncation parameters for a finite dyadic table. -/
def ArithmeticDyadicRowTable (ε : ℝ) (K : ℕ) (b : RowCutoffs) : Prop :=
  ∀ k : Fin (K+1), ∀ j : Fin (2^K),
    arithmeticSignedRowResidual ((2:ℝ)^k.val) (2^K) j b ≤ ε

theorem eventually_arithmeticDyadicRowTable_of_RH (hrh : RiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) (K : ℕ) : ∀ᶠ b in rowArithmeticFilter, ArithmeticDyadicRowTable ε K b := by
  unfold ArithmeticDyadicRowTable
  apply eventually_all.mpr
  intro k
  apply eventually_all.mpr
  intro j
  have hh : (1:ℝ) ≤ 2^k.val := one_le_pow₀ (by norm_num)
  have ht := arithmeticSignedRowResidual_tendsto hh j
  have hl : signedRowResidual ((2:ℝ)^k.val) (2^K) j < ε :=
    (signedRowResidual_nonpos_of_RH hrh _ _ j).trans_lt hε
  exact (ht.eventually (eventually_lt_nhds hl)).mono (fun _ h => h.le)

/-- Frequent passage refers to the iterated filter, whose inner parameters
are allowed to depend on the preceding ones. -/
theorem dyadicRowTable_of_frequently_arithmetic {ε : ℝ} {K : ℕ}
    (h : ∃ᶠ b in rowArithmeticFilter, ArithmeticDyadicRowTable ε K b) :
    DyadicRowTable signedRowResidual ε K := by
  intro k hk j
  by_contra! hbad
  have hh : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have ht := arithmeticSignedRowResidual_tendsto hh j
  obtain ⟨b,hb,hgt⟩ := (h.and_eventually (ht.eventually (eventually_gt_nhds hbad))).exists
  exact (not_lt.mpr (hb ⟨k, by omega⟩ j)) hgt

/-- Arithmetic statement for unbounded table levels. All entries are
finite expressions, and the quantifiers run over natural refinements. -/
theorem cofinalArithmeticDyadicRowTable_iff_RH {ε : ℝ} (hε : 0 < ε) :
    (∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧
      ∃ᶠ b in rowArithmeticFilter, ArithmeticDyadicRowTable ε K b) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply RH_of_cofinalDyadicRowTable (B := ε)
    intro L
    obtain ⟨K,hK,hp⟩ := h L
    exact ⟨K,hK,dyadicRowTable_of_frequently_arithmetic hp⟩
  · intro h L
    exact ⟨L, le_rfl, (eventually_arithmeticDyadicRowTable_of_RH h hε L).frequently⟩

/-- Unit tolerance and eventual passage at every level. -/
theorem allArithmeticDyadicRowTables_iff_RH :
    (∀ K : ℕ, ∀ᶠ b in rowArithmeticFilter, ArithmeticDyadicRowTable 1 K b) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinalArithmeticDyadicRowTable_iff_RH (by norm_num : (0:ℝ)<1)).mp
    exact fun L => ⟨L, le_rfl, (h L).frequently⟩
  · intro h K
    exact eventually_arithmeticDyadicRowTable_of_RH h (by norm_num) K

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalArithmeticDyadicRowTable_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalArithmeticDyadicRowTable_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
