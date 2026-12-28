import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinDivisorTerminalBound
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Ordinate-only Guinand--Weil recovery of the signed wheel

Source: user's signed wheel question and Mixed paper-4551. The smooth
localized Guinand--Weil estimate is LocalizedTwins.unnormalized via
PrimorialProjection.band_error. Under RH the row needs only ordinates
with multiplicities. The exact empirical parity cancellation allows
4 * wheel ≤ X, independently of any progression estimates.
-/
noncomputable section
open Filter Finset Zeta23 ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimorialProjection
open ActualZeroOrdinate TwinCRT TwinPrimorialResidual TwinPowerTransfer LogarithmicPrimePairs
open TwinDivisorProgressions

def criticalPoint (t : ℝ) : ℂ := ⟨1 / 2, t⟩

/-- The input to each summand is just one ordinate in the positive band.
The index type keeps repeated occurrences. -/
def ordinateWave (X n : ℕ) (t : ℝ) : ℝ :=
  let T := LocalizedTwins.height X
  let H := LocalizedTwins.kernel (fun u => (bump u : ℂ)) X
  if T < t then
    -((n : ℂ) ^ criticalPoint t *
      H n (criticalPoint t - ((3 : ℂ) * T / 2) * Complex.I)).re
  else 0

def guinandRow (X n : ℕ) : ℝ :=
  1 - ∑ i : Copies (2 * LocalizedTwins.height X),
    ordinateWave X n (copyOrdinate (2 * LocalizedTwins.height X) i)

theorem guinand_eq_band (rh : RiemannHypothesis) (X : ℕ) :
    guinandRow X = band X := by
  funext n
  unfold guinandRow band smoothRow
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : criticalPoint (copyOrdinate (2 * LocalizedTwins.height X) i) = i.1.val := by
    apply Complex.ext
    · exact (RH_implies_on_line rh (ActualZeroOrdinate.mem_cutoff.mp i.1.property).1).symm
    · rfl
  unfold ordinateWave CalibratedTwins.wave
  dsimp only
  rw [he]

theorem guinand_clip (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2 * X + 2 →
      clippedLog (guinandRow X) n = if n.Prime then Λ n else 0 := by
  obtain ⟨C,hC,hb⟩ := band_error
  filter_upwards [eventually_ge_atTop 16, log_top.eventually (eventually_ge_atTop (8 * C))]
    with X hx hl
  rw [guinand_eq_band rh]
  have hh : C / X ≤ C := div_le_self hC (by exact_mod_cast (show 1 ≤ X by omega))
  intro n hn hu
  exact clippedLog_eq (by omega) (hb X hx)
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans hl) hn hu

/-- Uniform over a linearly growing family of wheels. No GRH, simplicity
or pair statistics are inputs. -/
theorem guinand_wheel (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      signedWheel X s (guinandRow X) = W X := by
  filter_upwards [guinand_clip rh, eventually_ge_atTop 2] with X hb hx
  have he : ∀ n : ℕ, X < n → n ≤ 2 * X + 2 → n % 2 = 0 →
      clippedLog (guinandRow X) n = 0 := by
    intro n hn hu h
    have hp : ¬ n.Prime := by
      intro hp
      rcases hp.eq_two_or_odd with e | e <;> omega
    rw [hb n hn hu, if_neg hp]
  intro s hs
  have hm : 8 * oddPart s ≤ X := by
    change 4 * (oddPart s * 2) ≤ X at hs
    omega
  unfold signedWheel
  rw [parityResidual_eq (oddPart_coprime s) hm]
  · unfold pair W primeOnlyBlock block
    congr 1
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    dsimp only
    rw [hb n hi (by omega),hb (n+2) (by omega) (by omega)]
    by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;> simp [hp,hq]
  · intro n hn ho
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    exact he n hi (by omega) ho
  · intro n hn ho
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    exact he (n+2) (by omega) (by omega) (by omega)

/-- The signed wheel determines the actual corrected proper-divisor mass. -/
theorem guinand_surplus (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      (X:ℝ) * signedWheel X s (guinandRow X) = correctedSurplus X := by
  filter_upwards [guinand_wheel rh, cutoff_le, eventually_gt_atTop 0] with X he hd hx
  intro s hs
  rw [he s hs, W, correctedSurplus_exact (hd.1.trans (Nat.le_succ _)),
    mul_comm (X:ℝ), div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]

theorem guinand_cofinal (rh : RiemannHypothesis) {s : ℕ → Finset OddPrime}
    (hs : ∀ᶠ X : ℕ in atTop, 4 * wheel (s X) ≤ X) :
    CalibratedTwins.Twins ↔
      ∃ᶠ X : ℕ in atTop, onePair X ≤ signedWheel X (s X) (guinandRow X) := by
  rw [twins_iff_W]
  have he := (guinand_wheel rh).and hs
  constructor
  · exact fun h => (h.and_eventually he).mono fun X hx =>
      (hx.2.1 (s X) hx.2.2).symm ▸ hx.1
  · exact fun h => (h.and_eventually he).mono fun X hx =>
      (hx.2.1 (s X) hx.2.2) ▸ hx.1

/-- Both signed projection errors are retained even when the wheel grows
linearly with X. -/
theorem guinand_signed_error (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      corrected X (wheel s) (guinandRow X) - signedRow X (wheel s) (guinandRow X) =
        signedWheel X s (guinandRow X) := by
  filter_upwards [guinand_wheel rh] with X hx
  intro s hs
  rw [hx s hs, corrected, signedRow]
  have h := exact_error X (wheel s) (guinandRow X) (fun n => guinandRow X (n + 2)) left right 0
  simp only [sub_div] at h ⊢
  linarith only [h]

/-- Apply the wheel row at the start only, and sieve the companion only
through D. This finite statistic does not query a terminal prime bit. -/
def guinandCandidates (X : ℕ) :=
  (block X).filter fun n : ℕ => 0 < clippedLog (guinandRow X) n ∧
    OneOrdinate.MobiusScreen.hits (TwinDivisorProgressions.cutoff X) n = 0

theorem guinand_candidates (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, guinandCandidates X = survivors X := by
  filter_upwards [guinand_clip rh] with X h
  ext n
  rw [guinandCandidates, mem_filter, mem_survivors]
  by_cases hn : n ∈ block X
  · obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    rw [h n hl (by omega)]
    by_cases hp : n.Prime
    · have he := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < n)
      simp [hp,vonMangoldt_apply_prime hp,he]
    · simp [hp]
  · simp [hn]

/-- A lower bound for the actual wheel. Its right endpoint is signed,
and its lower endpoint can still be nonpositive. -/
theorem guinand_lower (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      onePair X * (((guinandCandidates X).card : ℝ) -
        terminalConstant * X * Real.log (Real.log X) / Real.log X ^ 3) ≤
        signedWheel X s (guinandRow X) := by
  filter_upwards [guinand_wheel rh,guinand_candidates rh,cutoff_le,terminal_bound,
    eventually_gt_atTop 1] with X hw he hd hb hx
  intro s hs
  rw [hw s hs,he,survivor_split hd.1,Nat.cast_add]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (onePair_pos hx).le)
    (primeOnly_count_squeeze hx).1
  linarith only [hb]

run_cmd do
  for decl in [``guinand_eq_band,
      ``guinand_clip,
      ``guinand_wheel,
      ``guinand_surplus,
      ``guinand_cofinal,
      ``guinand_signed_error,
      ``guinand_candidates,
      ``guinand_lower] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.PrimorialProjection
end
