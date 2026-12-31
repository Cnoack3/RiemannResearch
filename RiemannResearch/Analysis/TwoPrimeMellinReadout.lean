import RiemannResearch.Analysis.ActualZeroCosineQuadrature
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.GapCenter
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Two-prime Mellin readout and the silent probe

The frequencies are squared two-prime phase distances from TwoPrimeTailEnergy.
Their zero set is determined by unique factorization. Positive quadrature
cancels all unequal-ordinate pairs. Equal-ordinate pairs survive.

A second readout needs no fitted weights. Its two Landau frequencies are
logarithms of points strictly between 2 and 3 on every unequal pair.
At coincidence they return to the two primes. At fixed target height the
floor of the resulting energy eventually counts collisions exactly.
The strict upper estimate on a cofinal set of target heights remains open.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeTail
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open TiltedPrimeOrdinate UnifiedPrimeOrdinate MontgomeryFormFactor ActualZeroCosineQuadrature


/-- The observable uses only the two measured prime phases. -/
def readout (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  kernelEnergy (copyOrdinate T) (fun d => (f (weight d)) ^ 2)

/-- Exact contribution from unequal ordinates, without any contribution
from distinct labels that happen to be at the same height. -/
def residual (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Copies T, ∑ j : Copies T,
    if copyOrdinate T i = copyOrdinate T j then 0
    else (f (weight (copyOrdinate T i - copyOrdinate T j))) ^ 2

theorem residual_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ residual T f := by
  unfold residual
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem readout_split (T : ℝ) {f : ℝ → ℝ} (hf : f 0 = 1) :
    readout T f = (actualCollision T : ℝ) + residual T f := by
  classical
  unfold readout kernelEnergy actualCollision occurrenceCollision residual
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : copyOrdinate T i = copyOrdinate T j
  · rw [(weight_eq_zero _ _).mpr he, hf, if_pos he, if_pos he]
    norm_num
  · simp [he]

theorem readout_lower (T : ℝ) {f : ℝ → ℝ} (hf : f 0 = 1) :
    (actualCollision T : ℝ) ≤ readout T f := by
  rw [readout_split T hf]
  exact le_add_of_nonneg_right (residual_nonneg T f)

theorem readout_exact (T : ℝ) (f : ℝ → ℝ)
    (hf : ∀ i j : Copies T,
      f (weight (copyOrdinate T i - copyOrdinate T j)) =
        if copyOrdinate T i = copyOrdinate T j then 1 else 0) :
    readout T f = actualCollision T := by
  classical
  unfold readout kernelEnergy actualCollision occurrenceCollision
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf i j]
  split_ifs <;> norm_num

/-- Exact attainment of the collision floor on every sufficiently late
sample, with positive, nearly uniform coefficients. The test uses every
label through T, even if two labels have the same ordinate. -/
theorem flat_attained (T H : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∃ a : ℂ → ℝ, Flat H U ε a ∧
      readout T (cosine H U a) = (actualCollision T : ℝ) := by
  classical
  let W (p : Copies T × Copies T) := weight (copyOrdinate T p.1 - copyOrdinate T p.2)
  let S := insert 0 (univ.image W)
  have hS : ∀ u ∈ S, 0 ≤ u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact le_rfl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  filter_upwards [flat_quadrature H S hS (mem_insert_self _ _) he] with U hU
  obtain ⟨a,ha,hm⟩ := hU
  refine ⟨a,ha,readout_exact T _ ?_⟩
  intro i j
  have hw : W (i,j) ∈ S := mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  simpa only [W,weight_eq_zero] using hm _ hw


/-- One unweighted readout uses two complementary shifts inside (log 2, log 3).
Only distance zero reaches a prime frequency. -/
private def row23 (p : ℕ) (U x : ℝ) : ℝ :=
  -((GapCenter.scale p : ℂ) * (ordinateSum U (Real.log x) / (U : ℂ))).re

def edge (U w : ℝ) : ℝ :=
  row23 2 U (2 + w / (1 + w)) + row23 3 U (3 - w / (1 + w))

private theorem row_prime {p : ℕ} (hp : p.Prime) :
    Tendsto (fun U : ℝ => row23 p U p) atTop (𝓝 (Real.log p)) := by
  have h := ((Complex.continuous_re.tendsto _).comp (GapCenter.unshifted_limit hp.one_lt)).neg
  simpa only [Function.comp_def, row23, Complex.neg_re, Complex.ofReal_re, neg_neg,
    ArithmeticFunction.vonMangoldt_apply_prime hp] using h

private theorem row_inside (p : ℕ) {x : ℝ} (hx : 2 < x) (hy : x < 3) :
    Tendsto (fun U : ℝ => row23 p U x) atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  have hn : ¬ ∃ n : ℕ, Real.log x = Real.log (n : ℝ) := by
    rintro ⟨n,hn⟩
    by_cases h : n = 0
    · simp only [h, Nat.cast_zero, Real.log_zero] at hn
      exact hl.ne' hn
    have hn0 : (0 : ℝ) < n := by positivity
    have he := congrArg Real.exp hn
    rw [Real.exp_log hx0,Real.exp_log hn0] at he
    rw [he] at hx hy
    have h₂ : 2 < n := by exact_mod_cast hx
    have h₃ : n < 3 := by exact_mod_cast hy
    omega
  have ht := (GeneralFrequencyFMZ.positiveMain_limit hl).const_mul (GapCenter.scale p : ℂ)
  have h := ((Complex.continuous_re.tendsto _).comp ht).neg
  simpa [Function.comp_def, row23, GeneralFrequencyFMZ.positiveMain,hn] using h

theorem edge_origin :
    Tendsto (fun U : ℝ => edge U 0) atTop (𝓝 (Real.log 2 + Real.log 3)) := by
  simpa [edge] using (row_prime Nat.prime_two).add (row_prime Nat.prime_three)

theorem edge_off {w : ℝ} (hw : 0 < w) :
    Tendsto (fun U : ℝ => edge U w) atTop (𝓝 0) := by
  have hp : 0 < w / (1 + w) := by positivity
  have hq : w / (1 + w) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ := row_inside 2 (x := 2 + w / (1 + w)) (by linarith) (by linarith)
  have h₂ := row_inside 3 (x := 3 - w / (1 + w)) (by linarith) (by linarith)
  simpa only [edge,add_zero] using h₁.add h₂

def ratio23 (U w : ℝ) := edge U w / edge U 0

private theorem edge_pos : 0 < Real.log 2 + Real.log 3 :=
  add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem ratio_limit (s t : ℝ) :
    Tendsto (fun U => ratio23 U (weight (s-t))) atTop
      (𝓝 (if s = t then 1 else 0)) := by
  by_cases h : s = t
  · rw [if_pos h,(weight_eq_zero s t).mpr h]
    have ht := edge_origin.div edge_origin edge_pos.ne'
    rw [div_self edge_pos.ne'] at ht
    exact ht.congr fun _ => rfl
  · rw [if_neg h]
    have hw : 0 < weight (s-t) :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Ne.symm ((weight_eq_zero s t).not.mpr h))
    have ht := (edge_off hw).div edge_origin edge_pos.ne'
    rw [zero_div] at ht
    exact ht.congr fun _ => rfl

/-- The sampling limit is taken separately at every fixed target height. -/
theorem readout_limit (T : ℝ) :
    Tendsto (fun U => readout T (ratio23 U)) atTop (𝓝 (actualCollision T : ℝ)) := by
  classical
  unfold readout kernelEnergy actualCollision occurrenceCollision
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have h := (ratio_limit (copyOrdinate T i) (copyOrdinate T j)).pow 2
  by_cases he : copyOrdinate T i = copyOrdinate T j <;> simpa [he] using h

theorem ratio_lower (T U : ℝ) (h : 0 < edge U 0) :
    (actualCollision T : ℝ) ≤ readout T (ratio23 U) :=
  readout_lower T (f := ratio23 U) (div_self h.ne')

/-- An integer observable with eventual exact recovery, even in the presence
of multiple zeros or off-line reflected pairs. -/
theorem readout_floor (T : ℝ) :
    ∀ᶠ U : ℝ in atTop, 0 < edge U 0 ∧
      ⌊readout T (ratio23 U)⌋₊ = actualCollision T := by
  filter_upwards [edge_origin.eventually (lt_mem_nhds edge_pos),
    (readout_limit T).eventually_lt_const
      (show (actualCollision T : ℝ) < (actualCollision T : ℝ) + 1 by linarith)] with U hU h
  have hl := ratio_lower T U hU
  exact ⟨hU, (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr ⟨hl,h⟩⟩

/-- The finite labelled threshold test at any fixed target height. -/
theorem test_iff_injective (T : ℝ) :
    ∀ᶠ U : ℝ in atTop, readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 ↔
      Function.Injective (copyOrdinate T) := by
  classical
  filter_upwards [readout_floor T] with U hU
  constructor
  · intro h
    have hlt : actualCollision T < Ncount 0 T + 2 := by
      exact_mod_cast (ratio_lower T U hU.1).trans_lt h
    change occurrenceCollision (copyOrdinate T) < Ncount 0 T + 2 at hlt
    intro i j hij
    by_contra hne
    have ht := two_le_occurrenceExcess (copyOrdinate T) hne hij
    rw [occurrenceCollision_eq_card_add_excess, card_copies] at hlt
    omega
  · intro h
    have hc := (actualCollision_eq_count_iff T).mpr ((copyOrdinate_injective_iff T).mp h)
    have hu := Nat.lt_floor_add_one (readout T (ratio23 U))
    rw [hU.2, hc] at hu
    linarith

/-- Direct transfer to the original signed test. In particular, sampling U
is allowed to depend on T. No global assertion about the zeros is used. -/
theorem pass_iff_readout {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      OneSign.Pass {1} silent b X T (moment {1} X silent T - model {1} silent) ↔
        readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 := by
  filter_upwards [OneSign.silent_probe_tail_iff hb] with X hX
  filter_upwards [hX] with T hT
  filter_upwards [test_iff_injective T] with U hU
  exact hT.trans hU.symm

/-- No rate of separation, interpolation constants or prescribed relation
between the target and sampling heights is assumed. The strict inequality
at arbitrarily large target heights remains to be proved. -/
theorem silent_iff_readout (cut : ℝ → ℝ) :
    OneSign.Probes silent ↔ ∃ᶠ T : ℝ in atTop, ∃ U : ℝ, cut T < U ∧
      0 < edge U 0 ∧ readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 := by
  rw [OneSign.silent_probe_iff]
  change (RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔ _
  rw [← frequently_collision_lt_count_add_two_iff_global]
  constructor
  · intro h
    apply h.mono
    intro T hT
    have hlt : (actualCollision T : ℝ) < (Ncount 0 T : ℝ) + 2 := by exact_mod_cast hT
    exact ((eventually_gt_atTop (cut T)).and
      ((edge_origin.eventually (lt_mem_nhds edge_pos)).and
        ((readout_limit T).eventually_lt_const hlt))).exists
  · intro h
    apply h.mono
    rintro T ⟨U, _, hU, hE⟩
    have hlt := (ratio_lower T U hU).trans_lt hE
    exact_mod_cast hlt

theorem rh_simple_of_readout (cut : ℝ → ℝ)
    (h : ∃ᶠ T : ℝ in atTop, ∃ U : ℝ, cut T < U ∧ 0 < edge U 0 ∧
      readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2) :
    RiemannHypothesis ∧ Silent.SimpleZeros :=
  OneSign.silent_probe_iff.mp ((silent_iff_readout cut).mpr h)

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwoPrimeTail.flat_attained,
      ``RiemannResearch.Analysis.TwoPrimeTail.readout_split,
      ``RiemannResearch.Analysis.TwoPrimeTail.readout_floor,
      ``RiemannResearch.Analysis.TwoPrimeTail.pass_iff_readout,
      ``RiemannResearch.Analysis.TwoPrimeTail.silent_iff_readout,
      ``RiemannResearch.Analysis.TwoPrimeTail.rh_simple_of_readout] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

end RiemannResearch.Analysis.TwoPrimeTail
