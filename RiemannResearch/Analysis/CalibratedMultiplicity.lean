import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.RH.ChebyshevMidpoint
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# From the calibrated two-prime loss to von Mangoldt rows and exact collisions

Source: user-provided Prime Bands and Zeta Multiplicity and PRIME_PALM_DEFICIT.md.
Keep every occurrence. The cofinal bound and the pointwise row bound are
criteria. Neither is inferred from a hypothesis on the location of zeros.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.CalibratedMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open PrimePareto WeightedHorizontalMultiplicity

theorem complement {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) (d : ℝ) :
    1 - phaseLoss b a d = PrimeMultiplicity.kernel a d := by
  rw [phaseLoss_eq hb ha, transform, PrimeMultiplicity.kernel]
  have h : 0 < a ^ 2 + d ^ 2 := by positivity
  field_simp
  ring

theorem prime_minor_sum (rh : RiemannHypothesis) {a b : ℝ}
    (hb : b ≠ 0) (ha : 1 / 2 < a) (y : ℝ) :
    HasSum (fun ρ : LiCriterion.NontrivialZero =>
      (zeroMult ρ.val : ℝ) * (1 - phaseLoss b a (y - ρ.val.im)))
      (PrimeMultiplicity.prime a y) := by
  simp_rw [complement hb (show 0 < a by linarith)]
  exact PrimeMultiplicity.prime_sum rh ha y

open RiemannResearch.RH.ChebyshevMidpoint Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

theorem psi_jump (n : ℕ) :
    psiNat n - psiNat (n-1) = ArithmeticFunction.vonMangoldt n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, psiNat_succ, jump, add_sub_cancel_left]

/-- Explicit formula with the coefficients written as summatory jumps. -/
theorem psi_minor_sum (rh : RiemannHypothesis) {a b : ℝ}
    (hb : b ≠ 0) (ha : 1 / 2 < a) (y : ℝ) :
    HasSum (fun ρ : LiCriterion.NontrivialZero =>
      (zeroMult ρ.val : ℝ) * (1 - phaseLoss b a (y - ρ.val.im)))
      (a * (Lfn (PrimeMultiplicity.point a y) -
        LSeries (fun n => ((psiNat n - psiNat (n-1) : ℝ) : ℂ))
          (PrimeMultiplicity.point a y)).re) := by
  simp_rw [psi_jump]
  exact prime_minor_sum rh hb ha y

def stack (b : ℝ) : ℕ → ℝ → ℝ
  | 0, d => 1 - phaseLoss b 1 d
  | n+1, d => stack b n d * (1 - phaseLoss b (PrimeMultiplicity.width (n+1)) d)

theorem stack_eq {b : ℝ} (hb : b ≠ 0) (n : ℕ) (d : ℝ) :
    stack b n d = PrimeMultiplicity.window n d * PrimeMultiplicity.kernel 1 d := by
  induction n with
  | zero => simp [stack, PrimeMultiplicity.window, complement hb zero_lt_one]
  | succ n ih =>
    rw [stack, ih, complement hb (zero_lt_one.trans (PrimeMultiplicity.width_bounds _).1),
      PrimeMultiplicity.window]
    ring

theorem row_minor_sum (rh : RiemannHypothesis) {b : ℝ} (hb : b ≠ 0) (n : ℕ) (y : ℝ) :
    HasSum (fun ρ : LiCriterion.NontrivialZero =>
      (zeroMult ρ.val : ℝ) * stack b n (y - ρ.val.im)) (PrimeMultiplicity.row n 1 y) := by
  refine (PrimeMultiplicity.row_sum rh n (by norm_num)
    (PrimeMultiplicity.width_bounds n).1 y).congr_fun ?_
  intro ρ
  rw [stack_eq hb, PrimeMultiplicity.term, mul_assoc]

def energy (b a T : ℝ) :=
  kernelEnergy (copyOrdinate T) (fun d => 1 - phaseLoss b a d)

theorem collision_le {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) (T : ℝ) :
    (actualCollision T : ℝ) ≤ energy b a T := by
  apply collision_le_kernelEnergy
  · intro d
    rw [complement hb ha]
    exact PrimeMultiplicity.kernel_nonneg _ _
  · simp [phaseLoss_eq hb ha, transform]

theorem atom_limit {b : ℝ} (hb : b ≠ 0) (x y : ℝ) :
    Tendsto (fun a => 1 - phaseLoss b a (x - y)) (𝓝[>] (0 : ℝ))
      (𝓝 (if x = y then (1 : ℝ) else 0)) := by
  have he : (fun a => 1 - phaseLoss b a (x-y)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a => 1 - transform a (x-y)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [phaseLoss_eq hb (show 0 < a from ha)]
  apply Tendsto.congr' he.symm
  by_cases h : x = y
  · simp [h, transform]
  · have hs := pow_ne_zero 2 (sub_ne_zero.mpr h)
    have hc : ContinuousAt (fun a : ℝ => 1 - transform a (x-y)) 0 := by
      unfold transform
      fun_prop (disch := simp [hs])
    simpa [h, transform, hs] using
      (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto

theorem energy_limit {b : ℝ} (hb : b ≠ 0) (T : ℝ) :
    Tendsto (fun a => energy b a T) (𝓝[>] (0 : ℝ)) (𝓝 (actualCollision T : ℝ)) := by
  classical
  unfold energy actualCollision occurrenceCollision kernelEnergy
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact atom_limit hb _ _

theorem cofinal_iff {b : ℝ} (hb : b ≠ 0) :
    (∃ᶠ T : ℝ in atTop, ∃ a : ℝ, 0 < a ∧ energy b a T < (Zeta23.Ncount 0 T : ℝ) + 2) ↔
      RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← collision_cofinal_iff]
  constructor
  · intro h
    apply h.mono
    rintro T ⟨a, ha, ht⟩
    have hh := (collision_le hb ha T).trans_lt ht
    exact_mod_cast hh
  · intro h
    apply h.mono
    intro T ht
    have hlt : (actualCollision T : ℝ) < (Zeta23.Ncount 0 T : ℝ) + 2 := by exact_mod_cast ht
    obtain ⟨a, he, ha⟩ := (((energy_limit hb T).eventually (gt_mem_nhds hlt)).and
      self_mem_nhdsWithin).exists
    exact ⟨a, ha, he⟩

theorem row_iff_energy (rh : RiemannHypothesis) {b : ℝ} (hb : b ≠ 0) :
    (∀ y : ℝ, ∃ n : ℕ, PrimeMultiplicity.row n 1 y < 2) ↔
      ∃ᶠ T : ℝ in atTop, ∃ a : ℝ, 0 < a ∧ energy b a T < (Zeta23.Ncount 0 T : ℝ) + 2 := by
  rw [cofinal_iff hb, PrimeMultiplicity.below_two_iff rh, and_iff_right rh]

end RiemannResearch.Analysis.CalibratedMultiplicity
