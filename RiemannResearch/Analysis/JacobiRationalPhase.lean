import RiemannResearch.RH.RamanujanOrdinatePhases
import RiemannResearch.RH.ParetoPacketGreenGram
import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Rational Fourier phases for Jacobi major arcs

The finite Fourier transform of the unit indicator at an arbitrary numerator is
the real Ramanujan sum. At a reduced numerator this gives the Möbius multiplier
in JacobiFixedCapture.md. The negative sign is Mathlib's DFT convention.
-/
noncomputable section
open AddCircle Finset RiemannResearch.RH.Pareto Zeta23
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap

variable {q : ℕ} [NeZero q]

theorem rational_phase (n a : ℕ) :
    ZMod.stdAddChar (-((n : ZMod q) * (a : ZMod q))) =
      conj (fourier (n : ℤ) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) := by
  have hc (j : ZMod q) : ZMod.stdAddChar (-j) = conj (ZMod.stdAddChar j) := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
    exact Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle j))
  rw [hc, fourier_coe_apply]
  apply congrArg (conj : ℂ → ℂ)
  have h := ZMod.stdAddChar_coe (N := q) ((n : ℤ) * a)
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

private theorem sum_residue_range (f : ZMod q → ℂ) :
    (∑ r, f r) = ∑ r ∈ range q, f (r : ZMod q) := by
  symm
  refine sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r hr s hs he
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hr),
      ZMod.val_natCast_of_lt (mem_range.mp hs)] at h
  · intro r _
    exact ⟨r.val, mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩

theorem dft_units_ramanujan (a : ℕ) :
    ZMod.dft (fun r : ZMod q => if r.val.Coprime q then (1 : ℂ) else 0) (a : ZMod q) =
      (ramanujanSum q a : ℂ) := by
  rw [ZMod.dft_apply, sum_residue_range, ramanujanSum_eq_reduced_phases q a (NeZero.pos q)]
  have hc := Complex.conj_ofReal (ramanujanSum q a)
  rw [ramanujanSum_eq_reduced_phases q a (NeZero.pos q), map_sum] at hc
  rw [← hc, reducedResidues, sum_filter]
  refine sum_congr rfl fun r hr => ?_
  rw [ZMod.val_natCast_of_lt (mem_range.mp hr), smul_eq_mul]
  split
  · rw [mul_one, rational_phase, fourier_coe_apply,
      ZeroOrdinate.phase, residueAngle]
    apply congrArg (conj : ℂ → ℂ)
    congr 1
    push_cast
    ring
  · rw [mul_zero]

theorem dft_units_moebius {a : ℕ} (ha : a.Coprime q) :
    ZMod.dft (fun r : ZMod q => if r.val.Coprime q then (1 : ℂ) else 0) (a : ZMod q) =
      (ArithmeticFunction.moebius q : ℂ) := by
  rw [dft_units_ramanujan, ramanujanSum_gcd_divisors q a (NeZero.pos q), ha.symm.gcd_eq_one]
  simp

run_cmd do
  for decl in [``rational_phase, ``dft_units_ramanujan, ``dft_units_moebius] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
