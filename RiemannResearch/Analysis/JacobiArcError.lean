import RiemannResearch.Analysis.JacobiPrimeEnergy
import RiemannResearch.Analysis.JacobiRationalPhase
import RiemannResearch.Analysis.JacobiModelRescale
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.RH.RamanujanOrdinatePhases
import RiemannResearch.Analysis.JacobiPrimeWaves
import RiemannResearch.Analysis.JacobiIntegratedError
import RiemannResearch.Analysis.JacobiClassGRH
import RiemannResearch.Analysis.JacobiArcGeometry
import RiemannResearch.Analysis.JacobiMellinArcs
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Exact discrete transform of the prime discrepancy

Source: JacobiFixedCapture.md. The DFT of the zero-extended discrepancy
recovers the error on each reduced arc, including the conductor one arc.
-/
noncomputable section
open Finset MeasureTheory AddCircle Filter
open RiemannResearch.RH.Pareto RiemannResearch.NumberTheory.GRHProgressions
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.JacobiGap
local notation "𝕋₁" => AddCircle (1 : ℝ)

def arcError (X q a : ℕ) (t v : ℝ) :=
  primeMinus X (mellinTest X t) (arcCenter q a + (v : 𝕋₁)) - centerWave X q t v

theorem tone_split (q a n : ℕ) (v : ℝ) :
    conj (fourier (n : ℤ) (arcCenter q a + (v : 𝕋₁))) =
    conj (fourier (n : ℤ) (arcCenter q a)) * negTone v n := by
  rw [← fourier_neg, ← fourier_neg, arcCenter, ← AddCircle.coe_add, fourier_coe_apply,
    fourier_coe_apply, negTone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def unitMask (q : ℕ) [NeZero q] (r : ZMod q) : ℂ := if r.val.Coprime q then 1 else 0

theorem error_eq_dft {X q a : ℕ} [NeZero q] (hq : q ≤ X)
    (hunit : ZMod.dft (unitMask q) (a : ZMod q) = (ArithmeticFunction.moebius q : ℂ))
    (hphase : ∀ n : ℕ, ZMod.stdAddChar (-((n : ZMod q) * (a : ZMod q))) =
      conj (fourier (n : ℤ) (arcCenter q a))) (t v : ℝ) :
    arcError X q a t v = ZMod.dft (classVector X q (2*X+2) t v) (a : ZMod q) := by
  let F := fun n : ℕ => negTone v n * mellinTest X t n
  let I := ∫ x in Set.Ioc (X : ℝ) (2*X+2), negTone v x *
      (bandWeight X t x * (q.totient : ℂ)⁻¹)
  let A := (spanSites X).filter Nat.Prime
  have hv (r : ZMod q) : classVector X q (2*X+2) t v r =
      (∑ n ∈ A, if (n : ZMod q) = r then F n else 0) - unitMask q r * I := by
    have hre (n : ℕ) : (n : ZMod q) = r ↔ n % q = r.val % q := by
      rw [Nat.mod_eq_of_lt r.val_lt, ← ZMod.val_natCast]
      exact (ZMod.val_injective q).eq_iff.symm
    have hy : ⌊2*(X:ℝ)+2⌋₊ = 2*X+2 := by
      rw [← Nat.floor_natCast (R := ℝ) (2*X+2)]
      push_cast
      rfl
    by_cases h : r.val.Coprime q
    · simp only [classVector, if_pos h, residueTwist, hy, unitMask, one_mul]
      apply congrArg (fun z => z - I)
      unfold A spanSites
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases p : n.Prime <;> by_cases k : (n : ZMod q) = r <;>
        simp [p, ← hre, k, F, mellinTest]
    · simp only [classVector, if_neg h, unitMask, zero_mul, sub_zero]
      symm
      refine sum_eq_zero fun n hn => if_neg ?_
      intro he
      obtain ⟨hn, hp⟩ := mem_filter.mp hn
      have hnq := hq.trans_lt (mem_Ioc.mp hn).1
      have hc : n.Coprime q := hp.coprime_iff_not_dvd.mpr
        (fun hd => (not_le.mpr hnq) (Nat.le_of_dvd (NeZero.pos q) hd))
      apply h
      rw [← he, ZMod.val_natCast, Nat.Coprime, ← Nat.gcd_rec]
      exact hc.symm
  rw [arcError,centerWave, ← hunit, ZMod.dft_apply, ZMod.dft_apply]
  simp only [smul_eq_mul, hv, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  apply congrArg (fun z => z - ∑ r, ZMod.stdAddChar (-(r * (a:ZMod q))) * (unitMask q r * I))
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [tone_split]
  simp [mul_ite, hphase, F, -fourier_apply]
  ring

theorem reduced_error {X q a : ℕ} [NeZero q] (hq : q ≤ X) (ha : a.Coprime q) (t v : ℝ) :
    arcError X q a t v = ZMod.dft (classVector X q (2*X+2) t v) (a : ZMod q) :=
  error_eq_dft hq (dft_units_moebius ha) (fun n => rational_phase n a) t v

theorem resid_cont {X q : ℕ} [NeZero q] (hx : 6 ≤ X) (t : ℝ) (a : ZMod q) :
    Continuous (fun v => ZMod.dft (classVector X q (2*X+2) t v) a) := by
  simp only [ZMod.dft_apply, smul_eq_mul]
  have hx' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  exact continuous_finsetSum _ fun r _ =>
    continuous_const.mul (vec_cont X q (2*X+2) t hx' r)

private theorem sum_cast_bound {q : ℕ} [NeZero q] (f : ZMod q → ℝ)
    (hf : ∀ r, 0 ≤ f r) :
    (∑ a ∈ reducedResidues q, f (a : ZMod q)) ≤ ∑ r, f r := by
  have hin : Set.InjOn (fun a : ℕ => (a:ZMod q)) ↑(reducedResidues q) := by
    intro a ha b hb h
    have hz := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp
      (mem_filter.mp ha).1), Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at hz
  rw [← sum_image (f := f) hin]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => hf r

theorem error_budget (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 6 ≤ X → Q ≤ X → ∀ t : ℝ,
      arcSum X Q (fun q a v => ‖arcError X q a t v‖ ^ 2) ≤
        C * (4 + 2*|t|)^2 * (Real.log X)^2 * (Q:ℝ)^3 := by
  obtain ⟨C,hC,h⟩ := integrated_all_GRH grh
  refine ⟨C,hC,?_⟩
  intro X Q hx hQ t
  have hx' : 6 ≤ (X:ℝ) := by exact_mod_cast hx
  refine le_trans ?_ (h X Q hx hQ (2*X+2) ⟨by linarith, by linarith⟩ t)
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  have hp' : 0 < q := hp
  let : NeZero q := ⟨hp'.ne'⟩
  let B := arcWidth X Q q
  let F := fun (r : ZMod q) v => ‖ZMod.dft (classVector X q (2*X+2) t v) r‖ ^ 2
  have hi (r : ZMod q) : IntegrableOn (F r) (Set.Icc (-B) B) :=
    ((resid_cont hx t r).norm.pow 2).integrableOn_Icc
  rw [denominatorEnergy,dif_pos hp']
  change _ ≤ ∫ v in Set.Icc (-B) B, ∑ a, F a v
  rw [integral_finsetSum _ (fun r _ => hi r)]
  refine le_trans ?_ (sum_cast_bound (fun r => ∫ v in Set.Icc (-B) B, F r v)
    (fun r => integral_nonneg (fun _ => sq_nonneg _)))
  refine le_of_eq (sum_congr rfl fun a ha => ?_)
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  dsimp only [F]
  rw [reduced_error (hu.trans hQ) (mem_filter.mp ha).2]

run_cmd do
  for decl in [``reduced_error, ``error_budget] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
