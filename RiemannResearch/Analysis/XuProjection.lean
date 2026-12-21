import RiemannResearch.Analysis.XuWindowFourier
import RiemannResearch.Analysis.XuLocalResidual
import RiemannResearch.Analysis.XuDistinctCharge
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualDistinctOrdinateProportion
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic

/-!
# A weighted transfer from three mixed moments to the sharp multiplicity sum

The detectors are as in Xu, arXiv:2611.34546v1, §§3–4. Each window may
use its own base height. Only the sum of the weights has to majorize one
on the target interval. This allows smooth overlapping covers.
-/

noncomputable section
open Finset MeasureTheory Zeta23
namespace RiemannResearch.Analysis.Xu
open ActualZeroOrdinate ActualZeroCollisionCertificate

structure Test where
  g : Window
  normalized : (∫ x, g.g x) = 1
  ψ : ℝ
  pos : 0 < ψ
  H : ℝ
  large : 1 < H
  M : ℂ → ℂ
  L : ℂ → ℂ
  w : ℂ → ℝ
  nonneg : ∀ ρ, 0 ≤ w ρ

namespace Test

def Y (u : Test) (ρ : ℂ) : ℂ := 1 - deriv riemannZeta ρ * u.M ρ
def R (u : Test) (ρ : ℂ) : ℂ := localWitness u.g u.ψ u.H ρ - deriv riemannZeta ρ * u.L ρ

theorem subtract (u : Test) (t : ℝ) (ρ : ℂ) :
    u.Y ρ - (t : ℂ) * u.R ρ =
      residual u.g u.ψ t u.H (fun s => u.M s - t * u.L s) ρ := by
  unfold Y R residual
  ring

end Test

def cross (z w : ℂ) : ℝ := (z * star w).re

theorem norm_mix (z w : ℂ) (t : ℝ) :
    Complex.normSq (z - (t : ℂ) * w) =
      Complex.normSq z - 2 * t * cross z w + t ^ 2 * Complex.normSq w := by
  simp [cross, Complex.normSq_apply]
  ring

variable {n : ℕ}

def moment (T : ℝ) (f : Fin n → Test) (P : ℂ → ℂ → ℝ) : ℝ :=
  ∑ ρ ∈ cutoff T, ∑ i, (zeroMult ρ : ℝ) * (f i).w ρ * P ((f i).Y ρ) ((f i).R ρ)

def yy (z _ : ℂ) : ℝ := Complex.normSq z
def rr (_ w : ℂ) : ℝ := Complex.normSq w
def mixed (t : ℝ) (z w : ℂ) : ℝ := Complex.normSq (z - (t : ℂ) * w)

theorem moment_identity (T t : ℝ) (f : Fin n → Test) :
    moment T f (mixed t) =
      moment T f yy - 2 * t * moment T f cross + t ^ 2 * moment T f rr := by
  simp only [moment, mixed, yy, rr, norm_mix, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def Covers (T : ℝ) (f : Fin n → Test) : Prop :=
  ∀ ρ ∈ cutoff T, 1 ≤ ∑ i, (f i).w ρ

theorem covered_charge {T t : ℝ} (ht : 1 ≤ t) {f : Fin n → Test} (hc : Covers T f)
    (ρ : ℂ) (hρ : ρ ∈ cutoff T) :
    price t * ((zeroMult ρ : ℝ) ^ 2 - zeroMult ρ) -
        2 * (price t - 1) * ((zeroMult ρ : ℝ) - 1) ≤
      ∑ i, (zeroMult ρ : ℝ) * (f i).w ρ * mixed t ((f i).Y ρ) ((f i).R ρ) := by
  let m : ℝ := zeroMult ρ
  let q := price t * (m ^ 2 - m) - 2 * (price t - 1) * (m - 1)
  have hm : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  have hq : 0 ≤ q := by
    have hx : m = 1 ∨ 2 ≤ m := by
      rcases (show 1 ≤ zeroMult ρ from multiplicity_pos hρ).eq_or_lt with h|h
      · left
        dsimp [m]
        exact_mod_cast h.symm
      · right
        dsimp [m]
        exact_mod_cast (show 2 ≤ zeroMult ρ by omega)
    rcases hx with h|h
    · simp [q, h]
    · have hp := one_le_price ht
      have hb : 0 ≤ (m - 1) * (price t * (m - 2) + 2) :=
        mul_nonneg (sub_nonneg.mpr hm) (by
          have : 0 ≤ price t := by linarith
          have : 0 ≤ m - 2 := by linarith
          positivity)
      unfold q
      linarith only [hb]
  refine le_trans (show q ≤ _ from le_mul_of_one_le_right hq (hc ρ hρ)) ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := charge_order ht (multiplicity_pos hρ)
    ((f i).Y ρ - (t : ℂ) * (f i).R ρ) (fun h => by
      rw [Test.subtract]
      exact residual_at_multiple (f i).normalized (f i).pos ht (f i).large _
        (mem_cutoff.mp hρ).1 h)
  unfold mixed
  dsimp [q, m]
  linarith only [mul_le_mul_of_nonneg_right hi ((f i).nonneg ρ)]

theorem covered_collision_of_RH (hRH : RiemannHypothesis) {T t : ℝ} (ht : 1 ≤ t)
    {f : Fin n → Test} (hc : Covers T f) :
    price t * ((actualCollision T : ℝ) - Ncount 0 T) ≤
      moment T f yy - 2 * t * moment T f cross + t ^ 2 * moment T f rr +
      2 * (price t - 1) * ((Ncount 0 T : ℝ) - N0star 0 T) := by
  have hd : (N0star 0 T : ℝ) ≤ (cutoff T).card := by
    exact_mod_cast (distinctCritical_le_distinctOrdinates T).trans Finset.card_image_le
  have ha := mul_le_mul_of_nonneg_left (sub_le_sub_left hd (Ncount 0 T : ℝ))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (one_le_price ht)))
  rw [← moment_identity]
  refine le_trans ?_ (add_le_add_right ha _)
  rw [← sub_le_iff_le_add, diagonal_sq hRH T, count_eq_sum]
  simp only [Nat.cast_sum, Nat.cast_pow, moment]
  have h := sum_le_sum (s := cutoff T) (covered_charge ht hc)
  simpa only [sum_sub_distrib, ← mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/--
info: 'RiemannResearch.Analysis.Xu.covered_collision_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covered_collision_of_RH

end RiemannResearch.Analysis.Xu
