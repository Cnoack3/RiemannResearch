import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinJointGram
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A local constraint on the Gram surplus

Source: user-provided question on ruling out a logarithmic envelope.
Each actual pair pays for two different even sites. The algebra retains
the difference of the endpoint weights even at the limiting slope.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TwinJointGram

theorem three_site_identity (a x y z : ℝ) :
    (x - 2*a)^2 + y^2 + z^2 - 2*a^2 =
      (x - 6*a/7)^2 + (y - 5*a/7)^2 + (z - 3*a/7)^2 +
      (10*a/7) * (a/7 - (x-y)) + (6*a/7) * (3*a/7 - (x-z)) := by
  ring

theorem three_site_lower {u v x y z L : ℝ} (hL : 0 ≤ L)
    (hu : L ≤ u) (hv : L ≤ v) (h₁ : x - y ≤ L / 7) (h₂ : x - z ≤ 3 * L / 7) :
    2*u*v + (u-v)^2/2 ≤ (x-u-v)^2 + y^2 + z^2 := by
  let a := (u+v)/2
  have ha : L ≤ a := by unfold a; linarith
  have hp := hL.trans ha
  have ht : 0 ≤ (x-2*a)^2 + y^2 + z^2 - 2*a^2 := by
    rw [three_site_identity]
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (by linarith only [ha,h₁])))
      (mul_nonneg (by positivity) (by linarith only [ha,h₂]))
  unfold a at ht
  linarith only [ht]

def imbalance (X : ℕ) :=
  ∑ n ∈ twinSites X, (logMask 0 n - logMask 2 n)^2/2

theorem imbalance_nonneg (X : ℕ) : 0 ≤ imbalance X :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem site_log {X n : ℕ} (hx : 6 ≤ X) (hn : n ∈ twinSites X) :
    Real.log X ≤ logMask 0 n ∧ Real.log X ≤ logMask 2 n := by
  obtain ⟨hi,hp,hq⟩ := mem_filter.mp hn
  have hl := (mem_Ioc.mp hi).1
  have hh : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  simp only [logMask,mask,Nat.add_zero,if_pos hp,if_pos hq,one_mul,
    vonMangoldt_apply_prime hp,vonMangoldt_apply_prime hq]
  exact ⟨Real.log_le_log hh (by exact_mod_cast hl.le),
    Real.log_le_log hh (by exact_mod_cast (show X ≤ n + 2 by omega))⟩

theorem slow_loss {X : ℕ} (hx : 6 ≤ X) (f : ℕ → ℝ)
    (h : ∀ n ∈ twinSites X, f n - f (nextEven n) ≤ Real.log X / 7 ∧
      f n - f (otherEven X n) ≤ 3 * Real.log X / 7) :
    surplus X (logMask 0) (logMask 2) f ≤ -imbalance X := by
  let d := fun n => (f n - logMask 0 n - logMask 2 n)^2
  have heq : 2 * entry X (logMask 0) (logMask 2) =
      ∑ n ∈ twinSites X, 2 * logMask 0 n * logMask 2 n := by
    rw [entry,mul_sum,twinSites,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
      simp [logMask,mask,hp,hq,mul_assoc]
  have ht : 2 * entry X (logMask 0) (logMask 2) + imbalance X ≤
      ∑ n ∈ Ioc X (2 * X), d n := by
    refine le_trans ?_ (triple_sum_le hx d (fun i => sq_nonneg _))
    rw [heq,imbalance,← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨⟨hu,hv⟩,hw,hz⟩ := mate_masks hx hn
    obtain ⟨ha,hb⟩ := site_log hx hn
    obtain ⟨h₁,h₂⟩ := h n hn
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
    have hh := three_site_lower hl ha hb h₁ h₂
    simpa only [d,logMask,hu,hv,hw,hz,zero_mul,sub_zero] using hh
  have hi := joint_identity X (logMask 0) (logMask 2) f
  unfold d at ht
  linarith only [ht,hi]

end RiemannResearch.Analysis.TwinJointGram
