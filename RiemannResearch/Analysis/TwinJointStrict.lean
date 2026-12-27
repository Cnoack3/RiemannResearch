import RiemannResearch.Analysis.TwinJointFrequency
import RiemannResearch.Analysis.TwinJointVariation
import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.TwinDivisorCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Strict negativity below the frequency threshold, even on empty windows

Source: the joint Gram question. A genuine pair has unequal logarithms.
When there are no pairs, a single prime from Bertrand's theorem and its
even neighbour still enforce a variation cost.
-/
noncomputable section
open Finset Filter ArithmeticFunction
namespace RiemannResearch.Analysis.TwinJointGram
open OrdinateRigidity

theorem imbalance_pos {X : ℕ} {n : ℕ} (hn : n ∈ twinSites X) :
    0 < imbalance X := by
  obtain ⟨_,hp,hq⟩ := mem_filter.mp hn
  have ha : 0 < (n:ℝ) := by exact_mod_cast hp.pos
  have hh : logMask 0 n < logMask 2 n := by
    simp only [logMask,mask,Nat.add_zero,if_pos hp,if_pos hq,one_mul,
      vonMangoldt_apply_prime hp,vonMangoldt_apply_prime hq]
    exact Real.log_lt_log ha (by exact_mod_cast (show n < n+2 by omega))
  exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hh.ne)) (by norm_num))
    (single_le_sum (f := fun k => (logMask 0 k - logMask 2 k)^2/2)
      (fun _ _ => by positivity) hn)

theorem no_overlap_zero {X : ℕ} (h : ∀ n, n ∉ twinSites X) :
    entry X (logMask 0) (logMask 2) = 0 := by
  rw [log_entry,LogarithmicPrimePairs.primeOnlyBlock]
  apply sum_eq_zero
  intro n hn
  exact if_neg (fun ht => h n (mem_filter.mpr ⟨hn,ht⟩))

theorem exact_fit_cost {H : ℝ} {X : ℕ} (hx : 6 ≤ X)
    (s : Finset (TailIndex H)) (c : TailIndex H → ℝ)
    (h : ∀ n ∈ Ioc X (2 * X), synth s c n = logMask 0 n + logMask 2 n) :
    (X : ℝ) * Real.log X ≤ frequencyCost s c := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
  have ho := prime_mod_ne (d := 2) hp (by omega) (by omega)
  have h₃ : p + 1 ≤ 2 * X := by omega
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hz : synth s c (p+1) = 0 := by
    obtain ⟨ha,hb⟩ := masks_at_even (n := p+1) (by omega) (by omega)
    rw [h _ (mem_Ioc.mpr ⟨by omega,h₃⟩),logMask,logMask,ha,hb,zero_mul,zero_mul,add_zero]
  have hp' : Real.log X ≤ synth s c p := by
    rw [h _ (mem_Ioc.mpr ⟨h₁,h₂⟩)]
    have h0 : logMask 0 p = Real.log p := by simp [logMask,mask,hp,vonMangoldt_apply_prime]
    rw [h0]
    refine (Real.log_le_log hx' (by exact_mod_cast h₁.le)).trans
      (le_add_of_nonneg_right (mul_nonneg ?_ vonMangoldt_nonneg))
    unfold mask
    split <;> norm_num
  have ht := synth_lipschitz s c p (p+1)
  have ha := log_step (X := X) (k := 1) (m := p+1) (by omega) h₁
    (by omega) (by omega) le_rfl
  have hb : 0 ≤ frequencyCost s c :=
    sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) y.1.2.2.1.le
  have he := ht.trans (mul_le_mul_of_nonneg_left ha hb)
  rw [hz,sub_zero,Nat.cast_one,mul_one_div] at he
  rw [mul_comm,← le_div_iff₀ hx']
  exact hp'.trans ((le_abs_self _).trans he)

theorem strict_loss {H : ℝ} {X : ℕ} (hx : 6 ≤ X)
    (s : Finset (TailIndex H)) (c : TailIndex H → ℝ)
    (hc : frequencyCost s c ≤ (X : ℝ) * Real.log X / 7) :
    surplus X (logMask 0) (logMask 2) (synth s c) < 0 := by
  have he := slow_synthesis hx s c hc
  by_cases hh : ∃ n, n ∈ twinSites X
  · obtain ⟨n,hn⟩ := hh
    exact he.trans_lt (neg_neg_of_pos (imbalance_pos hn))
  have hem : ∀ n, n ∉ twinSites X := not_exists.mp hh
  have hi := joint_identity X (logMask 0) (logMask 2) (synth s c)
  rw [no_overlap_zero hem,mul_zero] at hi
  by_contra! hg
  have hfit : ∀ n ∈ Ioc X (2 * X), synth s c n = logMask 0 n + logMask 2 n := by
    intro n hn
    have hle := single_le_sum
      (f := fun i => (synth s c i - logMask 0 i - logMask 2 i)^2)
      (fun _ _ => sq_nonneg _) hn
    have hz : (synth s c n - logMask 0 n - logMask 2 n)^2 = 0 :=
      le_antisymm (by linarith only [hle,hg,hi]) (sq_nonneg _)
    have hv := sq_eq_zero_iff.mp hz
    linarith only [hv]
  have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  linarith only [exact_fit_cost hx s c hfit,hc,mul_pos hx' hl]

theorem fixed_negative {H : ℝ} (s : Finset (TailIndex H)) (c : TailIndex H → ℝ) :
    ∀ᶠ X : ℕ in atTop, surplus X (logMask 0) (logMask 2) (synth s c) < 0 := by
  filter_upwards [eventually_ge_atTop (6:ℕ),
    TwinDivisorProgressions.log_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (7*frequencyCost s c))] with X hx hl hc
  apply strict_loss hx
  have hX : (0:ℝ) ≤ X := Nat.cast_nonneg X
  change 7 * frequencyCost s c ≤ (X : ℝ) at hc
  change 1 ≤ Real.log X at hl
  linarith only [hc,mul_le_mul_of_nonneg_left hl hX]

end RiemannResearch.Analysis.TwinJointGram
