import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDivisorProgressions
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact maximization over actual high-ordinate columns

Source: user-provided joint Gram question. The block is open on the left and
closed on the right, with no truncation of the second endpoint.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TwinJointGram
open OrdinateRigidity TwinDivisorProgressions LogarithmicPrimePairs

def synth {H : ℝ} (s : Finset (TailIndex H)) (c : TailIndex H → ℝ) (n : ℕ) :=
  ∑ y ∈ s, c y * component y (Real.log n)

def attainable (H : ℝ) (X : ℕ) (a b : ℕ → ℝ) : Set ℝ :=
  {w | ∃ (s : Finset (TailIndex H)) (c : TailIndex H → ℝ),
    surplus X a b (synth s c) = w}

theorem fit_block (H : ℝ) (X : ℕ) (f : ℕ → ℝ) :
    ∃ (s : Finset (TailIndex H)) (c : TailIndex H → ℝ),
      ∀ n ∈ Ioc X (2 * X), synth s c n = f n := by
  let B := Ioc X (2 * X)
  let x : ↥B → ℝ := fun n => Real.log (n.val : ℝ)
  have hp (n : ↥B) : (0 : ℝ) < n.val := by
    exact_mod_cast (Nat.zero_le X).trans_lt (mem_Ioc.mp n.property).1
  have hx : Function.Injective x := by
    intro n m h
    apply Subtype.ext
    exact_mod_cast Real.log_injOn_pos (hp n) (hp m) h
  obtain ⟨s,c,h⟩ := interpolate H x hx (fun n => f n.val)
  exact ⟨s,c,fun n hn => h ⟨n,hn⟩⟩

/-- Attainment holds for every height floor, without a bound on the coefficients. -/
theorem max_tail (H : ℝ) (X : ℕ) (a b : ℕ → ℝ) :
    IsGreatest (attainable H X a b) (2 * entry X a b) := by
  constructor
  · obtain ⟨s,c,h⟩ := fit_block H X (fun n => a n + b n)
    refine ⟨s,c,?_⟩
    have he := joint_identity X a b (synth s c)
    have hz : (∑ n ∈ Ioc X (2 * X), (synth s c n - a n - b n)^2) = 0 :=
      sum_eq_zero fun n hn => by rw [h n hn]; ring
    rwa [hz,add_zero] at he
  · rintro w ⟨s,c,rfl⟩
    have he := joint_identity X a b (synth s c)
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) he.le

def logMask (h n : ℕ) := mask h n * Λ (n+h)

theorem log_entry (X : ℕ) :
    entry X (logMask 0) (logMask 2) = primeOnlyBlock X (2 * X) 2 := by
  unfold entry primeOnlyBlock
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;> simp [logMask,mask,hp,hq]

theorem max_corrected {X : ℕ} (hd : cutoff X ≤ X + 1) (H : ℝ) :
    IsGreatest (attainable H X (logMask 0) (logMask 2)) (2 * correctedSurplus X) := by
  rw [correctedSurplus_exact hd,← log_entry]
  exact max_tail _ _ _ _

theorem no_envelope_iff_tail (H : ℕ → ℝ) :
    (¬ ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, correctedSurplus X ≤ C * Real.log X) ↔
    ∃ᶠ X : ℕ in atTop, ∃ w ∈ attainable (H X) X (logMask 0) (logMask 2), 0 < w := by
  rw [← tp06_iff_no_log_envelope, tp06_iff_corrected_positive]
  have hh : ∀ᶠ X : ℕ in atTop,
      signedError X (cutoff X) + TwinPowerTransfer.leakage X < measured X ↔
        ∃ w ∈ attainable (H X) X (logMask 0) (logMask 2), 0 < w := by
    filter_upwards [cutoff_le] with X hd
    have hm := max_corrected (hd.1.trans (Nat.le_succ _)) (H X)
    rw [← sub_pos]
    change 0 < correctedSurplus X ↔ _
    constructor
    · exact fun h => ⟨_, hm.1, mul_pos (by norm_num) h⟩
    · rintro ⟨w,hw,hp⟩
      linarith only [hp,hm.2 hw]
  exact ⟨fun h => (h.and_eventually hh).mono fun _ hX => hX.2.mp hX.1,
    fun h => (h.and_eventually hh).mono fun _ hX => hX.2.mpr hX.1⟩

/-- On the logarithmic-envelope hypothesis even arbitrarily high exact
interpolation gives a maximum of zero, for every tail on the same blocks. -/
theorem envelope_max_zero (he : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    correctedSurplus X ≤ C * Real.log X) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℝ,
      IsGreatest (attainable H X (logMask 0) (logMask 2)) 0 := by
  have hn := mt tp06_iff_no_log_envelope.mp (not_not.mpr he)
  filter_upwards [cutoff_le,correctedSurplus_zero_of_not_twins hn] with X hd hx
  intro H
  simpa only [hx,mul_zero] using max_corrected (hd.1.trans (Nat.le_succ _)) H

end RiemannResearch.Analysis.TwinJointGram
