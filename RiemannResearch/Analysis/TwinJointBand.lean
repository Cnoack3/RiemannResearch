import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.OrdinateTailInterpolation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Joint Gram surplus with both input rows supplied by a localized zero band

Source: the user's inverse Mellin–Fourier problem. The actual band error
comes from PrimorialProjection. The cutoff between the prime response
and all nonprime responses avoids a separate leakage approximation.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TwinJointGram
open TwinDivisorProgressions OrdinateRigidity

theorem nonprime_half {n : ℕ} (hn : 1 < n) (hp : ¬n.Prime) :
    2 * Λ n ≤ Real.log n := by
  by_cases hz : Λ n = 0
  · rw [hz,mul_zero]
    exact Real.log_nonneg (by exact_mod_cast hn.le)
  obtain ⟨p,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hz)
  have hk' : k ≠ 1 := by
    intro he
    apply hp
    simpa only [he,pow_one] using hq
  have hv : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hq,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (by exact_mod_cast hq.one_lt.le))

/-- Input from a single band, with no prime test in the definition. -/
def channel (X h n : ℕ) : ℝ :=
  if 3 * Real.log (n+h : ℕ) / 4 < 1 - PrimorialProjection.band X (n+h)
    then Real.log (n+h : ℕ) else 0

theorem channel_eq :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ioc X (2 * X), ∀ h : ℕ, h ≤ 2 →
      channel X h n = logMask h n := by
  obtain ⟨C,hC,hb⟩ := PrimorialProjection.band_error
  filter_upwards [eventually_ge_atTop (16:ℕ),log_top.eventually
    (eventually_gt_atTop (4*C))] with X hx hl
  intro n hn h hh
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hu : (0 : ℝ) < X := by linarith
  have he := (abs_le.mp (hb X hx (n+h) (by omega) (by omega)))
  have hs := div_le_self hC hx'
  have hlog : 4*C < Real.log (n+h : ℕ) := lt_of_lt_of_le hl
    (Real.log_le_log hu (by exact_mod_cast (show X ≤ n+h by omega)))
  unfold channel logMask mask
  by_cases hp : (n+h).Prime
  · have ha := vonMangoldt_apply_prime hp
    rw [if_pos (by linarith only [he.2,hs,hlog,ha] :
      3 * Real.log (n+h : ℕ) / 4 < 1 - PrimorialProjection.band X (n+h)),
      if_pos hp,one_mul,ha]
  · have ha := nonprime_half (by omega) hp
    rw [if_neg (by linarith only [he.1,hs,hlog,ha] :
      ¬ 3 * Real.log (n+h : ℕ) / 4 < 1 - PrimorialProjection.band X (n+h)),
      if_neg hp,zero_mul]

def bandSum (X n : ℕ) := channel X 0 n + channel X 2 n

def bandGain (X : ℕ) := entry X (bandSum X) (bandSum X) -
  entry X (channel X 0) (channel X 0) - entry X (channel X 2) (channel X 2)

theorem gain_exact :
    ∀ᶠ X : ℕ in atTop, bandGain X = 2 * correctedSurplus X := by
  filter_upwards [cutoff_le,channel_eq] with X hd h
  rw [correctedSurplus_exact (hd.1.trans (Nat.le_succ _)),← log_entry]
  unfold bandGain entry
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [bandSum,h n hn 0 (by decide),h n hn 2 le_rfl]
  ring

theorem band_max :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℝ,
      IsGreatest (attainable H X (logMask 0) (logMask 2)) (bandGain X) := by
  filter_upwards [cutoff_le,gain_exact] with X hd he
  intro H
  rw [he]
  exact max_corrected (hd.1.trans (Nat.le_succ _)) H

theorem gain_iff_twins :
    (∃ᶠ X : ℕ in atTop, 0 < bandGain X) ↔
      (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime) := by
  rw [tp06_iff_corrected_positive]
  constructor
  · intro h
    refine (h.and_eventually gain_exact).mono fun X hx => ?_
    obtain ⟨hp,he⟩ := hx
    rw [correctedSurplus] at he
    linarith only [hp,he]
  · intro h
    refine (h.and_eventually gain_exact).mono fun X hx => ?_
    obtain ⟨hp,he⟩ := hx
    rw [correctedSurplus] at he
    linarith only [hp,he]

end RiemannResearch.Analysis.TwinJointGram
