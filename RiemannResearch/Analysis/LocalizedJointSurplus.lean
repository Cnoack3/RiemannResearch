import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.TwinJointGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A real translated synthesis for the joint surplus

Source: user-provided TP-06 Gram question. This uses the modulus-one
localized readings with an additional diagonal filter removing proper
prime powers. It gives no positive lower bound for the twin count.
-/
noncomputable section
open Filter Finset
open scoped ContDiff
namespace RiemannResearch.Analysis.LocalizedJointSurplus
open LocalizedTwins CalibratedTwins TwinJointGram

open scoped Classical in
def screened (r : ℕ → ℝ) (n : ℕ) : ℝ := if Valid n then r n else 0

def joint (r : ℕ → ℝ) (n : ℕ) : ℝ := screened r n + screened r (n + 2)

theorem screen_error (r : ℕ → ℝ) (X n : ℕ)
    (h : Valid n → |r n - indicator n| ≤ 1 / (8 * (X : ℝ))) :
    |screened r n - indicator n| ≤ 1 / (8 * (X : ℝ)) := by
  unfold screened
  split
  · exact h ‹_›
  · next hn =>
    have hp : ¬ n.Prime := fun hp => hn ⟨hp.one_lt, fun _ => hp⟩
    simp only [indicator, if_neg hp, sub_zero, abs_zero]
    positivity

theorem joint_bounds {X : ℕ} (hX : 0 < X) (r : ℕ → ℝ)
    (h : ∀ n, X < n → n ≤ 2 * X + 2 → Valid n →
      |r n - indicator n| ≤ 1 / (8 * (X : ℝ))) :
    2 * (CalibratedTwins.count (Ioc X (2 * X)) : ℝ) - 1 / (16 * (X : ℝ)) ≤
        surplus X (mask 0) (mask 2) (joint r) ∧
      surplus X (mask 0) (mask 2) (joint r) ≤ 2 * (CalibratedTwins.count (Ioc X (2 * X)) : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have he : entry X (mask 0) (mask 2) = (CalibratedTwins.count (Ioc X (2 * X)) : ℝ) := by
    simpa [entry, mask, score, indicator] using score_exact (Ioc X (2 * X))
  have hi := joint_identity X (mask 0) (mask 2) (joint r)
  rw [he] at hi
  let e (n : ℕ) := (joint r n - mask 0 n - mask 2 n)^2
  have hsum : (∑ n ∈ Ioc X (2 * X), e n) ≤ 1 / (16 * (X : ℝ)) := by
    calc
      _ ≤ ∑ _n ∈ Ioc X (2 * X), (1 / (4 * (X : ℝ)))^2 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
        have ha := screen_error r X n (h n h1 (by omega))
        have hb := screen_error r X (n+2) (h (n+2) (by omega) (by omega))
        have hh : |joint r n - mask 0 n - mask 2 n| ≤ 1 / (4 * (X : ℝ)) := by
          rw [show joint r n - mask 0 n - mask 2 n =
            (screened r n - indicator n) + (screened r (n+2) - indicator (n+2)) by
              simp only [joint, mask, Nat.add_zero, indicator]; ring]
          refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
          field_simp
          norm_num
        unfold e
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * X - X = X by omega]
        field_simp
        ring
  have hnn : 0 ≤ ∑ n ∈ Ioc X (2 * X), e n := sum_nonneg fun n _ => sq_nonneg _
  change surplus X (mask 0) (mask 2) (joint r) + (∑ n ∈ Ioc X (2 * X), e n) = _ at hi
  constructor <;> linarith

theorem localized_bounds {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop,
      2 * (CalibratedTwins.count (Ioc X (2 * X)) : ℝ) - 1 / (16 * (X : ℝ)) ≤
        surplus X (mask 0) (mask 2) (joint (reading (height X) (kernel φ X))) ∧
      surplus X (mask 0) (mask 2) (joint (reading (height X) (kernel φ X))) ≤
        2 * (CalibratedTwins.count (Ioc X (2 * X)) : ℝ) := by
  filter_upwards [all_jumps hf hs h0, eventually_ge_atTop 1] with X hj hX
  apply joint_bounds hX
  intro n hn hno hv
  rw [← jump_indicator hv]
  exact hj n hn hno

theorem localized_iff {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop,
      0 < surplus X (mask 0) (mask 2) (joint (reading (height X) (kernel φ X))) ↔
        ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
  filter_upwards [localized_bounds hf hs h0, eventually_ge_atTop 1] with X hb hX
  constructor
  · intro h
    exact (prime_entry_iff X).mp (entry_pos X _ _ _ h)
  · rintro ⟨n, hn, hp, hq⟩
    have hc : 0 < CalibratedTwins.count (Ioc X (2 * X)) :=
      Finset.card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, hp, hq⟩⟩
    have hc' : (1 : ℝ) ≤ CalibratedTwins.count (Ioc X (2 * X)) := by
      exact_mod_cast (show 1 ≤ CalibratedTwins.count (Ioc X (2 * X)) from hc)
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have he : 1 / (16 * (X : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < 16 * (X : ℝ))]
      linarith
    exact lt_of_lt_of_le (by linarith) hb.1

end RiemannResearch.Analysis.LocalizedJointSurplus
