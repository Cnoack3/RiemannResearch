import RiemannResearch.Analysis.FMZSievedBands
import RiemannResearch.Analysis.FMZTwinDiagonal
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.FMZCopySampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective signed comparison for the distinct-ordinate test
Source: FMZ · Haar · Primes, equal-heights. Arithmetic input is Chebyshev's
upper bound for single primes. No conjectural pair asymptotic is used.
-/

noncomputable section
open Zeta23 Finset Filter
namespace RiemannResearch.Analysis.FMZSampling
open ActualZeroOrdinate FMZBands PrimeWordSampling

theorem marginal {X : ℕ} (hx : 2 ≤ X) {d : ℕ} (hd : d ≤ 2) :
    (∑ n ∈ block X, primeBit (n+d)) ≤ Real.log 4 * (3 * X) / Real.log X := by
  have h1 : (1:ℝ) < X := by exact_mod_cast hx
  have hlog := Real.log_pos h1
  let S := (block X).image (fun n => n+d)
  have his (m : ℕ) (hm : m ∈ S) : X < m ∧ m ≤ 3 * X := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨a,b⟩ := mem_Ioc.mp hn
    omega
  have hi : Set.InjOn (fun n : ℕ => n+d) ↑(block X) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have he : (∑ n ∈ block X, primeBit (n+d)) = ∑ m ∈ S, primeBit m :=
    (sum_image hi).symm
  rw [he, le_div_iff₀ hlog, Finset.sum_mul]
  calc
    _ ≤ ∑ m ∈ S with m.Prime, Real.log m := by
      rw [sum_filter]
      refine sum_le_sum fun m hm => ?_
      unfold primeBit
      split
      · rw [one_mul]
        exact Real.log_le_log (by linarith) (Nat.cast_le.mpr (his m hm).1.le)
      · simp
    _ ≤ Chebyshev.theta ((3 * X : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨a,b⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(his m a).2⟩,b⟩
      · intro m hm _
        exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hm).2.pos)
    _ ≤ _ := by
      simpa using Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (3 * X))

def noise (X : ℕ) (e : ℝ) :=
  e * (2 * (Real.log 4 * (3 * X) / Real.log X)) + X * e^2

theorem sparse_noise {X : ℕ} (hx : 2 ≤ X) {e : ℝ} (he : 0 ≤ e) :
    e * (∑ n ∈ block X, (primeBit n + primeBit (n+2))) +
      ((block X).card : ℝ) * e^2 ≤ noise X e := by
  have hcard : (block X).card = X := by rw [block, Nat.card_Ioc]; omega
  rw [sum_add_distrib, hcard, noise, two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (marginal hx (d:=0) (by decide)) (marginal hx (d:=2) (by decide))) he) le_rfl

def discrepancy (X : ℕ) (T C : ℝ) :=
  C * X * (1 + Real.log (Real.log (3 * X))) / T

/-- A two-sided signed estimate. In particular discarding the nonnegative
integer gives a genuine lower bound, albeit with no strict positive surplus. -/
theorem signed_comparison (rh : RiemannHypothesis) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, 9 ≤ T →
      Real.log (T + 3) ≤ 4 * Real.log X →
      let B := A * Real.log (T + 3)
      ∀ M : ℝ, M = B ∨ cubicMass T ≤ (Ncount 0 T : ℝ) * M ^ 2 →
        |distinct X T - twinCount (block X)| ≤
          noise X (discrepancy X T C) + upper X T B M := by
  obtain ⟨C,hC,h⟩ := sieved_reading rh
  obtain ⟨A,hA,hw⟩ := window_bound
  refine ⟨C,A,hC,hA,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with X hX hx hlg
  intro T ht hT B M hm
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < (X:ℝ) := by positivity
  have hL : 1 ≤ Real.log X := hlg
  have hlog := Real.log_nonneg (hL.trans (Real.log_le_log hx0
    (by linarith : (X:ℝ) ≤ 3*X)))
  have hb : 0 ≤ B := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hm : cubicMass T ≤ (Ncount 0 T : ℝ) * M ^ 2 := by
    rcases hm with rfl | hmul
    · exact cubic_le (hw T (by linarith))
    · exact hmul
  have he (n : ℕ) (hn : X ≤ n) (hn' : n ≤ 3 * X) :
      |reading T n - primeBit n| ≤ discrepancy X T C := by
    have hz := hX T (.inr ht) hT n (by exact_mod_cast hn) (by exact_mod_cast hn')
    rw [← mul_sub, abs_mul, abs_of_pos ht0, mul_comm T] at hz
    exact (le_div_iff₀ ht0).mpr hz
  refine (distinct_error (by omega) ht0.le hb (hw T (by linarith)) ?_).trans
    (add_le_add (sparse_noise hx (e := discrepancy X T C) (by unfold discrepancy; positivity))
      (budget_le hx ht0 hb hm))
  intro n hn
  obtain ⟨a,b⟩ := mem_Ioc.mp hn
  exact ⟨he n (by omega) (by omega), he (n+2) (by omega) (by omega)⟩


theorem signed_floor {X : ℕ} {T E : ℝ}
    (h : |distinct X T - twinCount (block X)| ≤ E) :
    -E ≤ distinct X T ∧
    (E < 1 / 2 → (1 / 2 < distinct X T ↔ ∃ p ∈ block X, p.Prime ∧ (p+2).Prime)) := by
  exact ⟨by linarith [(abs_le.mp h).1, Nat.cast_nonneg (α := ℝ) (twinCount (block X))],
    fun he => half_iff (lt_of_le_of_lt h he)⟩

theorem threshold {T E : ℕ → ℝ}
    (he : ∀ᶠ j : ℕ in atTop, E j < 1 / 2)
    (h : ∀ᶠ j : ℕ in atTop,
      |distinct (2^j) (T j) - twinCount (block (2^j))| ≤ E j) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1 / 2 < distinct (2^j) (T j) := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 (h.and he)
  apply twins_iff_moments (M := M)
  intro j hj
  have hv := lt_of_le_of_lt (hm j hj).1 (hm j hj).2
  simpa only [block, dyadic, mul_comm (2 : ℕ) (2^j)] using hv

end RiemannResearch.Analysis.FMZSampling
