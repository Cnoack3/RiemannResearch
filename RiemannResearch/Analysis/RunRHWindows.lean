import RiemannResearch.Analysis.RunSlopeRecursion
import RiemannResearch.Analysis.RunDensityCriterion
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Locations and counts of flat prime windows under RH

The threshold in the starting position depends on the scale and tolerance.
Beyond it the estimates are simultaneous in the observation length and
the size of the requested window.
-/
noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

/-- A window of L readings controls every positive difference supported in it. -/
def flatPrimeWindow (C : ℝ) (a L : ℕ) : Prop :=
  ∀ n r : ℕ, a ≤ n → n + r + 1 < a + L →
    |runDifference (r+1) (sampled runReading) n| < 2^r * C

private theorem flat_of_band {C : ℝ} {a L : ℕ}
    (h : ∀ n : ℕ, a ≤ n → n < a+L → |sampled runReading n - 1/2| < C/2) :
    flatPrimeWindow C a L := by
  intro n r
  induction r generalizing n with
  | zero =>
    intro hn ht
    simp only [runDifference, pow_zero, one_mul]
    have h₀ := abs_lt.mp (h n hn (by omega))
    have h₁ := abs_lt.mp (h (n+1) (by omega) (by omega))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  | succ r ih =>
    intro hn ht
    rw [runDifference, pow_succ]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    have hsum := add_lt_add (ih (n+1) (by omega) (by omega)) (ih n hn (by omega))
    linarith only [hsum]

/-- Explicit centers include all odd multipliers and every other multiplier
whose reduced slope is small. -/
theorem rh_center_windows (hr : RiemannHypothesis) {e q : ℕ}
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, runSlope m ≤ 3+e →
      flatPrimeWindow C (q*m-q/2+1) (q-1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (band_of_limits (J := 3+e) (fun _ hj _ => prime_fixed_limit hr hj) (half_pos hc))
  let D : ℕ := 2 ^ (2 ^ e - 1)
  have hD : 0 < D := by unfold D; positivity
  have hd : q = 2 * D := by
    unfold D
    rw [← pow_succ', Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ e by positivity), hq]
  filter_upwards [eventually_ge_atTop (A+D)] with m hm hs
  have hy : m ≤ q*m := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have hdv : D ∣ q*m := by
    rw [hd]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply flat_of_band
  intro n hn ht
  apply hA n (by omega)
  by_contra! h
  have hv : D ∣ n := largeSlope_dvd h
  rcases lt_trichotomy n (q*m) with hlt | heq | hgt
  · have := Nat.le_of_dvd (show 0 < q*m-n by omega) (Nat.dvd_sub hdv hv)
    omega
  · rw [heq] at h
    exact (not_lt.mpr hs) ((largeSlope_scale hq m (by omega)).mp h)
  · have := Nat.le_of_dvd (show 0 < n-q*m by omega) (Nat.dvd_sub hv hdv)
    omega

theorem rh_odd_windows (hr : RiemannHypothesis) {e q : ℕ} (he : 1 ≤ e)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ t : ℕ in atTop, flatPrimeWindow C (q*(2*t+1)-q/2+1) (q-1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (rh_center_windows hr hq hc)
  filter_upwards [eventually_ge_atTop A] with t ht
  apply hA _ (by omega)
  have h : runSlope (2*t+1) = 4 := by simpa [runIndex] using runSlope_on 0 t
  omega

private theorem count_mono_rh {P Q : ℕ → Prop} {a N : ℕ}
    (h : ∀ n, a ≤ n → P n → Q n) : runCount P a N ≤ runCount Q a N := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨ht,hl,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨ht,hl,h n hl hp⟩

private theorem count_cover_rh {P Q : ℕ → Prop} {a N L : ℕ}
    (h : ∀ n, a+1 ≤ n → P n → ∃ m, n ≤ m ∧ m < n+L ∧ Q m) :
    runCount P (a+1) N ≤ runCount Q (a+1) (N+L-1) * L := by
  classical
  let S := (Finset.range (a+1+(N+L-1))).filter fun n => a+1 ≤ n ∧ Q n
  let T := (Finset.range (a+1+N)).filter fun n => a+1 ≤ n ∧ P n
  have hsub : T ⊆ (S ×ˢ Finset.range L).image (fun p => p.1 - p.2) := by
    intro n hn
    obtain ⟨ht,hl,hf⟩ := Finset.mem_filter.mp hn
    have hu := Finset.mem_range.mp ht
    by_contra hnot
    obtain ⟨m,hm,hm',hs⟩ := h n hl hf
    apply hnot
    apply Finset.mem_image.mpr
    refine ⟨(m,m-n), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), by dsimp; omega, hs⟩
    · dsimp; omega
  have hcount : T.card ≤ S.card * L := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_product, Finset.card_range] at h
  exact hcount

/-- Count failed centered windows on the reduced grid. -/
theorem rh_center_failures (hr : RiemannHypothesis) {e q : ℕ}
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ N k : ℕ, N ≤ q^k →
      (q-1) * runCount (fun m => ¬ flatPrimeWindow C (q*m-q/2+1) (q-1)) (a+1) N ≤
        N + (q-1)*(k+1) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (rh_center_windows hr hq hc)
  filter_upwards [eventually_ge_atTop A] with a ha
  intro N k hk
  apply le_trans _ (largeSlope_count_upper hq a N k hk)
  apply Nat.mul_le_mul_left
  exact count_mono_rh fun m hl hf => lt_of_not_ge fun hs => hf (hA m (by omega) hs)

/-- All starts, including those off the centered grid. Each exceptional
reading spoils at most L windows of length L. -/
theorem rh_window_failures (hr : RiemannHypothesis) {e q : ℕ}
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ L N k : ℕ, N+L-1 ≤ q^k →
      (q-1) * runCount (fun n => ¬ flatPrimeWindow C n L) (a+1) N ≤
        (N+L-1 + (q-1)*(k+1))*L := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (band_of_limits (J := 3+e) (fun _ hj _ => prime_fixed_limit hr hj) (half_pos hc))
  filter_upwards [eventually_ge_atTop A] with a ha
  intro L N k hk
  have hcount : runCount (fun n => ¬ flatPrimeWindow C n L) (a+1) N ≤
      runCount (fun n => 3+e < runSlope n) (a+1) (N+L-1) * L := by
    apply count_cover_rh
    intro n hl hf
    by_contra! h
    apply hf
    apply flat_of_band
    intro m hm hm'
    exact hA m (by omega) (h m hm hm')
  refine (Nat.mul_le_mul_left _ hcount).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right L (largeSlope_count_upper hq a _ k hk)

#print axioms rh_odd_windows
#print axioms rh_center_failures
#print axioms rh_window_failures

end RiemannResearch.Analysis.PrimeRuns
