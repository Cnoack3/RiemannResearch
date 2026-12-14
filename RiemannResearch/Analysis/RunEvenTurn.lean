import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunLogCost
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunPrimeCriterion
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Signed products of successive prime increments

At even centers take minus the product of the incoming and outgoing
increments. Its negative part costs at most a quarter of the squared
difference of the two odd neighbors. These neighbors both have slope
four. An off-strip zero forces exponentially deep valleys with bounded
gaps, giving an exponential lower bound on the signed block average.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- The sum counts each odd-even-odd triple by its center. -/
def evenTurn (b : ℝ) (n : ℕ) : ℝ :=
  if 2 ∣ n then
    (stripReading b (n-1) - stripReading b n) *
    (stripReading b (n+1) - stripReading b n)
  else 0

theorem evenTurn_identity (b : ℝ) {n : ℕ} (hn : 2 ∣ n) :
    4 * evenTurn b n =
      (stripReading b (n-1) + stripReading b (n+1) - 2 * stripReading b n)^2 -
      (stripReading b (n+1) - stripReading b (n-1))^2 := by
  rw [evenTurn, if_pos hn]
  ring

private theorem odd_bracket {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ¬ 2 ∣ n → 0 ≤ stripReading b n ∧ stripReading b n ≤ 1 := by
  have ht := band_of_checked (by norm_num) checkedBelow_evenGrid
    (J := 4) (by norm_num) (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [ht] with n hn ho
  have hs : runSlope n ≤ 4 := by
    simp [runSlope, Nat.factorization_eq_zero_of_not_dvd ho]
  obtain ⟨hl,hu⟩ := abs_lt.mp (hn hs)
  have he : Real.exp (-(runCenter n * b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ((Nat.cast_nonneg n).trans (le_runCenter n)) hb))
  unfold stripReading
  exact ⟨mul_nonneg (Real.exp_pos _).le (by linarith only [hl]),
    (mul_le_mul_of_nonneg_left (show sampled runReading n ≤ 1 by linarith only [hu])
      (Real.exp_pos _).le).trans (by rw [mul_one]; exact he)⟩

/-- A signed lower bound at every sufficiently late start, with a single
density constant and length threshold. The exponent d may approach the
gap between the displacement and the proposed strip from below. -/
theorem evenTurn_floor {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (hgap : b + d < maximalDisplacement) :
    ∃ p : ℝ, 0 < p ∧ ∃ A K : ℕ, ∀ a L : ℕ, A ≤ a → K ≤ L →
      p * (L:ℝ) * Real.exp ((a:ℝ) * d)^2 ≤
        (∑ n ∈ Finset.Ico a (a+L), evenTurn b n) + (L:ℝ) / 4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (odd_bracket hb)
  let P := fun n : ℕ => N + 1 ≤ n ∧ stripReading b n < -Real.exp ((n:ℝ)*d)
  have hg : BoundedGaps P := by
    apply (both_prime_gaps (add_nonneg hb hd.le) hgap).1.eventually_mono
    filter_upwards [eventually_ge_atTop (N+1)] with n hn hv
    refine ⟨hn,?_⟩
    unfold stripReading
    refine (mul_lt_mul_of_pos_left hv (Real.exp_pos (-(runCenter n*b)))).trans_le ?_
    rw [mul_neg, ← Real.exp_add, neg_le_neg_iff, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (le_runCenter n) hd.le]
  obtain ⟨p,hp,K,hK⟩ := hg.positive_fraction
  refine ⟨p,hp,N+1,K+1,?_⟩
  intro a L ha hL
  have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : p * (L:ℝ) ≤ (runCount P a L : ℝ) :=
    (le_div_iff₀ hpos).mp (hK a L (by omega))
  let y := Real.exp ((a:ℝ)*d)
  let w := fun n : ℕ => if a ≤ n then evenTurn b n + 1/4 else y^2
  have hw (n : ℕ) : 0 ≤ w n := by
    dsimp only [w]
    split
    · rename_i han
      by_cases he : 2 ∣ n
      · obtain ⟨hl,hl'⟩ := hN (n-1) (by omega) (by omega)
        obtain ⟨hr,hr'⟩ := hN (n+1) (by omega) (by omega)
        have hs := mul_nonneg
          (show 0 ≤ 1 - (stripReading b (n+1) - stripReading b (n-1)) by linarith)
          (show 0 ≤ 1 + (stripReading b (n+1) - stripReading b (n-1)) by linarith)
        linarith only [hs, evenTurn_identity b he,
          sq_nonneg (stripReading b (n-1) + stripReading b (n+1) - 2 * stripReading b n)]
      · rw [evenTurn, if_neg he]
        norm_num
    · exact sq_nonneg _
  have hit (n : ℕ) (hn : P n) : y^2 ≤ w n := by
    dsimp only [w]
    split
    · rename_i han
      obtain ⟨hn',hv⟩ := hn
      have he : 2 ∣ n := by
        by_contra ho
        exact (hN n (by omega) ho).1.not_gt (hv.trans (neg_lt_zero.mpr (Real.exp_pos _)))
      have hy : 0 < y := Real.exp_pos _
      have hle : y ≤ Real.exp ((n:ℝ)*d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) hd.le)
      have hl := (hN (n-1) (by omega) (by omega)).1
      have hr := (hN (n+1) (by omega) (by omega)).1
      rw [evenTurn, if_pos he, sq]
      refine le_trans ?_ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/4))
      exact mul_le_mul (by linarith only [hle,hv,hl]) (by linarith only [hle,hv,hr])
        hy.le (by linarith only [hle,hv,hl,hy])
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg y)).trans
    ((runCount_charge hw hit a L).trans_eq ?_)
  calc
    _ = ∑ n ∈ Finset.Ico a (a+L), (evenTurn b n + 1/4) :=
      Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Ico.mp hn).1
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul]
      ring

/-- One upper bound for a signed mean suffices. The sum may have
cancellations and need only be bounded on selected intervals. -/
theorem evenTurn_iff_strip {b : ℝ} (hb : 0 ≤ b) :
    (∃ M : ℝ, ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), evenTurn b n) ≤ M * (L:ℝ)) ↔
      maximalDisplacement ≤ b := by
  constructor
  · rintro ⟨M,hM⟩
    by_contra! h
    obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr h)
    obtain ⟨p,hp,A,K,hfloor⟩ := evenTurn_floor hb hd (by linarith only [hd'])
    have ht := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop
      (max 1 ((M + 1/4) / p))))
    obtain ⟨a,L,ha,hL,hs⟩ := hM (A+N) K
    have hx : max 1 ((M + 1/4) / p) < Real.exp ((a:ℝ)*d) := hN a (by omega)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
    have hy : M + 1/4 < Real.exp ((a:ℝ)*d)^2 * p := by
      apply (div_lt_iff₀ hp).mp
      exact h₂.trans_le (by nlinarith only [h₁])
    have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [mul_lt_mul_of_pos_right hy hpos, hs, hfloor a L (by omega) hL.le]
  · intro hd
    refine ⟨1, fun A K => ?_⟩
    obtain ⟨a,ha,hs⟩ := (prime_difference_small hb hd 0 1 one_pos).after A (K+2)
    refine ⟨a+1,K+1,by omega,by omega,?_⟩
    calc
      _ ≤ ∑ _n ∈ Finset.Ico (a+1) (a+1+(K+1)), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
        rw [evenTurn]
        split
        · have h₁ := hs (n-1) (by omega) (by omega)
          have h₂ := hs n (by omega) (by omega)
          change |stripReading b (n-1+1) - stripReading b (n-1)| < 1 at h₁
          change |stripReading b (n+1) - stripReading b n| < 1 at h₂
          rw [show n-1+1 = n by omega, abs_sub_comm] at h₁
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact (mul_le_mul h₁.le h₂.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · exact zero_le_one
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul, mul_one, one_mul]

theorem evenTurn_iff_RH :
    (∃ M : ℝ, ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), evenTurn 0 n) ≤ M * (L:ℝ)) ↔ RiemannHypothesis := by
  rw [evenTurn_iff_strip le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

/-- Unconditionally the omitted products tend uniformly to zero when
one keeps only multiples of the symbolic period 2^(2^199-1). -/
theorem evenTurn_localization (e : ℕ) (he : e = 199) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ 2 ^ (2 ^ e - 1) ∣ n → |evenTurn 0 n| ≤ ε^2 := by
  have hj : 2 * ((3 + e : ℕ) : ℝ) + 3 / 4 ≤ (1007 / 50 : ℝ) ^ 2 := by
    rw [he]; norm_num
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (band_of_checked (by norm_num) checkedBelow_evenGrid hj (half_pos hε))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn hmiss
  rw [evenTurn]
  split
  · rename_i hn₂
    have hc := hN n (by omega) (le_of_not_gt fun h => hmiss (largeSlope_dvd h))
    have hs (k : ℕ) (hk : ¬ 2 ∣ k) (hk' : N ≤ k) :
        |stripReading 0 k - stripReading 0 n| ≤ ε := by
      have h4 : runSlope k = 4 := by
        simp [runSlope, Nat.factorization_eq_zero_of_not_dvd hk]
      obtain ⟨hl,hu⟩ := abs_lt.mp (hN k hk' (by omega))
      obtain ⟨hl',hu'⟩ := abs_lt.mp hc
      simp only [stripReading, mul_zero, neg_zero, Real.exp_zero, one_mul]
      exact abs_le.mpr ⟨by linarith only [hl,hu'], by linarith only [hu,hl']⟩
    rw [abs_mul, sq]
    exact mul_le_mul (hs (n-1) (by omega) (by omega)) (hs (n+1) (by omega) (by omega))
      (abs_nonneg _) hε.le
  · rw [abs_zero]
    exact sq_nonneg _

/-- Only one residue class needs an arithmetic bound. The normalization
is still the length of the original interval. -/
theorem sparse_evenTurn_iff_RH (e : ℕ) (he : e = 199) :
    (∃ M : ℝ, ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), if 2 ^ (2 ^ e - 1) ∣ n then evenTurn 0 n else 0)
        ≤ M * (L:ℝ)) ↔ RiemannHypothesis := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (evenTurn_localization e he one_pos)
  let w := fun n : ℕ => if 2 ^ (2 ^ e - 1) ∣ n then evenTurn 0 n else 0
  have hcmp (n : ℕ) (hn : N ≤ n) : |evenTurn 0 n - w n| ≤ 1 := by
    dsimp only [w]
    split
    · simp
    · rename_i h
      rw [sub_zero]
      simpa only [one_pow] using hN n hn h
  have transfer (f g : ℕ → ℝ) (h : ∀ n, N ≤ n → f n ≤ g n + 1)
      (hg : ∃ M : ℝ, ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
        (∑ n ∈ Finset.Ico a (a+L), g n) ≤ M * (L:ℝ)) :
      ∃ M : ℝ, ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
        (∑ n ∈ Finset.Ico a (a+L), f n) ≤ M * (L:ℝ) := by
    obtain ⟨M,hM⟩ := hg
    refine ⟨M+1, fun A K => ?_⟩
    obtain ⟨a,L,ha,hL,hs⟩ := hM (A+N) K
    refine ⟨a,L,by omega,hL,?_⟩
    calc
      _ ≤ ∑ n ∈ Finset.Ico a (a+L), (g n + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have := (Finset.mem_Ico.mp hn).1
        exact h n (by omega)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
          nsmul_eq_mul]
        linarith only [hs]
  rw [← evenTurn_iff_RH]
  exact ⟨transfer (evenTurn 0) w (fun n hn => by linarith only [(abs_le.mp (hcmp n hn)).2]),
    transfer w (evenTurn 0) (fun n hn => by linarith only [(abs_le.mp (hcmp n hn)).1])⟩

#print axioms evenTurn_localization
#print axioms sparse_evenTurn_iff_RH

#print axioms evenTurn_identity
#print axioms evenTurn_floor
#print axioms evenTurn_iff_strip
#print axioms evenTurn_iff_RH

end RiemannResearch.Analysis.PrimeRuns
