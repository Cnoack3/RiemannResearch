import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.TwinSquareMask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Two finite tests for the Prime Phases and Airy Sheet project.
The analytic estimates on the left remain independent obligations. -/
noncomputable section
open Filter Finset Zeta23
namespace RiemannResearch.Analysis
namespace WeightedHorizontalMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- No uniform upper bound on observation time is needed if the
error is below the floor of every fixed double zero. -/
theorem heat_exponential_envelope_iff :
    (∀ B : ℝ, 0 ≤ B → ∃ᶠ K in atTop, ∃ t : ℝ, 0 ≤ t ∧
      heatSquare t K - heatPeak (2*t) K < 4 * Real.exp (-t * B)) ↔
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro h H
    apply (defect_zero_iff (g := fun _ => 1) (fun _ => by norm_num) H).mp
    rw [defect_eq_sum]
    apply Finset.sum_eq_zero
    intro x hx
    have hm : actualOrdinateMultiplicity H x < 2 := by
      by_contra! hn
      obtain ⟨K, ⟨t, _, he⟩, hk⟩ :=
        ((h (x^2) (sq_nonneg x)).and_eventually (eventually_ge_atTop H)).exists
      exact (not_lt_of_ge (double_zero_floor t hk hx hn)) he
    have hz : actualOrdinateMultiplicity H x - 1 = 0 := by omega
    simp [hz]
  · intro h B _
    apply Eventually.frequently
    apply Eventually.of_forall
    intro K
    refine ⟨0, le_rfl, ?_⟩
    rw [heat_exact, (defect_zero_iff (g := amplitude 0)
      (fun _ => Real.exp_pos _) K).mpr (h K)]
    simp

end WeightedHorizontalMultiplicity
namespace OneOrdinate.MobiusScreen
open PrimeWordSampling

/-- Tunable double root on the negative vote axis. -/
def cubicVote (a v : ℝ) := v * (1 + a * (v - 1)) ^ 2

theorem cubic_at_negative_two : cubicVote (1/3) (-2) = 0 := by
  norm_num [cubicVote]

theorem cubic_gain (a v : ℝ) :
    cubicVote a v - v = a * v * (v-1) * (2 + a * (v-1)) := by
  unfold cubicVote
  ring

/-- The gain is nonnegative down to -5. Below that cutoff
the last term is a genuine tail cost. -/
theorem cubic_balance (v : ℝ) :
    9 * (cubicVote (1/3) v - v) =
      (-v) * (1-v) * max (v+5) 0 - (-v) * (1-v) * max (-5-v) 0 := by
  unfold cubicVote
  rcases le_total (-5) v with h|h
  · rw [max_eq_left (by linarith : 0 ≤ v+5), max_eq_right (by linarith : -5-v ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : v+5 ≤ 0), max_eq_left (by linarith : 0 ≤ -5-v)]
    ring

theorem cubic_mask_le {z u t p : ℕ} {L a : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : p + 2 ≤ t * t * t)
    (hnL : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 2) :
    cubicVote a (logVote z u L (squareMask y) p) ≤ primeBit (p+2) := by
  let v := logVote z u L (squareMask y) p
  have hv : v ≤ primeBit (p+2) := squareMask_vote_le_primeBit ht hu hL htL hn hnL hy
  change v * (1 + a * (v-1))^2 ≤ primeBit (p+2)
  rcases le_total v 0 with h|h
  · apply (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans
    unfold primeBit
    split <;> norm_num
  have hv1 : v ≤ 1 := by
    apply hv.trans
    unfold primeBit
    split <;> norm_num
  have hs : (1 + a * (v-1))^2 ≤ 1 := by
    have lo : -1 ≤ 1 + a * (v-1) := by nlinarith [mul_nonneg ha h]
    have hi : 1 + a * (v-1) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  exact (mul_le_of_le_one_right h hs).trans hv

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Each of three distinct prime factors is charged once. -/
theorem triple_charge {a b c u : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hau : a ≤ u) (hbu : b ≤ u) (hcu : c ≤ u) :
    factorCharge u (a * b * c) =
      3 * Real.log u - Real.log (a * b * c : ℕ) := by
  have hs : (band 1 u).filter (fun q => q ∣ a*b*c) = {a,b,c} := by
    ext q
    simp only [band, mem_filter, mem_Ioc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hq⟩, hd⟩
      rw [hq.dvd_mul, hq.dvd_mul] at hd
      rcases hd with (h|h)|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hb).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hc).mp h))
    · rintro (rfl|rfl|rfl)
      · exact ⟨⟨⟨ha.one_lt,hau⟩,ha⟩, dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
      · exact ⟨⟨⟨hb.one_lt,hbu⟩,hb⟩, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
      · exact ⟨⟨⟨hc.one_lt,hcu⟩,hc⟩, dvd_mul_left _ _⟩
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb.pos
  have hc' : 0 < (c : ℝ) := Nat.cast_pos.mpr hc.pos
  rw [factorCharge, hs, sum_insert (by simp [hab,hac]), sum_insert (by simp [hbc]),
    sum_singleton, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) hc'.ne',
    Real.log_mul ha'.ne' hb'.ne']
  ring

/-- The coefficient depends on n, u and L only, not on its factorization. -/
theorem adaptive_triple_zero {a b c u p z : ℕ} {L : ℝ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hau : a ≤ u) (hbu : b ≤ u) (hcu : c ≤ u)
    (he : p+2 = a*b*c) (hm : μ (p+2) = -1)
    (hl : 0 < L) (hd : L ≤ 3 * Real.log u - Real.log (p+2 : ℕ)) :
    cubicVote (L / (3 * Real.log u - Real.log (p+2 : ℕ)))
      (logVote z u L (squareMask (fun _ => 1)) p) = 0 := by
  classical
  have hD := lt_of_lt_of_le hl hd
  have hC : factorCharge u (p+2) = 3 * Real.log u - Real.log (p+2 : ℕ) := by
    rw [he]
    exact triple_charge ha hb hc hab hac hbc hau hbu hcu
  rw [logVote_squareMask]
  by_cases hs : ∃ k : ℕ, p+2 = k*k
  · simp [squareMask, hs, cubicVote]
  by_cases hz : hits z p = 0
  · simp only [squareMask, if_neg hs, logVote, if_pos hz, logReading, hC, hm,
      Int.cast_neg, Int.cast_one, one_mul, cubicVote]
    generalize 3 * Real.log u - Real.log (p+2 : ℕ) = D at hD ⊢
    have hzero : 1 + L / D * ((1 - D / L) * (1 - (-1)) / 2 - 1) = 0 := by
      field_simp
      <;> ring
    rw [hzero]
    ring
  · simp [squareMask, hs, logVote, hz, cubicVote]

theorem twins_of_cubic_credit (y : ℝ → ℕ → ℝ)
    (z u t : ℝ → ℕ) (L : ℝ → ℝ) (a : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop,
      2 ≤ t x ∧ 0 < u x ∧ 0 < L x ∧
      L x ≤ Real.log (u x) - Real.log (t x) ∧
      (∀ p ∈ primeRows x, p + 2 ≤ t x * t x * t x) ∧
      (∀ p ∈ primeRows x, L x ≤ 3 * Real.log (u x) - Real.log (p + 2 : ℕ)) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      (∀ p ∈ primeRows x, 0 ≤ a x p ∧ a x p ≤ 2) ∧
      0 < credit x (fun p => cubicVote (a x p)
        (logVote (z x) (u x) (L x) (squareMask (y x)) p))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply frequent_surplus (fun x p => cubicVote (a x p)
    (logVote (z x) (u x) (L x) (squareMask (y x)) p))
  apply h.mono
  rintro x ⟨ht, hu, hL, htL, hn, hnL, hy, ha, hp⟩
  apply lt_of_le_of_lt _ hp
  unfold cost
  apply Finset.sum_nonpos
  intro p hmem
  exact max_le (sub_nonpos.mpr
    (cubic_mask_le ht hu hL htL (hn p hmem) (hnL p hmem) (hy p hmem) (ha p hmem).1 (ha p hmem).2)) le_rfl

end OneOrdinate.MobiusScreen
end RiemannResearch.Analysis
