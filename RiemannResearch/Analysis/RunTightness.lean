import RiemannResearch.Analysis.RunPrimeCriterion

/-!
# One-sided tightness on selected intervals

Allow an arbitrary constant depending on the desired exceptional fraction.
Even the intervals can depend on that fraction. A zero beyond the proposed
strip defeats every constant with the same positive frequency floor.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- Only the upper prime tail is charged. The constant must be fixed
before asking for an arbitrarily late and long interval. -/
def upperTail (b C : ℝ) (n : ℕ) : Prop :=
  sampled runMain n + C * Real.exp (runCenter n * b) * sampled runScale n <
    sampled runPrimeSum n

def TightAbove (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A K : ℕ, ∃ a N : ℕ,
    A ≤ a ∧ K < N ∧ runFraction (upperTail b C) a N < ε

private theorem tail_inclusion {b d : ℝ} (hd : b < d) (C : ℝ) :
    ∀ᶠ n in atTop, sampled runReading n < -Real.exp (runCenter n * d) → upperTail b C n := by
  have ht := Real.tendsto_exp_atTop.comp
    (runCenter_tendsto.atTop_mul_const (sub_pos.mpr hd))
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with n hn
  change C ≤ Real.exp (runCenter n * (d-b)) at hn
  have hl : C * Real.exp (runCenter n * b) ≤ Real.exp (runCenter n * d) := by
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : 0 < sampled runScale n := runScale_pos _ _
  intro h
  change (sampled runMain n - sampled runPrimeSum n) / sampled runScale n < _ at h
  rw [div_lt_iff₀ hs, neg_mul] at h
  unfold upperTail
  linarith only [h, mul_le_mul_of_nonneg_right hl hs.le]

/-- The density floor and the length threshold are independent of C.
Only the earliest starting point changes as C grows. -/
theorem tail_floor {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ C : ℝ, ∃ A : ℕ, ∀ a N : ℕ,
      A ≤ a → L ≤ N → c ≤ runFraction (upperTail b C) a N := by
  classical
  obtain ⟨d,hd₁,hd₂⟩ := exists_between hd
  obtain ⟨c,hc,L,hL⟩ := (both_prime_gaps (hb.trans hd₁.le) hd₂).1.positive_fraction
  refine ⟨c,hc,L,fun C => ?_⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp (tail_inclusion hd₁ C)
  refine ⟨A,fun a N ha hN => (hL a N hN).trans ?_⟩
  unfold runFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hl,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hi,hl,hA n (ha.trans hl) hp⟩

theorem tightAbove_iff_strip {b : ℝ} (hb : 0 ≤ b) :
    TightAbove b ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨c,hc,L,hL⟩ := tail_floor hb hd
    obtain ⟨C,_,hC⟩ := h c hc
    obtain ⟨A,hA⟩ := hL C
    obtain ⟨a,N,ha,hN,hx⟩ := hC A L
    exact hx.not_ge (hA a N ha hN.le)
  · intro hd ε hε
    refine ⟨1,one_pos,?_⟩
    have he : upperTail b 1 = upperPrimeOvershoot b := by
      funext n
      simp only [upperTail,one_mul,upperPrimeOvershoot]
    rw [he]
    exact (upper_overshoots_iff_strip hb).mpr hd ε hε

theorem tightAbove_zero_iff_RH : TightAbove 0 ↔ RiemannHypothesis := by
  rw [tightAbove_iff_strip le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms tail_floor
#print axioms tightAbove_iff_strip
#print axioms tightAbove_zero_iff_RH

end RiemannResearch.Analysis.PrimeRuns
