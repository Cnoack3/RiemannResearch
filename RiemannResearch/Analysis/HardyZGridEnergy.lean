import RiemannResearch.Analysis.HardyZMissedSlopes

/-!
# From capped slopes at zeta zeros to a grid of endpoint tests

Every estimate is finite. The energy error is linear in the largest
cell length, and has no dependence on the smallest cell or gap.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

variable {a b T h : ℝ}

def oddRows (T : ℝ) : Finset ℂ :=
  (cutoff T).filter fun ρ => ρ.re = 1 / 2 ∧ zeroMult ρ % 2 = 1

theorem oddRows_mono : Monotone oddRows := by
  intro a b hab ρ h
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
  obtain ⟨hz, h₀, ht⟩ := mem_cutoff.mp h₁
  exact Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, h₀, ht.trans hab⟩, h₂⟩

theorem oddRows_card (T : ℝ) : (oddRows T).card = reversals T := by
  rw [oddRows, Finset.card_filter, reversals]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hc : ρ.re = 1 / 2
  · simp only [hc, true_and, if_true]
    split <;> omega
  · rw [if_neg (fun h => hc h.1), if_neg hc]

def Weight.slopeMass (W : Weight) (B T : ℝ) :=
  ∑ ρ ∈ oddRows T, W.capped B ρ.im

theorem Weight.slopeMass_mono (W : Weight) (B : ℝ) : Monotone (W.slopeMass B) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (oddRows_mono hab)
    (fun ρ _ _ => le_min (sq_nonneg _) (sq_nonneg _))

theorem row_inj {s : Finset ℂ} (h : ∀ ρ ∈ s, ρ.re = 1 / 2) :
    Set.InjOn Complex.im ↑s := by
  intro ρ hρ z hz he
  exact Complex.ext ((h ρ hρ).trans (h z hz).symm) he

theorem Weight.slope_step (W : Weight) (B : ℝ) (hab : a < b) (hh : b - a ≤ h) :
    W.slopeMass B b - W.slopeMass B a ≤ B ^ 2 * W.hit a b +
      h * ∫ t in a..b, (W.errorDensity h t) ^ 2 := by
  let s := oddRows b \ oddRows a
  have hc (ρ : ℂ) (hρ : ρ ∈ s) : ρ.re = 1 / 2 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hρ).1).2.1
  have he : W.slopeMass B b - W.slopeMass B a =
      ∑ r ∈ s.image Complex.im, W.capped B r := by
    rw [Finset.sum_image (row_inj hc), sub_eq_iff_eq_add]
    exact (Finset.sum_sdiff (oddRows_mono hab.le)).symm
  rw [he]
  apply W.cell_slopes _ B hab hh
  · intro r hr
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hb
    obtain ⟨hz, h₀, ht⟩ := mem_cutoff.mp hm
    exact ⟨lt_of_not_ge fun hle =>
      ha (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, h₀, hle⟩, hp⟩), ht⟩
  · intro r hr
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hr
    have hz := (mem_cutoff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hρ).1).1).1.1
    have hs : sline ρ.im = ρ := Complex.ext ((sline_re _).trans (hc ρ hρ).symm) (sline_im _)
    simp only [F, hs, hz, zero_mul]
  · intro hs
    rw [Finset.card_image_of_injOn (row_inj hc)] at hs
    change (oddRows b \ oddRows a).card = 1 at hs
    rw [Finset.card_sdiff_of_subset (oddRows_mono hab.le), oddRows_card, oddRows_card] at hs
    have hp := pulse_pairs hab.le
    rw [← Nat.cast_sub (reversals_mono hab.le), hs] at hp
    norm_num at hp
    exact hp.symm

/-- Upper and lower bounds for the same integer detector. B is the
slope cap before squaring. It may vary with height. -/
theorem Grid.slope_bound (G : Grid T) (W : Weight) (B : ℝ)
    (hh : ∀ i < G.n, G.t (i + 1) - G.t i ≤ h) :
    W.slopeMass B (G.t G.n) - W.slopeMass B (G.t 0) ≤
      B ^ 2 * G.hits W + h * ∫ t in G.t 0..G.t G.n, (W.errorDensity h t) ^ 2 := by
  have he : (∑ i ∈ Finset.range G.n, ∫ t in G.t i..G.t (i + 1), (W.errorDensity h t) ^ 2) =
      ∫ t in G.t 0..G.t G.n, (W.errorDensity h t) ^ 2 := by
    have hg : Continuous (fun t => (W.errorDensity h t) ^ 2) := (W.cont_error h).pow 2
    have hp (n : ℕ) : (∑ i ∈ Finset.range n, ∫ t in G.t i..G.t (i + 1),
        (W.errorDensity h t) ^ 2) = ∫ t in G.t 0..G.t n, (W.errorDensity h t) ^ 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)]
    exact hp G.n
  unfold hits
  rw [← Finset.sum_range_sub (fun i => W.slopeMass B (G.t i)), ← he,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    W.slope_step B (G.step i (Finset.mem_range.mp hi)) (hh i (Finset.mem_range.mp hi))

theorem Grid.hits_nat (G : Grid T) (W : Weight) : ∃ n : ℕ, G.hits W = n := by
  refine ⟨∑ i ∈ Finset.range G.n, if W.hit (G.t i) (G.t (i + 1)) = 1 then 1 else 0, ?_⟩
  rw [hits, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases W.hit_binary (G.t i) (G.t (i + 1)) with h|h <;> simp [h]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.slope_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.slope_step

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.slope_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.slope_bound

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.hits_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.hits_nat

end RiemannResearch.Analysis.CriticalSignDetector
