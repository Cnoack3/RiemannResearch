import RiemannResearch.Analysis.TwinSignedRough

/-! A square and cube mask at the quartic cutoff. The test retains signed
Möbius credit. Its positivity on unbounded windows is a separate condition. -/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

/-- No primality test is needed for the base of the power. -/
def powerMask (y : ℕ → ℝ) (p : ℕ) : ℝ := by
  classical
  exact if ∃ q : ℕ, 2 ≤ q ∧ (p + 2 = q^2 ∨ p + 2 = q^3) then 0 else y p

theorem mask_keeps_prime {p : ℕ} (hp : (p + 2).Prime) (y : ℕ → ℝ) :
    powerMask y p = y p := by
  classical
  unfold powerMask
  apply if_neg
  rintro ⟨q,hq,h|h⟩
  · have hd : q ∣ p + 2 := by rw [h,pow_two]; exact dvd_mul_right _ _
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
    nlinarith
  · have hd : q ∣ p + 2 := by rw [h,pow_succ]; exact dvd_mul_left _ _
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
    have hs : 2 ≤ q^2 := by nlinarith
    rw [pow_succ] at h
    nlinarith

theorem masked_cost_zero {x : ℝ} {t u : ℕ} (z : ℕ) (y : ℕ → ℝ)
    (ht : 2 ≤ t) (htu : t < u) (hu : u ≤ t * t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ u * t * t)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z u (Real.log u - Real.log t) (powerMask y)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p hp
  apply le_antisymm _ (le_max_right _ _)
  by_contra! he
  have hb := hn p hp
  have hm : p + 2 ≤ u * u * t :=
    hb.trans (Nat.mul_le_mul_right t (Nat.mul_le_mul_left u htu.le))
  have hw : 0 ≤ powerMask y p ∧ powerMask y p ≤ 1 := by
    unfold powerMask
    split
    · simp
    · exact hy p hp
  obtain ⟨_,hpos,q,hq,hqt,hshape⟩ := (logVote_excess_iff ht htu hu hm hw).mp he
  have hno : ¬ (p + 2 = q^2 ∨ p + 2 = q^3) := by
    intro h
    have hz : powerMask y p = 0 :=
      if_pos (show ∃ r : ℕ, 2 ≤ r ∧ (p + 2 = r^2 ∨ p + 2 = r^3) from ⟨q,hq.two_le,h⟩)
    exact (ne_of_gt hpos) hz
  rcases hshape with h|h|h|⟨a,_,_,_,ha,heq⟩
  · exact hno (.inl h)
  · exact hno (.inr h)
  · have hle : u*t*t ≤ t^4 := by
      calc
        _ ≤ t*t*t*t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right t hu)
        _ = _ := by ring
    have hh : t^4 < q^4 := Nat.pow_lt_pow_left hqt (by decide)
    omega
  · have huq : u*t*t < q*q*a := by
      calc
        _ ≤ u*t*q := Nat.mul_le_mul_left _ hqt.le
        _ < q*a*q := Nat.mul_lt_mul_of_pos_right ha hq.pos
        _ = _ := by ring
    omega

theorem twins_of_masked_credit (z t u : ℝ → ℕ) (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, 2 ≤ t x ∧ t x < u x ∧ u x ≤ t x * t x ∧
      (∀ p ∈ primeRows x, p + 2 ≤ u x * t x * t x) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      0 < signedRough x (z x) (logReading (u x) (Real.log (u x) - Real.log (t x))
        (powerMask (y x)))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus (fun x => logVote (z x) (u x) (Real.log (u x) - Real.log (t x))
    (powerMask (y x)))
  apply h.mono
  rintro x ⟨ht,htu,hu,hn,hy,hc⟩
  rw [masked_cost_zero (z x) (y x) ht htu hu hn hy]
  rw [← logVote_credit] at hc
  linarith

#print axioms twins_of_masked_credit
end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
