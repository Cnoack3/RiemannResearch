import RiemannResearch.Analysis.AriasRodgersPrimeHeight
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import Mathlib.Topology.Order.Compact

/-! # Reading two consecutive gaps from the same three primes

Three chronological labels share the middle observation. Exact decoding on the
image retains ties. The stability bound applies to pairs of realizable gap
readings with gaps in a fixed compact set.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ThreePrimeGapPairReadout
open ActualInfinitePrimeTorus AriasRodgersPrimeHeight ThreePrimeFirstGap

abbrev p₂ : Nat.Primes := ⟨2, by decide⟩
abbrev p₃ : Nat.Primes := ⟨3, by decide⟩
abbrev p₅ : Nat.Primes := ⟨5, by decide⟩

/-- The common-denominator convention uses 5/3 in the second coordinate.
Inverting it gives the 3/5 reading used by the general decoder. -/
theorem canonical235 (x : ℝ) :
    ((encode235 x).1, (encode235 x).2⁻¹) = reading p₂ p₃ p₅ x := by
  apply Prod.ext
  · rfl
  · change (phasePoint x p₅ / phasePoint x p₃)⁻¹ = phasePoint x p₃ / phasePoint x p₅
    simp

def decode235 (z : Circle × Circle) : ℝ := decode p₂ p₃ p₅ (z.1,z.2⁻¹)

theorem decode235_exact (x : ℝ) : decode235 (encode235 x) = x := by
  rw [decode235, canonical235, decode_reading (by decide : (p₂ : ℕ) < p₃)
    (by decide : (p₃ : ℕ) < p₅)]

/-- Each ratio uses both readings of the same two endpoint ordinates. -/
def readGapPair (p q r : Nat.Primes) (z₀ z₁ z₂ : Circle × Circle) : ℝ × ℝ :=
  (decode p q r (z₁ / z₀), decode p q r (z₂ / z₁))

theorem readGapPair_exact {p q r : Nat.Primes} (hpq : (p : ℕ) < q)
    (hqr : (q : ℕ) < r) (a b c : ℝ) :
    readGapPair p q r (reading p q r a) (reading p q r b) (reading p q r c)
      = (b-a, c-b) := by
  simp only [readGapPair, decode_relative hpq hqr]

/-- Exact unfolding must be applied to the decoded individual endpoints. -/
def forwardPair (p q r : Nat.Primes) (u : ℝ → ℝ) (z₀ z₁ z₂ : Circle × Circle) : ℝ × ℝ :=
  (u (decode p q r z₁) - u (decode p q r z₀),
   u (decode p q r z₂) - u (decode p q r z₀))

theorem forwardPair_actual (j : ℕ) :
    forwardPair p₂ p₃ p₅ ActualZeroDiscrepancy.smoothCount
      (reading p₂ p₃ p₅ (ThreePrimeFirstGap.ordinate j))
      (reading p₂ p₃ p₅ (ThreePrimeFirstGap.ordinate (j + 1)))
      (reading p₂ p₃ p₅ (ThreePrimeFirstGap.ordinate (j + 2)))
    = (positions j 0, positions j 1) := by
  simp only [forwardPair, decode_reading (by decide : (p₂ : ℕ) < p₃)
    (by decide : (p₃ : ℕ) < p₅), positions, Nat.add_zero, Nat.add_assoc]

/-- With the opposite choices of exponents at each endpoint each physical
two-gap Fourier character is recovered up to the rounding error. -/
theorem rounded235_error {T : ℝ} (hT : 0 ≤ T) (ξ η : ℝ) :
    ‖roundedThreePrimeSample T p₂ p₃ p₅ ξ η - unfoldedAdjacentGapTransform T ξ η‖ ≤
      (Real.log (5 : ℝ) - Real.log 2) / 2 * (T / (Ncount 0 T : ℝ)) := by
  have h := roundedThreePrimeSample_error hT p₂ p₃ p₅ (by decide) (by decide) ξ η
  have he : logPrimeStep p₂ p₃ + logPrimeStep p₃ p₅ = Real.log (5 : ℝ) - Real.log 2 := by
    change (Real.log (3 : ℝ) - Real.log 2) + (Real.log (5 : ℝ) - Real.log 3) = _
    ring
  simpa only [he] using h

/-- Even on a large compact set a strictly positive separation exists for
each fixed tolerated gap error. This is a qualitative inverse bound. -/
theorem compact235_separation {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      dist (encode235 x) (encode235 y) < δ → |x-y| < ε := by
  let S : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {z | ε ≤ |z.1-z.2|}
  let f (z : ℝ × ℝ) : ℝ := dist (encode235 z.1) (encode235 z.2)
  have hs : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).abs))
  have hf : Continuous f :=
    (continuous_encode235.comp continuous_fst).dist (continuous_encode235.comp continuous_snd)
  by_cases hne : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hne hf.continuousOn
    have hsep : ε ≤ |z.1-z.2| := hz.2
    have hdist : 0 < f z := by
      apply dist_pos.mpr
      intro h
      have heq : z.1 = z.2 := by
        simpa only [decode235_exact] using congrArg decode235 h
      rw [heq, sub_self, abs_zero] at hsep
      exact (not_le_of_gt hε) hsep
    refine ⟨f z,hdist, ?_⟩
    intro x hx y hy hxy
    by_contra! hbad
    have hm : f z ≤ f (x,y) :=
      (isMinOn_iff.mp hmin) (x,y) ⟨⟨hx,hy⟩,hbad⟩
    exact (not_lt_of_ge hm) hxy
  · refine ⟨1,zero_lt_one, ?_⟩
    intro x hx y hy _
    by_contra! hbad
    exact hne ⟨(x,y),⟨hx,hy⟩,hbad⟩

end RiemannResearch.Analysis.ThreePrimeGapPairReadout
