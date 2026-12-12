import RiemannResearch.Analysis.RunDensityCriterion

/-!
# Density cost of stopping at a finite slope

Assume eventual prime inequalities separately for slopes 4 through 3 + e.
Outside a fixed initial segment, every violation is supported on the
multiples of 2^(2^e - 1). The starting index of the counting interval is
arbitrary. No hypothesis on the remaining slopes is required.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns

private theorem count_with_prefix {P Q : ℕ → Prop} {A : ℕ}
    (h : ∀ n : ℕ, A ≤ n → P n → Q n) (a L : ℕ) :
    runCount P a L ≤ A + runCount Q a L := by
  classical
  let S := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ P n)
  let T := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ Q n)
  have hs : S ⊆ Finset.range A ∪ T := by
    intro n hn
    obtain ⟨hi, ha, hp⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    rcases lt_or_ge n A with hl | hu
    · exact Or.inl (Finset.mem_range.mpr hl)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, ha, h n hu hp⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  exact hc

theorem prefix_fraction_bound (e : ℕ)
    (h : ∀ j : ℕ, 4 ≤ j → j ≤ 3 + e → ∀ᶠ t : ℝ in atTop, runPrimeSum j t ≤ runMain j t) :
    ∃ A : ℕ, ∀ a L : ℕ,
      runCount (fun n => sampled runMain n < sampled runPrimeSum n) a L ≤
        A + (L / (2 ^ (2 ^ e - 1)) + 1) := by
  classical
  have hf : ∀ᶠ n : ℕ in atTop, ∀ j : ↥(Finset.Icc 4 (3 + e)),
      runPrimeSum j.1 (runCenter n) ≤ runMain j.1 (runCenter n) :=
    Filter.eventually_all.mpr fun j =>
      runCenter_tendsto.eventually (h j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
  obtain ⟨A, hA⟩ := eventually_atTop.mp hf
  have hlarge (n : ℕ) (hn : A ≤ n) (hp : sampled runMain n < sampled runPrimeSum n) :
      3 + e < runSlope n := by
    by_contra! hle
    exact hp.not_ge (hA n hn ⟨runSlope n, Finset.mem_Icc.mpr ⟨runSlope_ge n, hle⟩⟩)
  refine ⟨A, fun a L => ?_⟩
  have hc := count_with_prefix (P := fun n => sampled runMain n < sampled runPrimeSum n)
    (Q := fun n => 3 + e < runSlope n) hlarge a L
  exact hc.trans (Nat.add_le_add (Nat.le_refl A) (runCount_largeSlope e a L))

/-- The finite initial segment and the endpoint cost are absorbed into ε
uniformly over the start of the interval. -/
theorem prefix_fraction_eventual (e : ℕ)
    (h : ∀ j : ℕ, 4 ≤ j → j ≤ 3 + e → ∀ᶠ t : ℝ in atTop, runPrimeSum j t ≤ runMain j t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ a L : ℕ, K ≤ L →
      runFraction (fun n => sampled runMain n < sampled runPrimeSum n) a L ≤
        1 / ((2 : ℝ) ^ (2 ^ e - 1 : ℕ)) + ε := by
  obtain ⟨A, hA⟩ := prefix_fraction_bound e h
  let q : ℕ := 2 ^ (2 ^ e - 1)
  have hq : (q : ℝ) = (2 : ℝ) ^ (2 ^ e - 1 : ℕ) := by simp [q]
  have hqp : (0 : ℝ) < q := by rw [hq]; positivity
  have ht : Tendsto (fun L : ℕ => ((A : ℝ) + 1) / (L : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (A : ℝ) + 1)).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨N + 1, fun a L hL => ?_⟩
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (A : ℝ) + 1 < ε * L := (div_lt_iff₀ hl).mp (hN L (by omega))
  have hd : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q :=
    (le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self L q)
  have hc : (runCount (fun n => sampled runMain n < sampled runPrimeSum n) a L : ℝ) ≤
      (A : ℝ) + (((L / q : ℕ) : ℝ) + 1) := by
    have hb : runCount (fun n => sampled runMain n < sampled runPrimeSum n) a L ≤
        A + (L / q + 1) := hA a L
    exact_mod_cast hb
  rw [runFraction, ← hq, div_le_iff₀ hl, add_mul, one_div, ← div_eq_inv_mul]
  linarith only [hc, hd, he]

#print axioms prefix_fraction_bound
#print axioms prefix_fraction_eventual

end RiemannResearch.Analysis.PrimeRuns
