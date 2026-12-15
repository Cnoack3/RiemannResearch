import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Counting upward first differences without doubling the exception budget

An upward jump of size greater than C either leaves a low vertex or arrives
at a high vertex. Select the low endpoint first. Two different jumps cannot
select the same vertex, since a shared endpoint would be both high and low.
The certified zero window controls all slopes through 202 unconditionally.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns

/-- Charge each large rise to a distinct endpoint outside a band of width C.
The first A vertices are exempt. The last edge may use the vertex a + L. -/
theorem rise_count_le {f : ℕ → ℝ} {c C : ℝ} (hC : 0 < C)
    {P : ℕ → Prop} {A : ℕ}
    (h : ∀ n, A ≤ n → ¬ P n → |f n - c| < C / 2) (a L : ℕ) :
    runCount (fun n => C < f (n+1) - f n) a L ≤
      A + runCount P a (L+1) := by
  classical
  let S := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ C < f (n+1) - f n)
  let T := (Finset.range (a + (L+1))).filter (fun n => a ≤ n ∧ P n)
  let g := fun n => if f n < c - C / 2 then n else n + 1
  have hg (n : ℕ) (hn : n ∈ S) :
      (g n = n ∧ f (g n) < c - C / 2) ∨
      (g n = n+1 ∧ c + C / 2 < f (g n)) := by
    have hj := (Finset.mem_filter.mp hn).2.2
    by_cases hl : f n < c - C / 2
    · exact Or.inl (by simp only [g, if_pos hl, true_and, hl])
    · right
      rw [show g n = n+1 from if_neg hl]
      exact ⟨rfl, by linarith only [hl,hj]⟩
  have hi : Set.InjOn g (S : Set ℕ) := by
    intro m hm n hn he
    rcases hg m hm with ⟨hm',hm''⟩ | ⟨hm',hm''⟩ <;>
      rcases hg n hn with ⟨hn',hn''⟩ | ⟨hn',hn''⟩
    · omega
    · rw [he] at hm''
      linarith only [hC,hm'',hn'']
    · rw [he] at hm''
      linarith only [hC,hm'',hn'']
    · omega
  have hs : S.image g ⊆ Finset.range A ∪ T := by
    intro i hi'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi'
    apply Finset.mem_union.mpr
    rcases lt_or_ge (g n) A with hl | hu
    · exact Or.inl (Finset.mem_range.mpr hl)
    obtain ⟨hr,ha,_⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hr
    have hb := hg n hn
    refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩)
    · rcases hb with h' | h' <;> omega
    · rcases hb with h' | h' <;> omega
    · by_contra hp
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (h _ hu hp)
      rcases hb with ⟨_,hh⟩ | ⟨_,hh⟩ <;> linarith only [hh,h₁,h₂]
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_iff.mpr hi, Finset.card_range] at hc
  exact hc

/-- This height input is itself a theorem of the project. -/
theorem checkedBelow_evenGrid : CheckedBelow (1007 / 50) := by
  intro z hz hi hu
  exact (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem band_of_limits {J : ℕ}
    (h : ∀ j, 4 ≤ j → j ≤ J → Tendsto (runReading j) atTop (𝓝 (1/2)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ J → |sampled runReading n - 1/2| < δ := by
  classical
  have hf : ∀ᶠ n : ℕ in atTop, ∀ j : ↥(Finset.Icc 4 J),
      |runReading j.1 (runCenter n) - 1/2| < δ := by
    apply Filter.eventually_all.mpr
    intro j
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp j.2
    have ht := h j.1 hl hu
    simpa only [Real.dist_eq] using runCenter_tendsto.eventually
      (Metric.tendsto_nhds.mp ht δ hδ)
  filter_upwards [hf] with n hn hle
  exact hn ⟨runSlope n, Finset.mem_Icc.mpr ⟨runSlope_ge n, hle⟩⟩

/-- A single tail index works for all the slopes allowed by the budget. -/
theorem band_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    {J : ℕ} (hj : 2 * (J : ℝ) + 3 / 4 ≤ H ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ J → |sampled runReading n - 1/2| < δ := by
  apply band_of_limits _ hδ
  intro j hl hu
  have hu' : (j:ℝ) ≤ J := by exact_mod_cast hu
  exact prime_limit_of_checked hH hv hl (by linarith only [hu',hj])

/-- Every sufficiently late difference of either sign outside the two
residue classes is small. The threshold is arbitrary and fixed. -/
theorem prime_difference_localization (e : ℕ) (he : e = 199) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C ≤ |runDifference 1 (sampled runReading) n| →
      2 ^ (2 ^ e - 1) ∣ n ∨ 2 ^ (2 ^ e - 1) ∣ n+1 := by
  have hj : 2 * ((3 + e : ℕ) : ℝ) + 3 / 4 ≤ (1007 / 50 : ℝ) ^ 2 := by
    rw [he]; norm_num
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (band_of_checked (by norm_num) checkedBelow_evenGrid hj (half_pos hC))
  filter_upwards [eventually_ge_atTop A] with n hn h
  by_cases hl : 3 + e < runSlope n
  · exact Or.inl (largeSlope_dvd hl)
  by_cases hr : 3 + e < runSlope (n+1)
  · exact Or.inr (largeSlope_dvd hr)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hA _ hn (not_lt.mp hl))
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (hA (n+1) (by omega) (not_lt.mp hr))
  exfalso
  apply h.not_gt
  change |sampled runReading (n+1) - sampled runReading n| < C
  exact abs_lt.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

theorem rise_count_of_limits (e : ℕ)
    (h : ∀ j, 4 ≤ j → j ≤ 3 + e → Tendsto (runReading j) atTop (𝓝 (1/2)))
    {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ, ∀ a L : ℕ, runCount (fun n => C < runDifference 1 (sampled runReading) n) a L ≤
      A + ((L+1) / (2 ^ (2 ^ e - 1)) + 1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (band_of_limits h (half_pos hC))
  refine ⟨A,fun a L => ?_⟩
  have hc := rise_count_le (f := sampled runReading) (c := 1/2)
    (P := fun n => 3 + e < runSlope n) (A := A) hC
    (fun n hn hp => hA n hn (not_lt.mp hp)) a L
  exact hc.trans (Nat.add_le_add (Nat.le_refl A) (runCount_largeSlope e a (L+1)))

theorem rise_count_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    (e : ℕ) (he : 2 * (3 + (e : ℝ)) + 3 / 4 ≤ H ^ 2)
    {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ, ∀ a L : ℕ, runCount (fun n => C < runDifference 1 (sampled runReading) n) a L ≤
      A + ((L+1) / (2 ^ (2 ^ e - 1)) + 1) := by
  apply rise_count_of_limits e _ hC
  intro j hj hu
  have hu' : (j:ℝ) ≤ 3 + e := by exact_mod_cast hu
  exact prime_limit_of_checked hH hv hj (by linarith only [hu',he])

/-- Use a symbolic exponent so that the kernel never has to expand the period. -/
theorem prime_rise_count (e : ℕ) (he : e = 199) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ, ∀ a L : ℕ, runCount (fun n => C < runDifference 1 (sampled runReading) n) a L ≤
      A + ((L+1) / (2 ^ (2 ^ e - 1)) + 1) :=
  rise_count_of_checked (by norm_num) checkedBelow_evenGrid e (by rw [he]; norm_num) hC

theorem checkedBelow_sevenLine : CheckedBelow (2086 / 100) := by
  intro z hz hi hu
  exact (XiEvenGridZeroWindow.simple_critical_through_2086_div_100 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

/-- A single tail bound for the full slope range through 217. -/
theorem prime_band_through_217 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 217 → |sampled runReading n - 1/2| < δ :=
  band_of_checked (by norm_num) checkedBelow_sevenLine (J := 217) (by norm_num) hδ

#print axioms prime_band_through_217
#print axioms prime_difference_localization
#print axioms checkedBelow_evenGrid
#print axioms rise_count_le
#print axioms prime_rise_count

end RiemannResearch.Analysis.PrimeRuns
