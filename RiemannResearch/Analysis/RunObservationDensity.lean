import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunUniformDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Density from spacing of observations

Source: user-provided argument for upper density of prime jump observations.
We count positions on arbitrary translated intervals. A fixed positive gap
recurring arbitrarily late is necessary even for positive upper Banach density.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns

/-- Positive upper asymptotic density, in the equivalent frequent-prefix form.
The positive lower bound need only hold along a subsequence of lengths. -/
def PositiveUpperDensity (P : ℕ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ L : ℕ in atTop, δ ≤ runFraction P 0 L

theorem PositiveUpperDensity.of_eventually {P : ℕ → Prop} (h : ∀ᶠ r : ℕ in atTop, P r) :
    PositiveUpperDensity P := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  have hg : BoundedGaps P :=
    ⟨A+1,fun a => ⟨a+A,by omega,by omega,hA _ (by omega)⟩⟩
  obtain ⟨c,hc,L,hL⟩ := hg.positive_fraction
  exact ⟨c,hc,(eventually_atTop.mpr ⟨L,hL 0⟩).frequently⟩

theorem PositiveUpperDensity.not_uniform {P : ℕ → Prop} (h : PositiveUpperDensity P) :
    ¬ UniformNegligible P := by
  obtain ⟨δ,hδ,hd⟩ := h
  intro hn
  obtain ⟨N,hN⟩ := hn δ hδ
  obtain ⟨L,hl,hL⟩ := (hd.and_eventually (eventually_ge_atTop N)).exists
  exact hl.not_gt (hN 0 L hL)

/-- Carry a finite initial segment explicitly. After it the block map is injective. -/
theorem runCount_of_spacing {P : ℕ → Prop} {q A : ℕ} (hq : 0 < q)
    (hs : ∀ m n : ℕ, A ≤ m → m < n → P m → P n → m + q ≤ n)
    (a L : ℕ) : runCount P a L ≤ A + (L / q + 1) := by
  classical
  let S := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ P n)
  let T := S.filter (fun n => A ≤ n)
  have sub : S ⊆ Finset.range A ∪ T := by
    intro n hn
    rcases lt_or_ge n A with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hn,h⟩))
  let f := fun n => (n - a) / q
  have ht : T.image f ⊆ Finset.range (L / q + 1) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (show n - a ≤ L by omega)))
  have hi : Set.InjOn f (T : Set ℕ) := by
    intro m hm n hn he
    obtain ⟨hm,hA⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn,hB⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hm', hpm⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hn', hpn⟩ := Finset.mem_filter.mp hn
    have em := Nat.div_add_mod (m - a) q
    have en := Nat.div_add_mod (n - a) q
    change (m - a) / q = (n - a) / q at he
    rw [he] at em
    have rm := Nat.mod_lt (m - a) hq
    have rn := Nat.mod_lt (n - a) hq
    rcases lt_trichotomy m n with h | h | h
    · have := hs m n hA h hpm hpn
      omega
    · exact h
    · have := hs n m hB h hpn hpm
      omega
  have hb := Finset.card_le_card ht
  rw [Finset.card_image_iff.mpr hi, Finset.card_range] at hb
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  exact hc.trans (Nat.add_le_add_left hb _)

/-- Uniform in the starting point, without a quantitative recurrence hypothesis. -/
theorem uniform_of_no_fixed_gap {P : ℕ → Prop}
    (h : ∀ d : ℕ, 0 < d → ∀ᶠ r : ℕ in atTop, ¬ (P r ∧ P (r+d))) :
    UniformNegligible P := by
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  have hqp : 0 < (q : ℝ) := lt_trans (by positivity) hq
  have hq' : 0 < q := by exact_mod_cast hqp
  have hf : ∀ᶠ r : ℕ in atTop, ∀ d : ↥(Finset.Icc 1 q), ¬ (P r ∧ P (r+d.val)) :=
    Filter.eventually_all.mpr fun d => h d.val (Finset.mem_Icc.mp d.property).1
  obtain ⟨A,hA⟩ := eventually_atTop.mp hf
  have hs (m n : ℕ) (ha : A ≤ m) (hmn : m < n) (hm : P m) (hn : P n) : m + q ≤ n := by
    by_contra! hbad
    apply hA m ha ⟨n-m, Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    exact ⟨hm, by simpa only [Nat.add_sub_of_le hmn.le] using hn⟩
  have ht : Tendsto (fun L : ℕ => ((A : ℝ) + 1) / (L : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (A : ℝ) + 1)).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (half_pos hε))
  refine ⟨N+1, fun a L hL => ?_⟩
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have he := (div_lt_iff₀ hl).mp (hN L (by omega))
  have hd : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q :=
    (le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self L q)
  have hu : (L : ℝ) / q < ε/2 * L := by
    rw [div_lt_iff₀ hqp]
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hq) hl]
  have hc : (runCount P a L : ℝ) ≤ (A : ℝ) + (((L / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast runCount_of_spacing hq' hs a L
  rw [runFraction, div_lt_iff₀ hl]
  linarith only [hc, hd, he, hu]

theorem UniformNegligible.prefix_limit {P : ℕ → Prop} (h : UniformNegligible P) :
    Tendsto (runFraction P 0) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun L => hb.trans_le (by unfold runFraction; positivity)
  · intro b hb
    obtain ⟨N,hN⟩ := h b hb
    exact eventually_atTop.mpr ⟨N,hN 0⟩

#print axioms uniform_of_no_fixed_gap
end RiemannResearch.Analysis.PrimeRuns
