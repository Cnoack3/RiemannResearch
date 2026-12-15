import RiemannResearch.Analysis.HalfStepAlias
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunBlocks
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Repeated finite sums of positive shifts

The fixed-gap argument extends to intersections with translates.
Positive upper Banach density supplies recurrent cubes of every finite
dimension. The elimination step adapts HalfStepAlias.isolate_windows
to shifts which need not coincide.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

/-- All subset sums of the same list of positive shifts, translated
by arbitrarily large bases. Repetitions among shifts are allowed. -/
def recurrentCube (P : ℕ → Prop) : ℕ → Prop
  | 0 => ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ P a
  | n+1 => ∃ h : ℕ, 0 < h ∧ recurrentCube (fun a => P a ∧ P (a+h)) n

theorem recurrentCube_of_blocks {P : ℕ → Prop} {n : ℕ}
    (h : ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ ∀ k < n+1, P (a+k)) :
    recurrentCube P n := by
  induction n generalizing P with
  | zero =>
    intro A
    obtain ⟨a,ha,hp⟩ := h A
    exact ⟨a,ha,hp 0 (by omega)⟩
  | succ n ih =>
    refine ⟨1,one_pos,ih ?_⟩
    intro A
    obtain ⟨a,ha,hp⟩ := h A
    refine ⟨a,ha,fun k hk => ⟨hp k (by omega),?_⟩⟩
    rw [Nat.add_assoc]
    exact hp (k+1) (by omega)

private theorem fraction_cover {P Q R : ℕ → Prop} (h : ∀ i, P i → Q i ∨ R i)
    (a L : ℕ) : runFraction P a L ≤ runFraction Q a L + runFraction R a L := by
  classical
  let s (F : ℕ → Prop) := (Finset.range (a+L)).filter (fun i => a ≤ i ∧ F i)
  have hs : s P ⊆ s Q ∪ s R := by
    intro i hi
    obtain ⟨hl,ha,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_union.mpr ((h i hp).imp
      (fun hq => Finset.mem_filter.mpr ⟨hl,ha,hq⟩)
      (fun hr => Finset.mem_filter.mpr ⟨hl,ha,hr⟩))
  have hc : runCount P a L ≤ runCount Q a L + runCount R a L :=
    (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  unfold runFraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg L)

private theorem negligible_union (P : ℕ → ℕ → Prop) (S : Finset ℕ)
    (h : ∀ d ∈ S, UniformNegligible (P d)) :
    UniformNegligible (fun a => ∃ d ∈ S, P d a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨0,fun a L _ => by simpa [runFraction,runCount] using he⟩
  | @insert i S _ ih =>
    intro ε he
    obtain ⟨M,hM⟩ := h i (Finset.mem_insert_self _ _) _ (half_pos he)
    obtain ⟨N,hN⟩ := ih (fun d hd => h d (Finset.mem_insert_of_mem hd)) _ (half_pos he)
    refine ⟨max M N,fun a L hL => ?_⟩
    have ht := add_lt_add (hM a L ((le_max_left _ _).trans hL))
      (hN a L ((le_max_right _ _).trans hL))
    rw [add_halves] at ht
    refine lt_of_le_of_lt (fraction_cover ?_ a L) ht
    rintro r ⟨d,hd,hp⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Or.inl hp
    · exact Or.inr ⟨d,hd,hp⟩

theorem negligible_of_returns {P : ℕ → Prop}
    (h : ∀ d : ℕ, 0 < d → UniformNegligible (fun r => P r ∧ P (r+d))) :
    UniformNegligible P := by
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (4 / ε)
  have hqp : 0 < (q : ℝ) := lt_trans (by positivity) hq
  have hq' : 0 < q := by exact_mod_cast hqp
  let R := fun r => ∃ d ∈ Finset.Icc 1 q, P r ∧ P (r+d)
  let Q := fun r => P r ∧ ¬ R r
  have hu : UniformNegligible R := negligible_union
    (fun d r => P r ∧ P (r+d)) _ (fun d hd => h d (Finset.mem_Icc.mp hd).1)
  obtain ⟨N,hN⟩ := hu _ (half_pos hε)
  refine ⟨max N q,fun a L hL => ?_⟩
  have hqL := (le_max_right _ _).trans hL
  have hl : 0 < (L : ℝ) := by exact_mod_cast hq'.trans_le hqL
  have hs (m n : ℕ) (_ : 0 ≤ m) (hmn : m < n) (hm : Q m) (hn : Q n) : m + q ≤ n := by
    by_contra! hbad
    exact hm.2 ⟨n-m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hm.1,
      by simpa only [Nat.add_sub_of_le hmn.le] using hn.1⟩
  have hc : (runCount Q a L : ℝ) ≤ ((L / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show runCount Q a L ≤ L / q + 1 by
      simpa using runCount_of_spacing hq' hs a L)
  have hd : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q :=
    (le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self L q)
  have h₁ : 1 ≤ (L : ℝ) / q := (one_le_div hqp).mpr (by exact_mod_cast hqL)
  have h₂ : (L : ℝ) / q < ε / 4 * L := by
    rw [div_lt_iff₀ hqp]
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hq) hl]
  have hm : runFraction Q a L < ε / 2 := by
    rw [runFraction, div_lt_iff₀ hl]
    linarith only [hc,hd,h₁,h₂]
  have ht := add_lt_add hm (hN a L ((le_max_left _ _).trans hL))
  rw [add_halves] at ht
  refine lt_of_le_of_lt (fraction_cover (P := P) (Q := Q) (R := R) ?_ a L) ht
  intro r hp
  by_cases hr : R r
  · exact Or.inr hr
  · exact Or.inl ⟨hp,hr⟩

theorem recurrentCube_of_not_uniform {P : ℕ → Prop} (h : ¬ UniformNegligible P)
    (n : ℕ) : recurrentCube P n := by
  induction n generalizing P with
  | zero =>
    intro A
    by_contra! hn
    exact h (uniform_of_no_fixed_gap fun _ _ =>
      (eventually_ge_atTop A).mono fun r hr hp => hn r hr hp.1)
  | succ n ih =>
    by_contra hn
    apply h
    apply negligible_of_returns
    intro d hd
    by_contra he
    exact hn ⟨d,hd,ih he⟩

/-- A marked mode survives every positive shift used to eliminate a rival.
No hypothesis on the sizes of the other ratios is needed. -/
theorem isolate_recurrentCube {ι : Type*} (s : Finset ι) (q c : ι → ℂ)
    {i : ι} (hi : i ∈ s) (hz : 1 ≤ ‖q i‖) (hc : c i ≠ 0)
    (hsep : ∀ k ∈ s, k ≠ i → ∀ d : ℕ, 0 < d → q i ^ d ≠ q k ^ d)
    {P : ℕ → Prop} {n : ℕ} (hn : s.card ≤ n+1) (hp : recurrentCube P n)
    (h : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → (∀ r, P (a r)) →
      Tendsto (fun r => ∑ k ∈ s, c k * q k ^ a r) atTop (𝓝 0)) : False := by
  classical
  induction n generalizing s c P with
  | zero =>
    have he : s = {i} := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hi) (by simpa using hn) |>.symm
    rw [recurrentCube] at hp
    choose a ha ha' using hp
    have ht := (h a (tendsto_atTop_mono ha tendsto_id) ha').norm
    rw [he] at ht
    simp only [Finset.sum_singleton,norm_zero,norm_mul,norm_pow] at ht
    obtain ⟨r,hr⟩ := (ht.eventually_lt_const (norm_pos_iff.mpr hc)).exists
    exact hr.not_ge (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
  | succ n ih =>
    rw [recurrentCube] at hp
    obtain ⟨d,hd,hp⟩ := hp
    by_cases he : (s.erase i).Nonempty
    · obtain ⟨j,hj⟩ := he
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      let b := fun k => c k * (q k ^ d - q j ^ d)
      have hlt := Finset.card_lt_card (Finset.erase_ssubset hj)
      refine ih (s.erase j) b (Finset.mem_erase.mpr ⟨hne.symm,hi⟩)
        (mul_ne_zero hc (sub_ne_zero.mpr (hsep j hj hne d hd)))
        (fun k hk => hsep k (Finset.mem_erase.mp hk).2) (by omega) hp ?_
      intro a ha hh
      have ht := (h (fun r => a r+d)
        (tendsto_atTop_mono (fun r => Nat.le_add_right (a r) d) ha)
        (fun r => (hh r).2)).sub ((h a ha (fun r => (hh r).1)).const_mul (q j ^ d))
      rw [mul_zero,sub_zero] at ht
      apply ht.congr'
      filter_upwards with r
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      rw [← Finset.sum_erase_add _ _ hj, pow_add, show
        c j * (q j ^ a r * q j ^ d) - q j ^ d * (c j * q j ^ a r) = 0 by ring,add_zero]
      exact Finset.sum_congr rfl fun k _ => by dsimp [b]; rw [pow_add]; ring
    · have hsub : s ⊆ {i} := by
        intro k hk
        exact Finset.mem_singleton.mpr (by
          by_contra hne
          exact he ⟨k,Finset.mem_erase.mpr ⟨hne,hk⟩⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      exact ih s c hi hc hsep (by omega) hp (fun a ha hh => h a ha (fun r => (hh r).1))

#print axioms recurrentCube_of_not_uniform
#print axioms isolate_recurrentCube
end RiemannResearch.Analysis.PrimeRuns
