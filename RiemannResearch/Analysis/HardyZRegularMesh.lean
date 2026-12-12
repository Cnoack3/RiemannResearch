import RiemannResearch.Analysis.HardyZExactRecovery
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import Mathlib.NumberTheory.Real.Irrational

/-!
# A fixed sampling rule for the Hardy detector

For a fixed T, sample from 1 with spacing (T−1)/(n+√2). Irrationality
makes different positive node sets disjoint. A zero ordinate can spoil
at most one grid. The last point approaches T strictly from the left.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

open ActualZeroReciprocalConstant (cutoff_one_empty)
variable {T : ℝ}

def spacing (T : ℝ) (n : ℕ) : ℝ := (T - 1) / ((n : ℝ) + Real.sqrt 2)

def node (T : ℝ) (n i : ℕ) : ℝ := 1 + (i : ℝ) * spacing T n

theorem spacing_pos (hT : 1 < T) (n : ℕ) : 0 < spacing T n :=
  div_pos (sub_pos.mpr hT) (by positivity)

theorem node_step (T : ℝ) (n i : ℕ) : node T n (i + 1) - node T n i = spacing T n := by
  unfold node
  push_cast
  ring

theorem node_last (T : ℝ) (n : ℕ) :
    node T n n = T - Real.sqrt 2 * spacing T n := by
  have he : ((n : ℝ) + Real.sqrt 2) * spacing T n = T - 1 :=
    mul_div_cancel₀ _ (by positivity)
  unfold node
  linarith only [he]

theorem node_unique (hT : 1 < T) {m n i j : ℕ} (hi : 0 < i)
    (he : node T n i = node T m j) : n = m := by
  have ha : (i : ℝ) * (m + Real.sqrt 2) = (j : ℝ) * (n + Real.sqrt 2) := by
    unfold node spacing at he
    rw [add_right_inj, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff
      (by positivity) (by positivity)] at he
    apply mul_right_cancel₀ (sub_pos.mpr hT).ne'
    linarith only [he]
  have hij : i = j := by
    by_contra hn
    apply irrational_sqrt_two.ne_rational ((j : ℤ) * n - (i : ℤ) * m) ((i : ℤ) - j)
    push_cast
    apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hn : (i : ℝ) ≠ j))).mpr
    linarith only [ha]
  subst j
  have h : (m : ℝ) = n := add_right_cancel
    (mul_left_cancel₀ (show 0 < (i : ℝ) by exact_mod_cast hi).ne' ha)
  exact_mod_cast h.symm

theorem eventually_good_nodes (hT : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, GoodHeight (node T n i) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ cutoff T, ∀ i : ℕ, 0 < i → node T n i ≠ ρ.im := by
    apply (cutoff T).eventually_all.mpr
    intro ρ _
    by_cases hx : ∃ m j : ℕ, 0 < j ∧ node T m j = ρ.im
    · obtain ⟨m, j, _, hm⟩ := hx
      filter_upwards [eventually_ne_atTop m] with n hn i hi he
      exact hn (node_unique hT hi (he.trans hm.symm))
    · exact Eventually.of_forall fun n i hi he => hx ⟨n, i, hi, he⟩
  filter_upwards [he] with n hn i hi ρ hρ him
  rcases Nat.eq_zero_or_pos i with h|h
  · subst i
    simp only [node, Nat.cast_zero, zero_mul, add_zero] at him
    have hm : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hρ, by rw [him]; norm_num, him.le⟩
    simp only [cutoff_one_empty, Finset.notMem_empty] at hm
  · have hs := spacing_pos hT n
    have hu : node T n i ≤ node T n n :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs.le)
    have hl : node T n n < T := by rw [node_last]; exact sub_lt_self _ (by positivity)
    exact hn ρ (mem_cutoff.mpr ⟨hρ, by rw [him, node]; positivity,
      him.le.trans (hu.trans hl.le)⟩) i h him.symm

def interiorRows (T : ℝ) := (simpleRows T).erase (sline T)

theorem interiorRows_bound (T : ℝ) : simpleCriticalCount T ≤ (interiorRows T).card + 1 := by
  rw [← simpleRows_card, interiorRows]
  by_cases h : sline T ∈ simpleRows T
  · rw [Finset.card_erase_of_mem h]
    omega
  · rw [Finset.erase_eq_of_notMem h]
    omega

theorem spacing_limit (T : ℝ) : Tendsto (spacing T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem eventually_interior (hT : 1 < T) :
    ∀ᶠ n : ℕ in atTop, simpleRows (node T n n) = interiorRows T := by
  have ht : Tendsto (fun n => node T n n) atTop (𝓝 T) := by
    simpa only [← node_last, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := T)).sub ((spacing_limit T).const_mul (Real.sqrt 2))
  have he : ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ interiorRows T, ρ.im < node T n n := by
    apply (interiorRows T).eventually_all.mpr
    intro ρ hρ
    obtain ⟨hne, hρ⟩ := Finset.mem_erase.mp hρ
    obtain ⟨hm, hc, _⟩ := Finset.mem_filter.mp hρ
    have hl : ρ.im < T := lt_of_le_of_ne (mem_cutoff.mp hm).2.2 fun h =>
      hne (Complex.ext (hc.trans (sline_re _).symm) (h.trans (sline_im _).symm))
    exact ht.eventually (eventually_gt_nhds hl)
  filter_upwards [he] with n hn
  have hs := spacing_pos hT n
  have hl : node T n n < T := by rw [node_last]; exact sub_lt_self _ (by positivity)
  ext ρ
  constructor
  · intro hρ
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, h₀, hu⟩ := mem_cutoff.mp hm
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
      ⟨mem_cutoff.mpr ⟨hz, h₀, hu.trans hl.le⟩, hc⟩⟩
    intro he
    rw [he, sline_im] at hu
    exact hl.not_ge hu
  · intro hρ
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hρ).2
    obtain ⟨hz, h₀, _⟩ := mem_cutoff.mp hm
    exact Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, h₀, (hn ρ hρ).le⟩, hc⟩

/-- Observable defined even on the finitely many exceptional grids. -/
def regularHits (T : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, raw.hit (node T n i) (node T n (i + 1))

theorem regular_recovery (hT : 1 < T) :
    ∀ᶠ n : ℕ in atTop, regularHits T n = ((interiorRows T).card : ℝ) := by
  obtain ⟨h, hh, hf⟩ := fine_recovery T hT.le
  filter_upwards [eventually_good_nodes hT, eventually_interior hT,
    (spacing_limit T).eventually (eventually_lt_nhds hh)] with n hg he hl
  have hs := spacing_pos hT n
  let G : Grid T := {
    n := n
    t := node T n
    last := by rw [node_last]; exact sub_le_self _ (by positivity)
    step := fun i _ => sub_pos.mp (by rw [node_step]; exact hs)
    first := by simp [node]
    good := hg }
  have hu := hf G (fun i _ => (node_step T n i).le.trans hl.le)
  change regularHits T n = (simpleCriticalCount (node T n n) : ℝ) -
    simpleCriticalCount (node T n 0) at hu
  rw [← simpleRows_card, he, ← simpleRows_card,
    show node T n 0 = 1 by simp [node]] at hu
  simpa only [simpleRows, cutoff_one_empty, Finset.filter_empty, Finset.card_empty,
    Nat.cast_zero, sub_zero] using hu

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.node_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms node_unique

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.eventually_good_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_good_nodes

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.regular_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms regular_recovery

end RiemannResearch.Analysis.CriticalSignDetector
