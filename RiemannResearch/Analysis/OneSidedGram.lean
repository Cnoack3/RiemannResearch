import RiemannResearch.Analysis.TwoHeightGram
import RiemannResearch.Analysis.ShiftedGramCancellation
import RiemannResearch.Analysis.ShiftedGramLeakage
import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.FiniteHarmonicBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided error for the signed two-height Gram statistic

Keep the doubled-frequency trace separate. A harmonic sum controls it
at both heights. Only the positive square at the upper height enters
the upper error bound for variation, hence the lower test for hits.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.OneSidedGram
open TwoHeightGram ShiftedGramLeakage ShiftedGramCancellation MarkedHalfMass

private theorem side (Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑S : Set ℕ)) (hb : ∀ b ∈ S, f b < Y) :
    (∑ b ∈ S, 1 / ((f b : ℝ) + 1)) ≤ 1 + Real.log Y := by
  have e : (∑ k ∈ S.image f, 1 / ((k : ℝ) + 1)) =
      ∑ b ∈ S, 1 / ((f b : ℝ) + 1) := sum_image hf
  rw [← e]
  have hs : S.image f ⊆ range Y := by
    intro k hk
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hb b hb')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [← harmonic_cast_range]
  exact harmonic_le_one_add_log Y

theorem harmonic_gap (Q : Finset ℕ) (a Y : ℕ) (ha : a ≤ Y)
    (hb : ∀ b ∈ Q, b ≤ Y) :
    (∑ b ∈ Q.erase a, 1 / |(a : ℝ) - b|) ≤ 2 * (1 + Real.log Y) := by
  let S := Q.erase a
  have hl : (∑ b ∈ S.filter (· < a), 1 / |(a : ℝ) - b|) ≤ 1 + Real.log Y := by
    refine le_trans ?_ (side Y (S.filter (· < a)) (fun b => a - (b+1)) ?_ ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro b hb
      have h : b < a := (mem_filter.mp hb).2
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h)), Nat.cast_sub (by omega)]
      push_cast
      ring
    · intro b hb c hc h
      have hb' : b < a := (mem_filter.mp hb).2
      have hc' : c < a := (mem_filter.mp hc).2
      dsimp at h
      omega
    · intro b hb'
      have h : b < a := (mem_filter.mp hb').2
      omega
  have hr : (∑ b ∈ S.filter (fun b => ¬b < a), 1 / |(a : ℝ) - b|) ≤ 1 + Real.log Y := by
    refine le_trans ?_ (side Y (S.filter (fun b => ¬b < a)) (fun b => b - (a+1)) ?_ ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      have hne := (mem_erase.mp h₁).1
      have h : a < b := by omega
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h)), Nat.cast_sub (by omega)]
      push_cast
      ring
    · intro b hb c hc h
      obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
      obtain ⟨hc₁,hc₂⟩ := mem_filter.mp hc
      have hb' := (mem_erase.mp hb₁).1
      have hc' := (mem_erase.mp hc₁).1
      dsimp at h
      omega
    · intro b hb'
      have hm := hb b (mem_erase.mp (mem_filter.mp hb').1).2
      have hne := (mem_erase.mp (mem_filter.mp hb').1).1
      have h : ¬ b < a := (mem_filter.mp hb').2
      omega
  have hs := add_le_add hl hr
  rw [sum_filter_add_sum_filter_not] at hs
  rw [two_mul]
  exact hs

def traceCost (T D : ℝ) (Y m : ℕ) : ℝ :=
  let L := Real.log (T+3)
  m * (D * L^2 + 2) + D * L * Y * (1 + Real.log Y)

theorem doubled_row (rh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 9 ≤ T → ∀ (a Y : ℕ) (Q : Finset ℕ),
      0 < a → a ≤ Y → (∀ b ∈ Q, 0 < b ∧ b ≤ Y ∧ freq a b ≤ 1/8) →
      (∑ b ∈ Q.erase a, |waveRe T (2 * freq a b)|) ≤ traceCost T D Y Q.card := by
  obtain ⟨D,hD,h⟩ := short_trace rh
  refine ⟨D,hD,?_⟩
  intro T ht a Y Q ha haY hQ
  let L := Real.log (T+3)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hY : 0 < (Y : ℝ) := Nat.cast_pos.mpr (ha.trans_le haY)
  calc
    _ ≤ ∑ b ∈ Q.erase a,
        ((D * L^2 + 2) + (D * L * Y / 2) * (1 / |(a : ℝ) - b|)) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      obtain ⟨hb0,hbY,hband⟩ := hQ b hm
      have hd : 0 < |(a : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr
        (by exact_mod_cast Ne.symm hne))
      have hg := ShiftedGramLeakage.gap_le ha hb0
        (Nat.cast_le.mpr haY) (Nat.cast_le.mpr hbY)
      have hu : 0 < freq a b := pos_of_mul_pos_right (hd.trans_le hg) hY.le
      have hdbl : 0 < 2 * freq a b := by positivity
      have hdiv : L / (2 * freq a b) ≤ (L * Y / 2) / |(a : ℝ) - b| := by
        apply (div_le_div_iff₀ hdbl hd).mpr
        linarith only [mul_le_mul_of_nonneg_left hg hL]
      refine (h T _ ht hdbl (by linarith)).trans ?_
      change D * (L^2 + L / (2 * freq a b)) + 2 ≤ _
      refine (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (L^2)) hdiv) hD.le) (le_refl (2 : ℝ))).trans ?_
      apply le_of_eq
      ring
    _ = ((Q.erase a).card : ℝ) * (D * L^2 + 2) +
        (D * L * Y / 2) * ∑ b ∈ Q.erase a, 1 / |(a : ℝ) - b| := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ traceCost T D Y Q.card := by
      unfold traceCost
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
          (by positivity)
      · refine (mul_le_mul_of_nonneg_left
          (harmonic_gap Q a Y haY (fun b hb => (hQ b hb).2.1))
          (by positivity : 0 ≤ D * L * Y / 2)).trans ?_
        change _ ≤ D * L * Y * (1 + Real.log Y)
        exact le_of_eq (by ring)

def spill (X : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ lower X, ∑ q ∈ (band X p).erase (p+2), energy T (p+2) q

def doubled (X : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ lower X, ∑ q ∈ (band X p).erase (p+2), waveRe T (2 * freq (p+2) q)

def traceBudget (X : ℕ) (T D : ℝ) : ℝ :=
  ∑ p ∈ lower X, traceCost T D (2*X+2) (band X p).card

def squareBudget (X : ℕ) (T C : ℝ) : ℝ :=
  let L := Real.log (T+3)
  let Y : ℝ := ((2*X+2 : ℕ) : ℝ)
  ∑ p ∈ lower X, (((band X p).card : ℝ) * (2 * (C * L^2 + 2)^2) + 8 * (C * L * Y)^2)

private theorem column {X p q : ℕ} (hq : q ∈ band X p) :
    0 < q ∧ q ≤ 2*X+2 ∧ freq (p+2) q ≤ 1/8 := by
  obtain ⟨hb,_,hf⟩ := mem_filter.mp hq
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hb).1
  exact ⟨by omega,hr,hf⟩

theorem residual_split (X : ℕ) (T : ℝ) :
    TwoHeightGram.residual X T + doubled X T = 2 * spill X T := by
  rw [TwoHeightGram.residual, doubled, spill, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hf := (column (mem_erase.mp hq).2).2.2
  rw [energy, if_pos (by linarith)]
  exact signed_split T _

/-- In the upper error the lower prefix pays no square budget. -/
theorem upper_error (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (X : ℕ) (T U : ℝ), 9 ≤ T → 9 ≤ U →
      0 < size T → 0 < size U →
      variation X T U - 2 * (size U - size T) * hits X ≤
        (2 * squareBudget X U C + traceBudget X U D) / size U +
          traceBudget X T D / size T := by
  obtain ⟨C,hC,hS⟩ := row_leakage rh
  obtain ⟨D,hD,hR⟩ := doubled_row rh
  refine ⟨C,D,hC,hD,?_⟩
  intro X T U ht hu hn hm
  have htrace (V : ℝ) (hv : 9 ≤ V) : |doubled X V| ≤ traceBudget X V D := by
    unfold doubled traceBudget
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro p hp
    have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact hR V hv (p+2) (2*X+2) (band X p) (by omega) (by omega)
      (fun _ hq => column hq)
  have hupper : spill X U ≤ squareBudget X U C := by
    unfold spill squareBudget
    apply sum_le_sum
    intro p hp
    have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).2
    apply hS U ((2*X+2 : ℕ) : ℝ) hu (p+2) (band X p) (by omega)
      (Nat.cast_le.mpr (by omega))
    intro q hq
    exact ⟨(column hq).1,Nat.cast_le.mpr (column hq).2.1⟩
  have hlower : 0 ≤ spill X T := by
    unfold spill
    refine sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
    unfold energy
    split <;> positivity
  have hr : TwoHeightGram.residual X U ≤ 2 * squareBudget X U C + traceBudget X U D := by
    linarith only [residual_split X U, hupper, (abs_le.mp (htrace U hu)).1]
  have hl : -TwoHeightGram.residual X T ≤ traceBudget X T D := by
    linarith only [residual_split X T, hlower, (abs_le.mp (htrace T ht)).2]
  rw [variation_exact X T U hn hm, sub_eq_add_neg, ← neg_div]
  exact add_le_add (div_le_div_of_nonneg_right hr hm.le)
    (div_le_div_of_nonneg_right hl hn.le)

/-- This transfer requires an independent lower bound for variation. -/
theorem above_level (rh : RiemannHypothesis) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (X : ℕ) (T U k : ℝ), 9 ≤ T → 9 ≤ U →
      0 < size T → size T < size U →
      2 * (size U - size T) * k +
        ((2 * squareBudget X U C + traceBudget X U D) / size U +
          traceBudget X T D / size T) < variation X T U →
      k < (hits X : ℝ) := by
  obtain ⟨C,D,hC,hD,h⟩ := upper_error rh
  refine ⟨C,D,hC,hD,?_⟩
  intro X T U k ht hu hn hgap hobs
  have he := h X T U ht hu hn (hn.trans hgap)
  apply lt_of_not_ge
  intro hk
  have hm := mul_le_mul_of_nonneg_left hk
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hgap.le))
  linarith only [hm, he, hobs]

/--
info: 'RiemannResearch.Analysis.OneSidedGram.harmonic_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_gap

/--
info: 'RiemannResearch.Analysis.OneSidedGram.doubled_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms doubled_row

/--
info: 'RiemannResearch.Analysis.OneSidedGram.residual_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms residual_split

/--
info: 'RiemannResearch.Analysis.OneSidedGram.upper_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms upper_error

/--
info: 'RiemannResearch.Analysis.OneSidedGram.above_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms above_level

end RiemannResearch.Analysis.OneSidedGram
