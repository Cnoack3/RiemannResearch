import RiemannResearch.Analysis.MellinSampleCrossing
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating carriers charge each repeated sign to a distinct real zero

Source: *Mellin sampling at zeta ordinates*, page 6. Instead of choosing a
continuous argument, use the identity at a sequence of half-periods.
The corrected partial sum changes by the sum of the last two signs.
-/

noncomputable section
open Set
namespace RiemannResearch.Analysis.MellinSampleAlternation
open MellinSampleCrossing

private theorem adjacent {a b : ℝ} (hab : a < b) (G F : ℝ → ℝ) (hc : Continuous G)
    {n : ℕ} (ha : F a = (-1:ℝ)^n * G a) (hb : F b = (-1:ℝ)^(n+1) * G b)
    (hfa : F a ≠ 0) (hfb : F b ≠ 0)
    (hs : signTest (F a) + signTest (F b) ≠ 0) :
    ∃ u, a < u ∧ u < b ∧ G u = 0 := by
  have hprod : 0 < F a * F b := by
    rcases lt_or_gt_of_ne hfa with h | h
    · rcases lt_or_gt_of_ne hfb with h' | h'
      · exact mul_pos_of_neg_of_neg h h'
      · exact (hs (by simp [signTest, not_lt_of_ge h.le, h'])).elim
    · rcases lt_or_gt_of_ne hfb with h' | h'
      · exact (hs (by simp [signTest, h, not_lt_of_ge h'.le])).elim
      · exact mul_pos h h'
  have hgg : G a * G b < 0 := by
    rw [ha, hb, pow_succ] at hprod
    have hsquare : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [show (-1:ℝ)^n * G a * ((-1:ℝ)^n * -1 * G b) =
      -((-1:ℝ)^n * (-1:ℝ)^n) * (G a * G b) by ring, hsquare] at hprod
    linarith
  have hz : ∃ u ∈ Icc a b, G u = 0 := by
    rcases lt_or_ge (G a) 0 with hn | hn
    · have hp : 0 < G b := lt_of_not_ge fun h =>
        hgg.not_ge (mul_nonneg_of_nonpos_of_nonpos hn.le h)
      exact intermediate_value_Icc hab.le hc.continuousOn ⟨hn.le,hp.le⟩
    · have hp : G b ≤ 0 := le_of_not_gt fun h => by
        exact hgg.not_ge (mul_nonneg hn h.le)
      exact intermediate_value_Icc' hab.le hc.continuousOn ⟨hp,hn⟩
  obtain ⟨u,hu,he⟩ := hz
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_, he⟩
  · rintro rfl
    rw [he,mul_zero] at ha
    exact hfa ha
  · rintro rfl
    rw [he,mul_zero] at hb
    exact hfb hb

private theorem corrected_bound (t : ℕ → ℝ) (ht : StrictMono t) (G F : ℝ → ℝ)
    (hc : Continuous G) (n : ℕ) (hval : ∀ k : ℕ, k ≤ n → F (t k) = (-1:ℝ)^k * G (t k))
    (hn : ∀ k : ℕ, k ≤ n → F (t k) ≠ 0) :
    ∃ S : Finset ℝ, (∀ u ∈ S, t 0 ≤ u ∧ u ≤ t n ∧ G u = 0) ∧
      |2 * (∑ k ∈ Finset.range (n+1), signTest (F (t k))) - signTest (F (t n))| ≤
        2 * (S.card : ℝ) + 1 := by
  induction n with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    simp [two_mul, abs_signTest]
  | succ n ih =>
    have hs : t n < t (n+1) := ht (Nat.lt_succ_self n)
    obtain ⟨S,hS,hb⟩ := ih (fun k hk => hval k (Nat.le_succ_of_le hk))
      (fun k hk => hn k (Nat.le_succ_of_le hk))
    let w := fun k : ℕ => signTest (F (t k))
    let A := 2 * (∑ k ∈ Finset.range (n+1), w k) - w n
    change |A| ≤ _ at hb
    have he : 2 * (∑ k ∈ Finset.range (n+1+1), w k) - w (n+1) =
        A + (w n + w (n+1)) := by
      rw [Finset.sum_range_succ]
      unfold A
      ring
    have htail (u : ℝ) (hu : u ∈ S) : t 0 ≤ u ∧ u ≤ t (n+1) ∧ G u = 0 :=
      ⟨(hS u hu).1, (hS u hu).2.1.trans hs.le, (hS u hu).2.2⟩
    by_cases hsum : w n + w (n+1) = 0
    · refine ⟨S,htail,?_⟩
      change |2 * (∑ k ∈ Finset.range (n+1+1), w k) - w (n+1)| ≤ _
      rw [he, hsum, add_zero]
      exact hb
    · obtain ⟨u,hu,hu',hz⟩ := adjacent hs G F hc (hval n (Nat.le_succ _)) (hval _ le_rfl)
        (hn n (Nat.le_succ _)) (hn _ le_rfl) hsum
      have hout : u ∉ S := fun huS => hu.not_ge (hS u huS).2.1
      refine ⟨insert u S,?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact ⟨(ht.monotone (Nat.zero_le n)).trans hu.le,hu'.le,hz⟩
        · exact htail v hv'
      · change |2 * (∑ k ∈ Finset.range (n+1+1), w k) - w (n+1)| ≤ _
        rw [he, Finset.card_insert_of_notMem hout, Nat.cast_add, Nat.cast_one]
        apply (abs_add_le _ _).trans
        have hpair : |w n + w (n+1)| ≤ 2 := by
          apply (abs_add_le _ _).trans
          simp only [w, abs_signTest]
          norm_num
        linarith

theorem alternate {d R x : ℝ} (hd : 0 < d) {N : ℕ} (hl : -R ≤ x) (hr : x + N*d ≤ R)
    (G F : ℝ → ℝ) (hc : Continuous G)
    (hval : ∀ k : ℕ, k < N → F (x+k*d) = (-1:ℝ)^k * G (x+k*d))
    (hn : ∀ k : ℕ, k < N → F (x+k*d) ≠ 0) :
    ∃ S : Finset ℝ, (∀ u ∈ S, |u| ≤ R ∧ G u = 0) ∧
      |∑ k ∈ Finset.range N, signTest (F (x+k*d))| ≤ (S.card : ℝ) + 1 := by
  cases N with
  | zero => exact ⟨∅, by simp⟩
  | succ n =>
    let t := fun k : ℕ => x + (k:ℝ)*d
    have ht : StrictMono t := by
      intro i j hij
      dsimp [t]
      linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hij) hd]
    obtain ⟨S,hS,hb⟩ := corrected_bound t ht G F hc n
      (fun k hk => hval k (Nat.lt_succ_of_le hk)) (fun k hk => hn k (Nat.lt_succ_of_le hk))
    refine ⟨S,?_,?_⟩
    · intro u hu
      obtain ⟨ha,hb,hz⟩ := hS u hu
      have h₀ : t 0 = x := by simp [t]
      have he : t (n+1) ≤ R := hr
      rw [h₀] at ha
      exact ⟨abs_le.mpr ⟨hl.trans ha, hb.trans ((ht (Nat.lt_succ_self n)).le.trans he)⟩,hz⟩
    · let A := ∑ k ∈ Finset.range (n+1), signTest (F (t k))
      let b := signTest (F (t n))
      have he := abs_add_le (2*A-b) b
      rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
      have hv : |b| = 1 := abs_signTest _
      change |2*A-b| ≤ _ at hb
      change |A| ≤ _
      linarith

end RiemannResearch.Analysis.MellinSampleAlternation
