import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.FMZTwinDiagonal
import RiemannResearch.Analysis.SievedPrimeLandau
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Squared leakage of a short prime-ordinate Gram row

Adapt the nearest-power argument of FMZSimpleDiagonal.ratio_bound
(Ford, Meng and Zaharescu, arXiv:1511.06814, Lemma 1) to a moving log ratio.
Retain the inverse distance before squaring and summing over the other sites.
All traces use the same actual positive zero occurrences with multiplicities.
-/

noncomputable section
open Zeta23 Finset
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.ShiftedGramLeakage
open ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate FMZQuantitativeEndpoint
open MarkedHalfMass

theorem short_trace (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → 0 < u → u ≤ 1/4 →
      |waveRe T u| ≤ C * (Real.log (T+3)^2 + Real.log (T+3)/u) + 2 := by
  obtain ⟨C,hC,h⟩ := small_FMZ_landau
  refine ⟨C,hC,?_⟩
  intro T u ht hu hv
  let q := nearestPrimePower u
  have hq : (2:ℝ) ≤ q := by
    obtain ⟨p,k,hp,hk,hq⟩ := (nearestPrimePower_spec u).1
    dsimp [q]
    rw [hq]
    exact_mod_cast (hp.two_le.trans (le_self_pow₀ hp.one_lt.le (by omega : k ≠ 0)))
  have hqL : 1/2 ≤ Real.log q := by
    have hq' := sub_le_mul_log_sub (show (0:ℝ)<1 by norm_num) (by norm_num : (1:ℝ) ≤ 2)
    rw [Real.log_one] at hq'
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hq]
  have hdiff : 0 < |u - Real.log q| := abs_pos.mpr (by linarith)
  have hker : ‖(((Λ q : ℝ)/(2*Real.pi) : ℝ):ℂ) *
      finitePhaseKernel 0 T (u - Real.log q)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
    refine (mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le (abs_pos.mp hdiff) 0 T)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log (n:=q)) (by positivity : 0 ≤ 2*Real.pi))
        (by positivity)).trans ?_
    field_simp
    rw [abs_of_neg (by linarith : u - Real.log q < 0)]
    nlinarith [Real.pi_gt_three]
  specialize h T u ht hu (by linarith)
  rw [landau_eq_ordinate_of_cutoff T _
    (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1)] at h
  have hsub (a b : ℂ) : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (a+b) b
  have hsum := (hsub _ _).trans (add_le_add h hker)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsum
  refine (Complex.abs_re_le_norm (ordinateSum T u)).trans ?_
  have he := le_mul_of_one_le_left (norm_nonneg (ordinateSum T u))
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ u/2))
  exact he.trans hsum

private theorem range_bound (n : ℕ) :
    (∑ k ∈ range n, 1 / ((k : ℝ) + 1)^2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    refine (add_le_add ih (le_refl _)).trans ?_
    field_simp
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

private theorem side_bound (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑S : Set ℕ)) :
    (∑ b ∈ S, 1 / ((f b : ℝ) + 1)^2) ≤ 2 := by
  have e : (∑ k ∈ S.image f, 1 / ((k : ℝ) + 1)^2) =
      ∑ b ∈ S, 1 / ((f b : ℝ) + 1)^2 := sum_image hf
  rw [← e]
  let n := (S.image f).sup id + 1
  have hs : S.image f ⊆ range n := by
    intro b hb
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hb))
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((range_bound n).trans (sub_le_self _ (by positivity)))

theorem gap_sum (Q : Finset ℕ) (a : ℕ) :
    (∑ b ∈ Q.erase a, 1 / |(a : ℝ) - b|^2) ≤ 4 := by
  let S := Q.erase a
  have hl : (∑ b ∈ S.filter (· < a), 1 / |(a : ℝ) - b|^2) ≤ 2 := by
    refine le_trans ?_ (side_bound (S.filter (· < a)) (fun b => a - (b+1)) ?_)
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
  have hr : (∑ b ∈ S.filter (fun b => ¬b < a), 1 / |(a : ℝ) - b|^2) ≤ 2 := by
    refine le_trans ?_ (side_bound (S.filter (fun b => ¬b < a)) (fun b => b - (a+1)) ?_)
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
  have hs := add_le_add hl hr
  rw [sum_filter_add_sum_filter_not] at hs
  exact hs.trans (by norm_num)

def freq (a b : ℕ) := |Real.log a - Real.log b|

def energy (T : ℝ) (a b : ℕ) : ℝ :=
  if freq a b ≤ 1/4 then (waveRe T (freq a b))^2 else 0

theorem energy_self (T : ℝ) (a : ℕ) : energy T a a = (Ncount 0 T : ℝ)^2 := by
  have h : freq a a = 0 := by simp [freq]
  rw [energy, h, if_pos (by norm_num : (0 : ℝ) ≤ 1/4), trace_copies]
  simp only [mul_zero, Real.cos_zero, sum_const, card_univ, card_copies,
    nsmul_eq_mul, mul_one]

theorem row_split (T : ℝ) (Q : Finset ℕ) (a : ℕ) :
    (∑ b ∈ Q, energy T a b) =
      (if a ∈ Q then (Ncount 0 T : ℝ)^2 else 0) + ∑ b ∈ Q.erase a, energy T a b := by
  by_cases ha : a ∈ Q
  · rw [if_pos ha, ← energy_self T a, add_comm, sum_erase_add _ _ ha]
  · rw [if_neg ha, erase_eq_of_notMem ha, zero_add]

theorem gap_le {Y : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haY : (a : ℝ) ≤ Y) (hbY : (b : ℝ) ≤ Y) :
    |(a : ℝ) - b| ≤ Y * freq a b := by
  have ha' : (0 : ℝ) < a := by positivity
  have hb' : (0 : ℝ) < b := by positivity
  unfold freq
  rcases le_total (a : ℝ) b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha' h)), neg_sub, neg_sub]
    have hm := mul_le_mul_of_nonneg_right hbY (sub_nonneg.mpr (Real.log_le_log ha' h))
    linarith only [hm, sub_le_mul_log_sub ha' h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb' h))]
    have hm := mul_le_mul_of_nonneg_right haY (sub_nonneg.mpr (Real.log_le_log hb' h))
    linarith only [hm, sub_le_mul_log_sub hb' h]

theorem row_leakage (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T Y : ℝ, 9 ≤ T → ∀ (a : ℕ) (Q : Finset ℕ),
      0 < a → (a : ℝ) ≤ Y → (∀ b ∈ Q, 0 < b ∧ (b : ℝ) ≤ Y) →
      (∑ b ∈ Q.erase a, energy T a b) ≤
        (Q.card : ℝ) * (2 * (C * Real.log (T+3)^2 + 2)^2) +
          8 * (C * Real.log (T+3) * Y)^2 := by
  obtain ⟨C,hC,h⟩ := short_trace rh
  refine ⟨C,hC,?_⟩
  intro T Y ht a Q ha haY hQ
  let L := Real.log (T+3)
  let A := C * L^2 + 2
  let B := C * L * Y
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) haY
  calc
    _ ≤ ∑ b ∈ Q.erase a, (2 * A^2 + 2 * B^2 * (1 / |(a : ℝ) - b|^2)) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      obtain ⟨hb0,hbY⟩ := hQ b hm
      have hd : 0 < |(a : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr
        (by exact_mod_cast Ne.symm hne))
      have hg := gap_le ha hb0 haY hbY
      have hu : 0 < freq a b := pos_of_mul_pos_right (hd.trans_le hg) hY.le
      unfold energy
      split
      · next hv =>
        have hu' : L / freq a b ≤ L * Y / |(a : ℝ) - b| :=
          (div_le_div_iff₀ hu hd).mpr (by
            linarith only [mul_le_mul_of_nonneg_left hg hL])
        have hx : |waveRe T (freq a b)| ≤ A + B / |(a : ℝ) - b| := by
          refine (h T _ ht hu hv).trans ?_
          change C * (L^2 + L / freq a b) + 2 ≤ _
          unfold A B
          have he := mul_le_mul_of_nonneg_left hu' hC.le
          rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc] at he
          rw [mul_add, ← mul_div_assoc]
          linarith only [he]
        have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at hs
        refine hs.trans ?_
        have hsq := sq_nonneg (A - B / |(a : ℝ) - b|)
        calc
          _ ≤ 2 * A^2 + 2 * (B / |(a : ℝ) - b|)^2 := by linarith only [hsq]
          _ = _ := by rw [div_pow]; ring
      · positivity
    _ = ((Q.erase a).card : ℝ) * (2 * A^2) + 2 * B^2 *
        ∑ b ∈ Q.erase a, 1 / |(a : ℝ) - b|^2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (Q.card : ℝ) * (2 * A^2) + 8 * B^2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
          (by positivity)
      · linarith only [mul_le_mul_of_nonneg_left (gap_sum Q a) (sq_nonneg B)]

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.short_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_trace

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.gap_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_sum

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.energy_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_self

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.row_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_split

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.row_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_leakage

/--
info: 'RiemannResearch.Analysis.ShiftedGramLeakage.gap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_le

end RiemannResearch.Analysis.ShiftedGramLeakage
