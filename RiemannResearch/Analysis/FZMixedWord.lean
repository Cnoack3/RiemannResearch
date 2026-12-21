import RiemannResearch.Analysis.CoprimeRatioPrimeWord
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Dyadic rational samples with a vanishing FMZ coefficient

Use the midpoint of a dyadic cell containing exp u. The numerator
is odd, and the denominator is a power of two. Both exceed one.
Every sample therefore uses the signed mixed remainder alone.
-/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ActualInfinitePrimeTorus

def wordScale (m : ℕ) := (2^m : ℕ)^4

theorem wordScale_pos (m : ℕ) : 0 < wordScale m := by
  unfold wordScale
  positivity

def wordCell (m : ℕ) (u : ℝ) : ℕ :=
  wordScale m + ⌊(wordScale m : ℝ)*(Real.exp u-1)⌋₊

def wordRatio (m : ℕ) (u : ℝ) : MixedRatio :=
  ⟨(2*wordCell m u+1,2*wordScale m),by
    have hs := wordScale_pos m
    have hx : 0 < wordCell m u := by unfold wordCell; omega
    refine ⟨by dsimp; omega,by dsimp; omega,?_⟩
    have ho : Nat.Coprime (2*wordCell m u+1) 2 :=
      Nat.coprime_two_right.mpr ⟨wordCell m u,rfl⟩
    exact ho.mul_right ((ho.pow_right m).pow_right 4)⟩

def mixedTap (m : ℕ) (u : ℝ) := mixedRatioWord (wordRatio m u)

def tapLog (m : ℕ) (u : ℝ) :=
  Real.log (((2 : ℝ)*wordCell m u+1)/(2*wordScale m))

def mixedSample (T : ℝ) (m : ℕ) (u : ℝ) :=
  (T : ℂ) * wordRemainder T (mixedTap m u)

theorem mixedTap_frequency (m : ℕ) (u : ℝ) :
    wordFrequency (mixedTap m u) = tapLog m u := by
  simp [mixedTap,mixedRatioWord_frequency,wordRatio,tapLog]

theorem mixedSample_exact {T : ℝ} (ht : 0 < T) (m : ℕ) (u : ℝ) :
    mixedSample T m u = ordinateSum T (tapLog m u) := by
  rw [mixedSample,mixedTap,mixedRatioWord_remainder_eq_ordinate,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  simp [wordRatio,tapLog]

private theorem log_above_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.log x - Real.log y ≤ |x-y| := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  rw [← Real.log_div hxp.ne' hyp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hxp hyp)).trans ?_
  rw [div_sub_one hyp.ne',div_le_iff₀ hyp]
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy)

theorem tapLog_error (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |tapLog m u-u| ≤ 1/((2 : ℝ)^m)^4 := by
  have hs : (0 : ℝ) < wordScale m := by exact_mod_cast wordScale_pos m
  have hx := Real.one_le_exp_iff.mpr hu
  let y := ((2 : ℝ)*wordCell m u+1)/(2*wordScale m)
  have hy : 1 ≤ y := by
    unfold y wordCell
    rw [le_div_iff₀ (by positivity),Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) ⌊(wordScale m : ℝ)*(Real.exp u-1)⌋₊]
  have he : |y-Real.exp u| ≤ 1/(wordScale m : ℝ) := by
    have hl := Nat.floor_le (mul_nonneg hs.le (sub_nonneg.mpr hx))
    have hr := Nat.lt_floor_add_one ((wordScale m : ℝ)*(Real.exp u-1))
    have h₁ : y * (2*wordScale m) = 2*wordCell m u + (1 : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    rw [wordCell,Nat.cast_add] at h₁
    rw [abs_le,← neg_div]
    constructor
    · rw [div_le_iff₀ hs]
      linarith only [hr,h₁]
    rw [le_div_iff₀ hs]
    linarith only [hl,h₁]
  have hlog : |Real.log y - Real.log (Real.exp u)| ≤ |y-Real.exp u| := by
    have h' := log_above_one hx hy
    rw [abs_sub_comm] at h'
    exact abs_le.mpr ⟨by linarith,log_above_one hy hx⟩
  rw [Real.log_exp] at hlog
  have hp : (wordScale m : ℝ) = ((2 : ℝ)^m)^4 := by simp [wordScale]
  rw [← hp]
  exact hlog.trans he

theorem mixedTap_separated {T : ℝ} (ht : 0 < T) {m : ℕ} (hm : 4 ≤ (2 : ℝ) ^ m)
    (hs : T ≤ (2 : ℝ) ^ m) {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k) :
    1/(4*T) ≤ wordFrequency (mixedTap m (u+k/(2*T))) - wordFrequency (mixedTap m u) := by
  have h₁ := abs_le.mp (tapLog_error m hu)
  have h₂ := abs_le.mp (tapLog_error m (show 0 ≤ u+k/(2*T) by positivity))
  have h₃ : 1/((2 : ℝ)^m)^4 ≤ 1/(8*T) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hx := pow_le_pow_left₀ (by norm_num) hm 3
    rw [pow_succ]
    exact mul_le_mul (by linarith) hs ht.le (by positivity)
  have h₄ : 1/(2*T) ≤ (k : ℝ)/(2*T) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  rw [mixedTap_frequency,mixedTap_frequency]
  have hd : 1/(2*T) - 2*(1/(8*T)) = 1/(4*T) := by field_simp; ring
  linarith only [h₁.2,h₂.1,h₃,h₄,hd]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixedSample_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedSample_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.tapLog_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tapLog_error

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixedTap_separated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedTap_separated

end RiemannResearch.Analysis.AnnularPairs
