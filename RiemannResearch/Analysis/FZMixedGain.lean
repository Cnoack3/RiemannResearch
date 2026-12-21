import RiemannResearch.Analysis.FZMixedReflection
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftSecond
import Mathlib.Tactic

/-!
# Joint cost of the low reflected frequencies

Separated low sines have negative limiting cross terms. The limit
is U times the identity minus the matrix with entries min(a,b).
Keeping these terms improves the one-reflection bound.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace

def rampEntry (r a b : ℝ) := (if a = b then 1/r+r/3 else 0) - min a b

private theorem entry_limit (hRH : RiemannHypothesis) {r a b : ℝ}
    (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) (hu : (a + b) / 2 + r ≤ 1)
    (hs : a = b ∨ 2 * r ≤ |a - b|) :
    Tendsto (fun T => sineEntry T r a b) atTop (𝓝 (rampEntry r a b)) := by
  have h := shifted_ramp hRH hr (c:=(a+b)/2) (by linarith) hu
  simp_rw [sineEntry_exact]
  rcases hs with he|he
  · subst b
    rw [rampEntry,if_pos rfl,min_self,sub_self,abs_zero,zero_div]
    rw [show (a+a)/2 = a by ring] at h ⊢
    exact (shifted_center hRH hr (by linarith)).sub h
  have hne : a ≠ b := by intro hx; rw [hx,sub_self,abs_zero] at he; linarith
  have hz := abs_le.mpr (show -(a+b) ≤ a-b ∧ a-b ≤ a+b from ⟨by linarith,by linarith⟩)
  have hlo := shifted_ramp hRH hr (c:=|a-b|/2) (by linarith) (by linarith)
  have hv : rampEntry r a b = |a-b|/2 - (a+b)/2 := by
    rw [rampEntry,if_neg hne]
    rcases le_total a b with h'|h'
    · rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h')]
      ring
    rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
    ring
  rw [hv]
  exact hlo.sub h

structure ReflectedNodes {n : ℕ} (r c : ℝ) (d : Fin n → ℝ) : Prop where
  pos : ∀ i, r ≤ d i
  high : ∀ i, d i ≤ 2 * (1 - r) - c
  sep : ∀ i j, i ≠ j → 2 * r ≤ |d i - d j|

theorem reflMajor_limit (hRH : RiemannHypothesis) {n : ℕ} {r c : ℝ} {d : Fin n → ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hc : 1 ≤ c) (hd : ReflectedNodes r c d) (t : ℝ) :
    Tendsto (fun T => reflMajor c t (shiftedPairs T r 0) d (sineEntry T r)) atTop
      (𝓝 (reflMajor c t (1/r+r/3) d (rampEntry r))) := by
  have hi (i : Fin n) : Tendsto (fun T => sineEntry T r c (d i)) atTop
      (𝓝 (rampEntry r c (d i))) := by
    apply entry_limit hRH hr (hr'.trans hc) (hd.pos i) (by linarith [hd.high i])
    right
    exact le_trans (by linarith [hd.high i] : 2*r ≤ c-d i) (le_abs_self _)
  have hj (i j : Fin n) : Tendsto (fun T => sineEntry T r (d i) (d j)) atTop
      (𝓝 (rampEntry r (d i) (d j))) := by
    apply entry_limit hRH hr (hd.pos i) (hd.pos j) (by linarith [hd.high i,hd.high j])
    by_cases he : i = j
    · exact Or.inl (congrArg d he)
    exact Or.inr (hd.sep i j he)
  unfold reflMajor
  exact ((shifted_center hRH hr hr').add
    ((tendsto_finsetSum _ fun i _ => (hi i).const_mul (d i)).const_mul (2*t))).add
      ((tendsto_finsetSum _ fun i _ =>
        (tendsto_finsetSum _ fun j _ => (hj i j).const_mul (d j)).const_mul (d i)).const_mul (t^2))

def reflectedMass {n : ℕ} (d : Fin n → ℝ) := ∑ i, d i ^ 2

theorem ramp_major {n : ℕ} {r c : ℝ} {d : Fin n → ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : ReflectedNodes r c d) (t w : ℝ)
    (hw : ∀ i, w * d i ≤ 1) :
    reflMajor c t (1/r+r/3) d (rampEntry r) ≤
      1/r+r/3 - 2*t*reflectedMass d + t^2*((1/r+r/3-w*reflectedMass d)*reflectedMass d) := by
  let U := 1/r+r/3
  have hp (i) : 0 < d i := hr.trans_le (hd.pos i)
  have hu (i) : d i < 1 := by linarith [hd.high i]
  have h₁ : (∑ i, d i*rampEntry r c (d i)) = -reflectedMass d := by
    unfold reflectedMass
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rampEntry,if_neg (by linarith [hu i] : c ≠ d i),min_eq_right (by linarith [hu i])]
    ring
  have h₂ (i : Fin n) : (∑ j, d j*rampEntry r (d i) (d j)) ≤ (U-w*reflectedMass d)*d i := by
    have hj (j) : d j*rampEntry r (d i) (d j) ≤
        (if j = i then U*d i else 0) - w*(d j)^2*d i := by
      have hmin : w*d i*d j ≤ min (d i) (d j) := by
        apply le_min _ (mul_le_of_le_one_left (hp j).le (hw i))
        rw [mul_right_comm]
        exact mul_le_of_le_one_left (hp i).le (hw j)
      have he : d i = d j ↔ j = i := by
        constructor
        · intro he
          by_contra hn
          have hs := hd.sep i j (Ne.symm hn)
          rw [he,sub_self,abs_zero] at hs
          linarith
        exact fun h => congrArg d h.symm
      simp only [rampEntry,he]
      split_ifs with h
      · subst j
        unfold U
        linarith only [mul_le_mul_of_nonneg_left hmin (hp i).le]
      linarith only [mul_le_mul_of_nonneg_left hmin (hp j).le]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)).trans_eq ?_
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    simp [reflectedMass,sub_mul]
  have h₃ : (∑ i, d i*(∑ j, d j*rampEntry r (d i) (d j))) ≤
      (U-w*reflectedMass d)*reflectedMass d := by
    rw [show (U-w*reflectedMass d)*reflectedMass d = ∑ i, (U-w*reflectedMass d)*d i^2 from
      Finset.mul_sum _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (h₂ i) (hp i).le).trans_eq (by ring)
  rw [reflMajor,h₁,mul_neg,← sub_eq_add_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reflMajor_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflMajor_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.ramp_major' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ramp_major

end RiemannResearch.Analysis.AnnularPairs
