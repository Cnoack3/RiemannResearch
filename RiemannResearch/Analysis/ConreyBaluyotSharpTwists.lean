/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotTwistedMoment
import RiemannResearch.Analysis.ConreyBaluyotPrimitiveTwistAssembly
import RiemannResearch.Analysis.ConreyBaluyotPositiveMellinWeight
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff
import RiemannResearch.Analysis.FiniteTwistedMoment
import RiemannResearch.Analysis.SelbergWeightedRadical
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sharp interval and primitive rational twists

Source: the moving-energy handoff. The first coordinate is the index
of the unconjugated coefficient, so the phase is log(q₂) - log(q₁).
The reference term is subtracted by exact finite algebra. In particular
the remainder includes the twist at (1,1). No Gaussian window or
twisted moment asymptotic is used.
-/
noncomputable section
open Complex Set
open scoped BigOperators Finset
namespace RiemannResearch.Analysis.ConreyBaluyot
open SelbergMollifier

def sharpBlockMoment (σ y T : ℝ) (N : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) *
    integerMollifier σ y N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2

def sharpExponent (y : ℝ) (N : ℕ) : ℝ := Real.log (N : ℝ) / Real.log y - 1

theorem sharpExponent_length {y : ℝ} (hy : 1 < y) {N : ℕ} (hN : 1 ≤ N) :
    ⌊y ^ (1 + sharpExponent y N)⌋₊ = N := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [sharpExponent,show 1 + (Real.log (N : ℝ) / Real.log y - 1) =
    Real.log (N : ℝ) / Real.log y by ring, Real.rpow_def_of_pos (zero_lt_one.trans hy),
    mul_div_cancel₀ _ (Real.log_pos hy).ne', Real.exp_log hn, Nat.floor_natCast]

theorem sharpBlockMoment_eq (σ T : ℝ) {y : ℝ} (hy : 1 < y) {N : ℕ} (hN : 1 ≤ N) :
    sharpBlockMoment σ y T N =
      ∫ t in T / 2..T, ‖mollifiedZeta σ y (sharpExponent y N)
        ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  simp only [sharpBlockMoment,mollifiedZeta,nonstandardMollifier_eq_integerMollifier,
    sharpExponent_length hy hN]

theorem sharpBlockMoment_le_iff_offDiagonal (σ E : ℝ) {T y : ℝ} (ht : 0 < T)
    (hy : 1 < y) {N : ℕ} (hN : 1 ≤ N) :
    sharpBlockMoment σ y T N - T / 2 ≤ E ↔
      (mollifiedSecondMomentOffDiagonal σ y (sharpExponent y N) σ (T / 2) T).re ≤
        T / 2 - mollifiedSecondMomentDiagonal σ y (sharpExponent y N) σ (T / 2) T + E := by
  rw [sharpBlockMoment_eq σ T hy hN,sub_le_iff_le_add,
    show E + T / 2 = T - T / 2 + E by ring,
    mollifiedZeta_secondMoment_le_iff_offDiagonal σ y _ σ E (by positivity) (by linarith)]
  constructor <;> intro h <;> linarith only [h]

def sharpPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 N ×ˢ Finset.Icc 1 N

def sharpRatios (N : ℕ) : Finset (ℕ × ℕ) :=
  (sharpPairs N).filter (fun q => q.1.Coprime q.2)

def sharpAmplitude (σ y : ℝ) (n : ℕ) : ℝ :=
  mellinRealCoeff σ y n * (n : ℝ) ^ (-σ)

def sharpRatioWeight (σ y : ℝ) (N : ℕ) (q : ℕ × ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (N / max q.1 q.2),
    sharpAmplitude σ y (d * q.1) * sharpAmplitude σ y (d * q.2)

def sharpTwist (σ T : ℝ) (q : ℕ × ℕ) : ℝ :=
  (Complex.finiteTwistedMoment (fun t => riemannZeta ((σ : ℂ) + (t : ℂ) * I))
    (T / 2) T (Real.log q.2 - Real.log q.1)).re

def sharpPole (σ T : ℝ) (q : ℕ × ℕ) : ℝ :=
  T / 2 * poleZeta σ * ((q.1 : ℝ) ^ (-σ) * (q.2 : ℝ) ^ (-σ))

def sharpRemainder (σ y T : ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * (sharpTwist σ T q - sharpPole σ T q)

private theorem primitive_rebuild (p : ℕ × ℕ) :
    p.1.gcd p.2 * (primitiveTwistIndex p).1 = p.1 ∧
    p.1.gcd p.2 * (primitiveTwistIndex p).2 = p.2 :=
  ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

private theorem primitive_hits {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ sharpPairs N) :
    primitiveTwistIndex p ∈ sharpRatios N := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp h₁
  obtain ⟨hc,hd⟩ := Finset.mem_Icc.mp h₂
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_left _ ha,(Nat.div_le_self _ _).trans hb⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_right _ hc,(Nat.div_le_self _ _).trans hd⟩⟩,
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ha)⟩

theorem sharpRatioWeight_fiber (σ y : ℝ) {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ sharpRatios N) :
    sharpRatioWeight σ y N q =
      ∑ p ∈ (sharpPairs N).filter (fun p => primitiveTwistIndex p = q),
        sharpAmplitude σ y p.1 * sharpAmplitude σ y p.2 := by
  obtain ⟨hmem,hcop⟩ := Finset.mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hmem
  have ha : 0 < q.1 := (Finset.mem_Icc.mp h₁).1
  have hb : 0 < q.2 := (Finset.mem_Icc.mp h₂).1
  have hm : 0 < max q.1 q.2 := ha.trans_le (le_max_left _ _)
  unfold sharpRatioWeight
  apply Finset.sum_bij (fun d _ => (d * q.1, d * q.2))
  · intro d hd
    obtain ⟨hd1,hd2⟩ := Finset.mem_Icc.mp hd
    have h := (Nat.le_div_iff_mul_le hm).mp hd2
    have hs : (d * q.1, d * q.2) ∈ sharpPairs N :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 ha,
        (Nat.mul_le_mul_left _ (le_max_left _ _)).trans h⟩,
        Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hb,(Nat.mul_le_mul_left _ (le_max_right _ _)).trans h⟩⟩
    refine Finset.mem_filter.mpr ⟨hs,?_⟩
    simp [primitiveTwistIndex,Nat.gcd_mul_left,hcop.gcd_eq_one,Nat.mul_div_cancel_left _ hd1]
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_right ha (congrArg Prod.fst h)
  · intro p hp
    obtain ⟨hp,hq'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_Icc.mp h₁
    obtain ⟨hp3,hp4⟩ := Finset.mem_Icc.mp h₂
    obtain ⟨hA,hB⟩ := primitive_rebuild p
    rw [hq'] at hA hB
    refine ⟨p.1.gcd p.2,Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ hp1, (Nat.le_div_iff_mul_le hm).mpr ?_⟩,Prod.ext hA hB⟩
    rcases le_total q.1 q.2 with h | h
    · rw [max_eq_right h,hB]; exact hp4
    · rw [max_eq_left h,hA]; exact hp2
  · intro _ _
    rfl

/-- The common multiplier cannot supply a changing Möbius sign. -/
theorem sharpRatioWeight_sign {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ sharpRatios N) :
    ∃ b : ℝ, 0 ≤ b ∧ sharpRatioWeight σ y N q =
      ((ArithmeticFunction.moebius q.1 * ArithmeticFunction.moebius q.2 : ℤ) : ℝ) * b := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  have ha : 0 < q.1 := (Finset.mem_Icc.mp h₁).1
  have hb : 0 < q.2 := (Finset.mem_Icc.mp h₂).1
  let f := fun n : ℕ => (weight σ (y / n)).re / (weight σ y).re * (n : ℝ) ^ (-σ)
  have hf (n : ℕ) (hn : 0 < n) : 0 ≤ f n := mul_nonneg
    (div_nonneg (weight_re_pos_of_pos hσ (div_pos hy (Nat.cast_pos.mpr hn))).le
      (weight_re_pos_of_pos hσ hy).le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨∑ d ∈ Finset.Icc 1 (N / max q.1 q.2),
    if Squarefree d ∧ d.Coprime q.1 ∧ d.Coprime q.2 then f (d*q.1) * f (d*q.2) else 0,?_,?_⟩
  · apply Finset.sum_nonneg
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    split_ifs
    · exact mul_nonneg (hf _ (Nat.mul_pos hd0 ha)) (hf _ (Nat.mul_pos hd0 hb))
    · exact le_rfl
  · rw [sharpRatioWeight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have he := congrArg (Int.cast : ℤ → ℝ) (moebius_common_multiplier_product d q.1 q.2)
    simp only [Int.cast_mul,apply_ite,Int.cast_zero] at he
    unfold sharpAmplitude mellinRealCoeff
    dsimp only [f]
    split_ifs at he ⊢ <;> rw [Int.cast_mul] <;> linear_combination
      ((weight σ (y / (d * q.1 : ℕ))).re / (weight σ y).re *
        ((d * q.1 : ℕ) : ℝ) ^ (-σ) * ((weight σ (y / (d * q.2 : ℕ))).re /
          (weight σ y).re * ((d * q.2 : ℕ) : ℝ) ^ (-σ))) * he

theorem sharpRatioWeight_sum (σ y : ℝ) (N : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * F q =
      ∑ p ∈ sharpPairs N, sharpAmplitude σ y p.1 * sharpAmplitude σ y p.2 *
        F (primitiveTwistIndex p) := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := primitiveTwistIndex)
    (t := sharpRatios N) (fun p hp => primitive_hits hp)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [sharpRatioWeight_fiber σ y hq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

private theorem sharpTwist_primitive (σ T : ℝ) {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ sharpPairs N) : sharpTwist σ T (primitiveTwistIndex p) = sharpTwist σ T p := by
  obtain ⟨h₁,_⟩ := Finset.mem_product.mp hp
  have ha : 0 < p.1 := (Finset.mem_Icc.mp h₁).1
  have hq := primitive_hits hp
  obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  obtain ⟨hA,hB⟩ := primitive_rebuild p
  have hlog {d m n : ℕ} (hd : 0 < d) (hm : 0 < m) (h : d * m = n) :
      Real.log n = Real.log d + Real.log m := by
    rw [← h,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hg' := Nat.gcd_pos_of_pos_left p.2 ha
  unfold sharpTwist
  rw [hlog hg' (Finset.mem_Icc.mp h₃).1 hA, hlog hg' (Finset.mem_Icc.mp h₄).1 hB,
    add_sub_add_left_eq_sub]

theorem sharpBlockMoment_grouped (σ : ℝ) {T y : ℝ} (ht : 0 < T)
    (hy : 1 < y) {N : ℕ} (hN : 1 ≤ N) :
    sharpBlockMoment σ y T N =
      ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpTwist σ T q := by
  rw [sharpRatioWeight_sum, sharpBlockMoment_eq σ T hy hN]
  have h := congrArg Complex.re (mollifiedZeta_secondMoment_eq_twisted σ y (sharpExponent y N)
    σ (show 0 < T / 2 by positivity) (show T / 2 ≤ T by linarith))
  simp only [Complex.ofReal_re,Complex.re_sum,sharpExponent_length hy hN] at h
  rw [h,sharpPairs,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hp : (d,e) ∈ sharpPairs N := Finset.mem_product.mpr ⟨hd,he⟩
  rw [sharpTwist_primitive σ T hp]
  have hA (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      mollifierAmplitude σ y σ n = (sharpAmplitude σ y n : ℂ) := by
    rw [sharpAmplitude, Complex.ofReal_mul,
      mellinRealCoeff_eq (zero_lt_one.trans hy) (Finset.mem_Icc.mp hn).1]
    rfl
  rw [hA d hd,hA e he,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

def sharpPower (b : ℝ) (q : ℕ × ℕ) : ℝ :=
  (q.1 : ℝ) ^ (-b) * (q.2 : ℝ) ^ (-b)

private theorem sharpPower_entry (σ y b : ℝ) {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ sharpPairs N) :
    let c := fun n : ℕ => sharpAmplitude σ y n * (n : ℝ) ^ (-b)
    sharpAmplitude σ y p.1 * sharpAmplitude σ y p.2 * sharpPower b (primitiveTwistIndex p) =
      c p.1 * c p.2 * (p.1.gcd p.2 : ℝ) ^ (2 * b) := by
  obtain ⟨h₁,_⟩ := Finset.mem_product.mp hp
  have ha : 0 < p.1 := (Finset.mem_Icc.mp h₁).1
  let g := p.1.gcd p.2
  have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ ha)
  have aux {n m : ℕ} (he : g * m = n) :
      (m : ℝ) ^ (-b) = (n : ℝ) ^ (-b) * (g : ℝ) ^ b := by
    have hm : (m : ℝ) = n / (g : ℝ) := by
      rw [← he,Nat.cast_mul,mul_div_cancel_left₀ _ hg.ne']
    rw [hm,Real.div_rpow (Nat.cast_nonneg _) hg.le, Real.rpow_neg hg.le,div_inv_eq_mul]
  obtain ⟨hA,hB⟩ := primitive_rebuild p
  dsimp only [sharpPower]
  rw [aux hA,aux hB,show 2 * b = b + b by ring,Real.rpow_add hg]
  unfold g
  ring

theorem sharpPower_grouped (σ y b : ℝ) (N : ℕ) :
    ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpPower b q =
      gcdForm (2 * b) N (fun n => sharpAmplitude σ y n * (n : ℝ) ^ (-b)) := by
  rw [sharpRatioWeight_sum,gcdForm,sharpPairs,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  exact sharpPower_entry σ y b (N := N) (p := (d,e)) (Finset.mem_product.mpr ⟨hd,he⟩)

theorem sharpPole_grouped (σ y T : ℝ) (N : ℕ) :
    ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpPole σ T q =
      T / 2 * firstPoleFactor σ y N := by
  have he : (fun n : ℕ => sharpAmplitude σ y n * (n : ℝ) ^ (-σ)) = poleCoeff σ y := by
    funext n
    unfold sharpAmplitude poleCoeff
    rw [mul_assoc, show -(2 * σ) = -σ * 2 by ring,
      Real.rpow_mul (Nat.cast_nonneg _) (-σ),Real.rpow_two,pow_two]
  rw [firstPoleFactor,← he,← sharpPower_grouped,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  unfold sharpPole sharpPower
  ring

theorem sharpBlockMoment_decomposition (σ : ℝ) {T y : ℝ} (ht : 0 < T)
    (hy : 1 < y) {N : ℕ} (hN : 1 ≤ N) :
    sharpBlockMoment σ y T N = T / 2 * firstPoleFactor σ y N + sharpRemainder σ y T N := by
  rw [sharpBlockMoment_grouped σ ht hy hN,sharpRemainder]
  simp_rw [mul_sub,Finset.sum_sub_distrib,sharpPole_grouped]
  ring

end RiemannResearch.Analysis.ConreyBaluyot
