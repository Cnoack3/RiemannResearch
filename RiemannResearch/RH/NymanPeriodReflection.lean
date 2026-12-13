import RiemannResearch.Analysis.ReflectedPeriodTail
import RiemannResearch.RH.NymanPeriodCertificates
import RiemannResearch.RH.NymanRationalPeriod
import RiemannResearch.RH.WeilExplicitFormula.MV.Spacing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reflection of a rational Nyman period

The sawtooth identity pairs the residual at u with the residual at Q-u.
A single generator at 1/Q cancels the reflection sum on the entire grid.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

private theorem avoid_int (a : ℝ) (ha : 0 < a) :
    ∀ᵐ u : ℝ, ∀ z : ℤ, a*u ≠ z := by
  apply ae_all_iff.mpr
  intro z
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) ((z : ℝ)/a)] with u hu
  exact fun h => hu ((eq_div_iff ha.ne').mpr (by rwa [mul_comm]))

private theorem mirror_floor {x p : ℝ} (hp : ∃ z : ℤ, p = z)
    (hx : ∀ z : ℤ, x ≠ z) : (⌊p-x⌋ : ℝ) = p - ⌊x⌋ - 1 := by
  obtain ⟨z,rfl⟩ := hp
  have h : ⌊(z : ℝ)-x⌋ = z - ⌊x⌋ - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · linarith [Int.lt_floor_add_one x]
    · linarith [(Int.floor_le x).lt_of_ne (Ne.symm (hx ⌊x⌋))]
  rw [h]
  push_cast
  rfl

variable {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)

def reciprocalResidual (u : ℝ) : ℂ :=
  1 - ∑ i ∈ S, c i * ((a i * ⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ)

def reflectionSum : ℂ := 2 - ∑ i ∈ S, c i * (1 - (a i : ℂ))

theorem reciprocalResidual_reflect (Q : ℕ) (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    ∀ᵐ u : ℝ, reciprocalResidual S a c (Q-u) =
      reflectionSum S a c - reciprocalResidual S a c u := by
  have h : ∀ᵐ u : ℝ, ∀ i ∈ S, ∀ z : ℤ, a i*u ≠ z :=
    (ae_ball_iff S.countable_toSet).mpr fun i hi => avoid_int _ (ha i hi).1
  filter_upwards [avoid_int 1 zero_lt_one, h] with u hu hv
  simp only [one_mul] at hu
  have hf := mirror_floor (p := Q) ⟨Q,by simp⟩ hu
  unfold reciprocalResidual reflectionSum
  have he : (∑ i ∈ S, c i * ((a i * ⌊(Q : ℝ)-u⌋ - ⌊a i*((Q : ℝ)-u)⌋ : ℝ) : ℂ)) +
      (∑ i ∈ S, c i * ((a i * ⌊u⌋ - ⌊a i*u⌋ : ℝ) : ℂ)) =
      ∑ i ∈ S, c i * (1 - (a i : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_sub (a i) (Q : ℝ), mirror_floor (hp i hi) (hv i hi), hf]
    push_cast
    ring
  linear_combination -he

private theorem residual_initial {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) : reciprocalResidual S a c u = 1 := by
  have hf : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu.1.le,hu.2⟩
  have hg (i) (hi : i ∈ S) : ⌊a i*u⌋ = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    exact ⟨mul_nonneg (ha i hi).1.le hu.1.le,
      (mul_lt_of_lt_one_left hu.1 (ha i hi).2).trans hu.2⟩
  unfold reciprocalResidual
  rw [Finset.sum_eq_zero (fun i hi => by simp [hf, hg i hi]), sub_zero]

private theorem residual_shift (u : ℝ) (Q : ℕ)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    reciprocalResidual S a c (u+Q) = reciprocalResidual S a c u := by
  unfold reciprocalResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨z,hz⟩ := hp i hi
  rw [mul_add, hz, Int.floor_add_intCast, Int.floor_add_natCast]
  push_cast
  have hz' : (a i : ℂ) * Q = z := by exact_mod_cast hz
  rw [← hz']
  ring

private theorem flat_cell {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (z : ℂ)
    (he : ∀ᵐ u : ℝ, u ∈ Ioo l r → reciprocalResidual S a c u = z) :
    (∫ u in l..r, reciprocalTrialLoss S a c u / u^2) = ‖z‖^2 * (l⁻¹ - r⁻¹) := by
  rw [intervalIntegral.integral_of_le hlr]
  have heq : (fun u => reciprocalTrialLoss S a c u / u^2) =ᵐ[volume.restrict (Ioc l r)]
      (fun u => ‖z‖^2 * (1 / u^2)) := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioc,
      Measure.ae_ne (volume.restrict (Ioc l r)) r] with u h hu hn
    change ‖reciprocalResidual S a c u‖^2 / u^2 = _
    rw [h ⟨hu.1, lt_of_le_of_ne hu.2 hn⟩]
    ring
  rw [integral_congr_ae heq, integral_const_mul]
  have hi := Zeta23.MV.Adm.integral_inv_sq_Icc (a := l) (b := r) (c := 0) hlr (Or.inl hl)
  rw [integral_Icc_eq_integral_Ioc] at hi
  simp only [sub_zero] at hi
  simp only [one_div, hi]

/-- Exact contributions from the two unit cells straddling the period boundary. -/
def boundaryLoss (Q : ℝ) : ℝ :=
  ‖reflectionSum S a c - 1‖^2 * ((Q-1)⁻¹ - Q⁻¹) + (Q⁻¹ - (Q+1)⁻¹)

private theorem loss_reg {l r : ℝ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    IntervalIntegrable (fun u => reciprocalTrialLoss S a c u / u^2) volume l r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
    ((reciprocalTrial_full_integral S a c).2.mono_set fun _ hx => hl.trans hx.1.le)

def halfLoss (Q : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..Q/2, reciprocalTrialLoss S a c u / u^2

def mirrorLoss (Q : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..Q/2, ‖reflectionSum S a c - reciprocalResidual S a c u‖^2 / (Q-u)^2

/-- Folding keeps the sign of the mixed term and both endpoint losses. -/
theorem periodLoss_eq_folded (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    periodLoss S a c Q = halfLoss S a c Q + mirrorLoss S a c Q + boundaryLoss S a c Q := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : (1 : ℝ) ≤ Q/2 := by linarith
  let f := fun u => reciprocalTrialLoss S a c u / u^2
  have left := flat_cell S a c (l := Q-1) (r := Q) (by linarith) (by linarith)
    (reflectionSum S a c - 1) (by
      filter_upwards [reciprocalResidual_reflect S a c Q ha hp] with u h hu
      have hx : (Q : ℝ)-u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [residual_initial S a c hx ha] at h
      linear_combination h)
  have right := flat_cell S a c (l := Q) (r := (Q : ℝ)+1) (by linarith) (by linarith)
    1 (by
      apply ae_of_all
      intro u hu
      have hx : u-Q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have he := residual_shift S a c (u-Q) Q hp
      rw [sub_add_cancel, residual_initial S a c hx ha] at he
      exact he)
  simp only [norm_one, one_pow, one_mul] at right
  have mid : mirrorLoss S a c Q = ∫ u in (Q : ℝ)/2..Q-1, f u := by
    have h : mirrorLoss S a c Q = ∫ u in (1 : ℝ)..Q/2, f (Q-u) := by
      rw [mirrorLoss, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (reciprocalResidual_reflect S a c Q ha hp)] with u hu
      change _ = ‖reciprocalResidual S a c (Q-u)‖^2 / ((Q : ℝ)-u)^2
      rw [hu]
    rw [h, intervalIntegral.integral_comp_sub_left, show (Q : ℝ)-Q/2 = Q/2 by ring]
  rw [periodLoss, add_comm (1 : ℝ) Q,
    ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ Q+1),
    mid, boundaryLoss, ← left, ← right, halfLoss]
  unfold f
  rw [intervalIntegral.integral_add_adjacent_intervals (loss_reg S a c le_rfl hh)
      (loss_reg S a c hh (by linarith : (Q : ℝ)/2 ≤ Q-1)),
    intervalIntegral.integral_add_adjacent_intervals
      (loss_reg S a c (by linarith : (1 : ℝ) ≤ Q-1) (by linarith : (Q : ℝ)-1 ≤ Q))
      (loss_reg S a c (by linarith) (by linarith : (Q : ℝ) ≤ Q+1)),
    intervalIntegral.integral_add_adjacent_intervals
      (loss_reg S a c le_rfl (by linarith : (1 : ℝ) ≤ Q-1))
      (loss_reg S a c (by linarith) (by linarith : (Q : ℝ)-1 ≤ Q+1))]

/-- Exact weighted square completion for the reflected pair. -/
theorem reflection_square (r h : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖r‖^2 / u^2 + ‖h-r‖^2 / v^2 =
      ‖h‖^2 / (u^2 + v^2) +
      ‖((u^2 + v^2 : ℝ) : ℂ) * r - ((u^2 : ℝ) : ℂ) * h‖^2 /
        (u^2 * v^2 * (u^2 + v^2)) := by
  have hd : 0 < u^2 + v^2 := by positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private theorem mirror_integrable (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    IntervalIntegrable (fun u => ‖reflectionSum S a c - reciprocalResidual S a c u‖^2 /
      ((Q : ℝ)-u)^2) volume 1 ((Q : ℝ)/2) := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : (1 : ℝ) ≤ Q/2 := by linarith
  have h := ((loss_reg S a c hh (by linarith : (Q : ℝ)/2 ≤ Q-1)).comp_sub_left Q).symm
  rw [show (Q : ℝ)-(Q-1) = 1 by ring, show (Q : ℝ)-Q/2 = Q/2 by ring] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at h ⊢
  apply h.congr
  filter_upwards [ae_restrict_of_ae (reciprocalResidual_reflect S a c Q ha hp)] with u hu
  change ‖reciprocalResidual S a c (Q-u)‖^2 / ((Q : ℝ)-u)^2 = _
  rw [hu]

private theorem mirror_upper (r h : ℂ) {u q : ℝ} (hu : 0 < u) (hle : u ≤ q / 2) :
    ‖h-r‖^2 / (q-u)^2 ≤ 2 * (‖r‖^2 / u^2) + 8 * ‖h‖^2 / q^2 := by
  have hv : 0 < q-u := by linarith
  have hq : 0 < q := by linarith
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le h r) 2
  have ht' : ‖h-r‖^2 ≤ 2*‖r‖^2 + 2*‖h‖^2 := by nlinarith [sq_nonneg (‖h‖-‖r‖)]
  apply (div_le_div_of_nonneg_right ht' (sq_nonneg _)).trans
  rw [add_div, ← mul_div_assoc]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hu.le (by linarith) 2)
  · calc
      _ ≤ 2*‖h‖^2 / (q/2)^2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = _ := by ring

/-- The first half of the period, the signed coefficient sum and the two
boundary cells suffice for an upper bound. The same sum has a necessary cost. -/
theorem periodLoss_half_bounds (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    let charge := ((Q : ℝ)/2-1) * (‖reflectionSum S a c‖^2 / (Q : ℝ)^2)
    periodLoss S a c Q ∈ Icc (charge + boundaryLoss S a c Q)
      (3 * halfLoss S a c Q + 8 * charge + boundaryLoss S a c Q) := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : (1 : ℝ) ≤ Q/2 := by linarith
  have h₁ := loss_reg S a c le_rfl hh
  have h₂ := mirror_integrable S a c Q hQ ha hp
  let H := reflectionSum S a c
  let q : ℝ := Q
  dsimp only
  rw [periodLoss_eq_folded S a c Q hQ ha hp]
  constructor
  · refine add_le_add ?_ le_rfl
    have h := intervalIntegral.integral_mono_on hh
      (intervalIntegrable_const (c := ‖H‖^2 / q^2)) (h₁.add h₂) (by
        intro u hu
        have hu' : 0 < u := by linarith [hu.1]
        have hv : 0 < q-u := by dsimp [q]; linarith [hu.2]
        change ‖H‖^2 / q^2 ≤ ‖reciprocalResidual S a c u‖^2 / u^2 +
          ‖H - reciprocalResidual S a c u‖^2 / (q-u)^2
        rw [reflection_square _ _ hu' hv]
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by nlinarith [mul_pos hu' hv]))
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add h₁ h₂] at h
    exact h
  · have h := intervalIntegral.integral_mono_on hh h₂
      ((h₁.const_mul 2).add (intervalIntegrable_const (c := 8 * ‖H‖^2 / q^2))) (by
        intro u hu
        exact mirror_upper (reciprocalResidual S a c u) H (zero_lt_one.trans_le hu.1) hu.2)
    rw [intervalIntegral.integral_add (h₁.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
    unfold mirrorLoss halfLoss
    dsimp [H,q] at h
    linear_combination h

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- A capacity certificate requiring weighted loss only up to Q/2. -/
theorem capacity_deficit_le_half_period (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      2 * (3 * halfLoss S a c Q +
        8 * (((Q : ℝ)/2-1) * (‖reflectionSum S a c‖^2 / (Q : ℝ)^2)) + boundaryLoss S a c Q) :=
  (capacity_deficit_le_one_period_two S a c Q hQ ha hp).trans
    (mul_le_mul_of_nonneg_left (periodLoss_half_bounds S a c Q hQ ha hp).2 (by norm_num))

private theorem balanced_period (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) (h : reflectionSum S a c = 0) :
    periodLoss S a c Q ≤ 2 * halfLoss S a c Q + 2 / ((Q : ℝ)^2 - 1) := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : (1 : ℝ) ≤ Q/2 := by linarith
  have hm : mirrorLoss S a c Q ≤ halfLoss S a c Q := by
    apply intervalIntegral.integral_mono_on hh (mirror_integrable S a c Q hQ ha hp)
      (loss_reg S a c le_rfl hh)
    intro u hu
    rw [h, zero_sub, norm_neg]
    have hu' : 0 < u := by linarith [hu.1]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hu'.le (by linarith [hu.2]) 2)
  have hb : boundaryLoss S a c Q = 2 / ((Q : ℝ)^2 - 1) := by
    simp only [boundaryLoss, h, zero_sub, norm_neg, norm_one, one_pow, one_mul]
    have hm1 : 0 < (Q : ℝ) - 1 := by linarith
    have hq0 : 0 < (Q : ℝ) := by linarith
    have hq2 : 0 < (Q : ℝ)^2 - 1 := by nlinarith
    field_simp
    ring
  rw [periodLoss_eq_folded S a c Q hQ ha hp, hb]
  linarith only [hm]

/-- Remove the linear floor term supplied by a single additional grid generator. -/
def correctedHalfLoss (Q : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..Q/2,
    ‖reciprocalResidual S a c u - reflectionSum S a c * (⌊u⌋ : ℂ) / (Q-1 : ℂ)‖^2 / u^2

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- Unrestricted first-half certificate. The added coefficient is chosen explicitly
at 1/Q, so this conclusion concerns the full capacity. -/
theorem capacity_deficit_le_corrected_half (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      4 * correctedHalfLoss S a c Q + 4 / ((Q : ℝ)^2 - 1) := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Q := by linarith
  have hq1 : (1 : ℝ) < Q := by linarith
  have h0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have h1 : (Q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show Q ≠ 1 by omega))
  let H := reflectionSum S a c
  let T := S.disjSum (Finset.univ : Finset Unit)
  let b : ι ⊕ Unit → ℝ := Sum.elim a (fun _ => 1 / (Q : ℝ))
  let d : ι ⊕ Unit → ℂ := Sum.elim c (fun _ => H * Q / (Q-1 : ℂ))
  have hb : ∀ i ∈ T, b i ∈ Ioo (0 : ℝ) 1 := by
    rintro (i|i) hi
    · exact ha i (by simpa [T] using hi)
    · change (1 / (Q : ℝ)) ∈ Ioo (0 : ℝ) 1
      exact ⟨one_div_pos.mpr hq0, (div_lt_iff₀ hq0).mpr (by simpa using hq1)⟩
  have hd : ∀ i ∈ T, ∃ z : ℤ, b i * Q = z := by
    rintro (i|i) hi
    · exact hp i (by simpa [T] using hi)
    · exact ⟨1, by simp [b, hq0.ne']⟩
  have hz : reflectionSum T b d = 0 := by
    simp [reflectionSum, T, Finset.sum_disjSum, b, d]
    have hh : H = 2 - ∑ i ∈ S, c i * (1 - (a i : ℂ)) := rfl
    rw [hh]
    field_simp
    ring
  have hhalf : halfLoss T b d Q = correctedHalfLoss S a c Q := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ Q/2)] at hu
    have hf : ⌊(1 / (Q : ℝ))*u⌋ = 0 := by
      rw [one_div, inv_mul_eq_div]
      exact Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith [hu.1]) hq0.le,
        (div_lt_iff₀ hq0).mpr (by linarith [hu.2])⟩
    change ‖reciprocalResidual T b d u‖^2 / u^2 =
      ‖reciprocalResidual S a c u - H * (⌊u⌋ : ℂ) / (Q-1 : ℂ)‖^2 / u^2
    congr 3
    simp only [reciprocalResidual, T, Finset.sum_disjSum, b, d, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, hf, Int.cast_zero, sub_zero]
    rw [show ∀ x y : ℂ, 1 - (x + y) = 1 - x - y by intros; ring]
    congr 1
    push_cast
    field_simp
  have hcap : 1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤ 2 * periodLoss T b d Q :=
    capacity_deficit_le_one_period_two T b d Q hQ hb hd
  have hper := balanced_period T b d Q hQ hb hd hz
  rw [hhalf] at hper
  linear_combination hcap + 2 * hper

private theorem corrected_pair_bound (r h : ℂ) {u q : ℝ} (hu : 1 ≤ u) (hq : u ≤ q/2) :
    ‖r - h * (⌊u⌋ : ℂ) / (q-1 : ℂ)‖^2 / u^2 ≤
      2 * (‖r‖^2 / u^2 + ‖h-r‖^2 / (q-u)^2) := by
  have hu0 : 0 < u := by linarith
  have hv : 0 < q-u := by linarith
  have hd : 0 < q-1 := by linarith
  let w : ℝ := ⌊u⌋ / (q-1 : ℝ)
  have hw : 0 ≤ w := div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hu0.le) hd.le
  have hw' : w ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [Int.floor_le u])
  have hwv : w ≤ u / (q-u) :=
    (div_le_div_of_nonneg_right (Int.floor_le u) hd.le).trans
      (div_le_div_of_nonneg_left hu0.le hv (by linarith))
  have he : r - h * (⌊u⌋ : ℂ) / (q-1 : ℂ) =
      ((1-w : ℝ) : ℂ)*r - (w : ℂ)*(h-r) := by
    dsimp [w]
    push_cast
    ring
  have hn : ‖r - h * (⌊u⌋ : ℂ) / (q-1 : ℂ)‖ / u ≤ ‖r‖/u + ‖h-r‖/(q-u) := by
    rw [he]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hu0.le).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw'), abs_of_nonneg hw,
      add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) hu0.le
    · apply (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwv (norm_nonneg (h-r))) hu0.le).trans
      exact le_of_eq (by field_simp <;> ring)
  simp only [← div_pow]
  apply (pow_le_pow_left₀ (by positivity) hn 2).trans
  nlinarith only [sq_nonneg (‖r‖/u - ‖h-r‖/(q-u))]

/-- The correction preserves small loss, uniformly over the original coefficients. -/
theorem correctedHalfLoss_le (Q : ℕ) (hQ : 3 ≤ Q)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    correctedHalfLoss S a c Q ≤ 2 * (periodLoss S a c Q - boundaryLoss S a c Q) := by
  have hq : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : (1 : ℝ) ≤ Q/2 := by linarith
  have h₁ := loss_reg S a c le_rfl hh
  have h₂ := mirror_integrable S a c Q hQ ha hp
  rw [periodLoss_eq_folded S a c Q hQ ha hp, add_sub_cancel_right, halfLoss, mirrorLoss,
    ← intervalIntegral.integral_add h₁ h₂, ← intervalIntegral.integral_const_mul, correctedHalfLoss,
    intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
  refine setIntegral_mono_of_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp ((h₁.add h₂).const_mul 2))
  intro u hu
  simpa only [Complex.ofReal_natCast, reciprocalTrialLoss, reciprocalResidual] using
    corrected_pair_bound (reciprocalResidual S a c u) (reflectionSum S a c) hu.1.le hu.2

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reciprocalResidual_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocalResidual_reflect

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.periodLoss_eq_folded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms periodLoss_eq_folded

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reflection_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflection_square

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.periodLoss_half_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms periodLoss_half_bounds

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.capacity_deficit_le_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_half_period

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.capacity_deficit_le_corrected_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_corrected_half

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.correctedHalfLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms correctedHalfLoss_le


/-- The exact local mean can be measured on any positive period. -/
theorem reflected_trial_tail {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) (ha : ∀ i ∈ S, a i ∈ Ioo (0:ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) (hbal : reflectionSum S a c = 0) :
    let T := (n:ℝ) * Q
    let V := (∫ x in (0:ℝ)..Q, reciprocalTrialLoss S a c x) / Q
    (1-(Q:ℝ)^2/(2*T+Q)^2) * (V/T) ≤ (∫ x in Ioi T, reciprocalTrialLoss S a c x / x^2) ∧
    (∫ x in Ioi T, reciprocalTrialLoss S a c x / x^2) ≤ (1+(Q:ℝ)^2/(2*T*(T+Q))) * (V/T) := by
  let d := reciprocalTrialLoss S a c
  let T := (n:ℝ) * Q
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by positivity
  have ht1 : 1 ≤ T := by dsimp [T]; exact_mod_cast Nat.mul_pos hn hQ
  have hreg := (reciprocalTrial_full_integral S a c).2
  have per : Function.Periodic d (Q:ℝ) := by
    intro u
    change ‖reciprocalResidual S a c (u+Q)‖^2 = ‖reciprocalResidual S a c u‖^2
    rw [residual_shift S a c u Q hp]
  have ref : ∀ᵐ x : ℝ, d (Q-x) = d x := by
    filter_upwards [reciprocalResidual_reflect S a c Q ha hp] with x h
    change ‖reciprocalResidual S a c (Q-x)‖^2 = ‖reciprocalResidual S a c x‖^2
    rw [h, hbal, zero_sub, norm_neg]
  have loc : IntervalIntegrable d volume (Q:ℝ) (Q+Q) := by
    have hl : (Q:ℝ) ≤ Q+Q := by linarith
    have hh : IntervalIntegrable (fun x => d x / x^2) volume (Q:ℝ) (Q+Q) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
      exact hreg.mono_set fun x hx => hq1.trans hx.1.le
    have hh' := hh.mul_continuousOn (g := fun x : ℝ => x^2) (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl] at hh' ⊢
    apply hh'.congr_fun _ measurableSet_Ioc
    intro x hx
    change d x / x^2 * x^2 = d x
    exact div_mul_cancel₀ _ (pow_ne_zero _ (hq0.trans hx.1).ne')
  have loc0 : IntervalIntegrable d volume 0 (Q:ℝ) := by
    have h := loc.comp_add_right (Q:ℝ)
    simpa only [show (fun x => d (x+Q)) = d from funext per, sub_self, add_sub_cancel_right] using h
  have shift (x : ℝ) : d (x-T) = d x := by
    have h := (per.nsmul n) (x-T)
    rw [nsmul_eq_mul, show x-T+(n:ℝ)*Q=x by dsimp [T]; ring] at h
    exact h.symm
  have ht : IntegrableOn (fun u => d (u-T)/u^2) (Ioi T) := by
    simp_rw [shift]
    exact hreg.mono_set (fun x hx => ht1.trans hx.le)
  have h := RiemannResearch.Analysis.ReflectedPeriodTail.reflected_tail_bounds hq0
    (zero_lt_one.trans_le ht1) loc0 (fun x => sq_nonneg _) per ref ht
  simpa only [shift] using h

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reflected_trial_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_trial_tail

end RiemannResearch.RH.Burnol.ContinuousNyman
