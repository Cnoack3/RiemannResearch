/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth

/-!
# Thin sets of reduced divisors in the moving energy problem

After writing d = gD and e = gE the progression discrepancy costs at
most one inverse power of g. The Lambert mass of the coefficients on
each progression of multiples contributes two more. The bounds apply
to arbitrary subsets, with the signs unchanged on the complement.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

theorem mellinRealCoeff_multiples_l1 {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) {g : ℕ} (hg : 0 < g) (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, |mellinRealCoeff σ y (d * g)|) * poleZeta σ ≤
      16 * (y / g) := by
  have hw0 : 0 < (weight σ y).re := by linarith
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  trans 2 * ∑ d ∈ Finset.Icc 1 M, (weight σ ((y / g) / d)).re * poleZeta σ
  · rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have ha := weight_re_pos_of_pos hs (by positivity : 0 < y / ((d * g : ℕ) : ℝ))
    have hm : |(ArithmeticFunction.moebius (d * g) : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or (d * g) with h | h | h <;> norm_num [h]
    rw [mellinRealCoeff, abs_mul, abs_of_pos (div_pos ha hw0), ← mul_assoc,
      show y / (g : ℝ) / d = y / ((d * g : ℕ) : ℝ) by rw [div_div, Nat.cast_mul, mul_comm (g : ℝ)]]
    apply mul_le_mul_of_nonneg_right _ (poleZeta_pos hs).le
    apply (mul_le_of_le_one_left (div_pos ha hw0).le hm).trans
    rw [div_le_iff₀ hw0]
    linarith only [mul_le_mul_of_nonneg_left hw ha.le]
  · linarith only [total_lambert_mass hs (div_pos hy hg0) M]

/-- One kernel entry, before any moduli or masks are removed. -/
def residueCell (T σ y : ℝ) (J X d e : ℕ) : ℝ :=
  mellinRealCoeff σ y d * mellinRealCoeff σ y e * residueError T (2 * σ) J X d e

theorem residueCell_bound {T σ : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (y : ℝ) (J X : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |residueCell T σ y J X d e| ≤
      24 * T ^ (-(2 * σ)) * (1 / (Nat.gcd d e : ℝ)) * poleZeta σ *
        (|mellinRealCoeff σ y d| * |mellinRealCoeff σ y e|) := by
  have h1 : (1 : ℝ) ≤ Nat.gcd d e := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left _ hd)
  have hpow : (Nat.gcd d e : ℝ) ^ (-(2 * σ)) ≤ 1 / (Nat.gcd d e : ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -(2 * σ) ≤ -1)).trans_eq
    rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
  rw [residueCell, abs_mul, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (residueError_le ht (by linarith) (by linarith) hd he J X).trans
  rw [mul_right_comm (24 * _) (rowPowerHead _ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
    (rowPowerHead_pole hs _) (rowPowerHead_nonneg _ _) (by positivity)

private theorem squareMass {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) {g : ℕ} (hg : 0 < g) (M : ℕ) :
    let A := ∑ d ∈ Finset.Icc 1 M, |mellinRealCoeff σ y (d * g)|
    A * A * poleZeta σ ≤ (16 * (y / g)) ^ 2 * (2 * σ - 1) := by
  intro A
  have hz := poleZeta_pos hs
  have ha : A * poleZeta σ ≤ 16 * (y / g) := mellinRealCoeff_multiples_l1 hs hy hw hg M
  have ha0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi : 1 ≤ (2 * σ - 1) * poleZeta σ := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 2 * σ - 1)).mp (weightZeta_power_bounds hs).1
  have hb : A ≤ 16 * (y / g) * (2 * σ - 1) := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ y / (g : ℝ))]
  linarith only [mul_le_mul ha hb ha0 (by positivity)]

/-- Directed exceptional partners. Either orientation may be removed. -/
abbrev PartnerSets := ℕ → ℕ → Finset ℕ

def keepPair (R : PartnerSets) (G g D E : ℕ) : Prop :=
  g ≤ G ∧ E ∉ R g D ∧ D ∉ R g E

instance (R : PartnerSets) (G g D E : ℕ) : Decidable (keepPair R G g D E) := by
  unfold keepPair
  infer_instance

private theorem partner_mass (a : ℕ → ℝ) (M : ℕ) (R : ℕ → Finset ℕ) {S : ℝ}
    (ha : ∀ d ∈ Finset.Icc 1 M, 0 ≤ a d ∧ a d ≤ 1)
    (hr : ∀ d ∈ Finset.Icc 1 M, ((R d).card : ℝ) ≤ S) :
    (∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M,
      if E ∈ R D then a D * a E else 0) ≤ (∑ D ∈ Finset.Icc 1 M, a D) * S := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D hD
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (ha D hD).1
  let F := (Finset.Icc 1 M).filter (fun E => E ∈ R D)
  have hF : F ⊆ R D := fun _ h => (Finset.mem_filter.mp h).2
  trans ∑ _ ∈ F, (1 : ℝ)
  · exact Finset.sum_le_sum fun E hE => (ha E (Finset.mem_filter.mp hE).1).2
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (Nat.cast_le.mpr (Finset.card_le_card hF)).trans (hr D hD)

private theorem dropped_mass (a : ℕ → ℝ) (M : ℕ) (R : PartnerSets) (G g : ℕ) {S : ℝ}
    (hs : 0 ≤ S) (ha : ∀ d ∈ Finset.Icc 1 M, 0 ≤ a d ∧ a d ≤ 1)
    (hr : ∀ d ∈ Finset.Icc 1 M, ((R g d).card : ℝ) ≤ S) :
    let A := ∑ d ∈ Finset.Icc 1 M, a d
    (∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M,
      if keepPair R G g D E then 0 else a D * a E) ≤
        2 * A * S + if G < g then A * A else 0 := by
  intro A
  by_cases h : G < g
  · have hp : ∀ D E, ¬ keepPair R G g D E := fun _ _ h' => (not_le.mpr h) h'.1
    simp only [hp, if_false, h, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
    have ha0 : 0 ≤ A := Finset.sum_nonneg fun d hd => (ha d hd).1
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg h, add_zero]
  let f := fun D E => if E ∈ R g D then a D * a E else 0
  trans ∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M, (f D E + f E D)
  · apply Finset.sum_le_sum
    intro D hD
    apply Finset.sum_le_sum
    intro E hE
    have hn := mul_nonneg (ha D hD).1 (ha E hE).1
    unfold f keepPair
    rw [mul_comm (a E) (a D)]
    simp only [le_of_not_gt h, true_and]
    split_ifs <;> first | linarith only [hn] | tauto
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun D E => f E D)]
  have he : (∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M, f D E) ≤ A * S :=
    partner_mass a M (R g) ha hr
  linarith only [he]

private theorem cubic_head_tail (N : ℕ) {G : ℕ} (hG : 1 ≤ G) :
    (∑ g ∈ Finset.Icc 1 N, if G < g then 1 / (g : ℝ) ^ 3 else 0) ≤
      2 / (G : ℝ) ^ 2 := by
  have h0 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hg0 : 0 < (G : ℝ) := zero_lt_one.trans_le h0
  rw [← Finset.sum_filter]
  have hi : (Finset.Icc 1 N).filter (fun g => G < g) = Finset.Ioc G N := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hi]
  trans rowPowerTail 3 G
  · by_cases hgn : G ≤ N
    · apply le_trans _ (rowPower_segment (by norm_num : (1 : ℝ) < 3) hgn)
      apply Finset.sum_le_sum
      intro g _
      rw [Real.rpow_neg (by positivity), one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · rw [Finset.Ioc_eq_empty (by omega : ¬ G < N), Finset.sum_empty]
      exact rowPowerTail_nonneg _ _
  have he := (abs_le.mp (rowPowerTail_approx (s := 3) (X := G) (q := 1) (by norm_num)
    (by norm_num) hG)).2
  rw [Nat.div_one, Nat.cast_one, div_one, show (1 : ℝ) - 3 = -2 by norm_num,
    Real.rpow_neg hg0.le, Real.rpow_two] at he
  have he' := Real.rpow_le_rpow_of_exponent_le h0 (by norm_num : (-3 : ℝ) ≤ -2)
  rw [Real.rpow_neg hg0.le (2 : ℝ), Real.rpow_two] at he'
  rw [div_eq_mul_inv]
  linarith only [he, he', (by positivity : 0 ≤ ((G : ℝ) ^ 2)⁻¹)]

private theorem mass_by_g {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re)
    {g : ℕ} (hg : 0 < g) (G M : ℕ) (R : PartnerSets) {S : ℝ} (hS : 0 ≤ S)
    (hr : ∀ d ∈ Finset.Icc 1 M, ((R g d).card : ℝ) ≤ S) :
    let a := fun d : ℕ => |mellinRealCoeff σ y (d * g)|
    24 * T ^ (-(2 * σ)) * (1 / (g : ℝ)) * poleZeta σ *
      (∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M,
        if keepPair R G g D E then 0 else a D * a E) ≤
    24 * T ^ (-(2 * σ)) * (32 * y * S * (g : ℝ) ^ (-(2 : ℝ)) +
      256 * y ^ 2 * (2 * σ - 1) * (if G < g then 1 / (g : ℝ) ^ 3 else 0)) := by
  intro a
  let A := ∑ d ∈ Finset.Icc 1 M, a d
  have hz := poleZeta_pos hs
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have ha (d : ℕ) (hd : d ∈ Finset.Icc 1 M) : 0 ≤ a d ∧ a d ≤ 1 := by
    refine ⟨abs_nonneg _, ?_⟩
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using
      norm_mellinRealCoeff_le_one hs hy (Nat.mul_pos (Finset.mem_Icc.mp hd).1 hg)
  have h1 : A * poleZeta σ ≤ 16 * (y / g) := mellinRealCoeff_multiples_l1 hs hy hw hg M
  have h2 : A * A * poleZeta σ ≤ (16 * (y / g)) ^ 2 * (2 * σ - 1) :=
    squareMass hs hy hw hg M
  apply (mul_le_mul_of_nonneg_left (dropped_mass a M R G g hS ha hr)
    (by positivity : 0 ≤ 24 * T ^ (-(2 * σ)) * (1 / (g : ℝ)) * poleZeta σ)).trans
  rw [mul_assoc (24 * _) (1 / (g : ℝ)), mul_assoc (24 * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, Real.rpow_neg hg0.le, Real.rpow_two]
  apply add_le_add
  · apply le_trans _ (show 2 * S / (g : ℝ) * (16 * (y / g)) ≤
      32 * y * S * ((g : ℝ) ^ 2)⁻¹ by apply le_of_eq; ring)
    change 1 / (g : ℝ) * poleZeta σ * (2 * A * S) ≤ _
    rw [show 1 / (g : ℝ) * poleZeta σ * (2 * A * S) = 2 * S / (g : ℝ) * (A * poleZeta σ) by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · by_cases h : G < g
    · rw [if_pos h, if_pos h]
      apply le_trans _ (show 1 / (g : ℝ) * ((16 * (y / g)) ^ 2 * (2 * σ - 1)) ≤
        256 * y ^ 2 * (2 * σ - 1) * (1 / (g : ℝ) ^ 3) by apply le_of_eq; ring)
      change 1 / (g : ℝ) * poleZeta σ * (A * A) ≤ _
      linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (g : ℝ))]
    · simp [h]

/-- Absolute control, hence valid after any further restriction of the removed cells. -/
theorem removed_cells_bound {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re)
    (N J X : ℕ) {G : ℕ} (hG : 1 ≤ G) (R : PartnerSets) {S : ℝ} (hS : 0 ≤ S)
    (hr : ∀ g D, ((R g D).card : ℝ) ≤ S) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      if keepPair R G (Nat.gcd d e) (d / Nat.gcd d e) (e / Nat.gcd d e)
      then 0 else |residueCell T σ y J X d e|) ≤
    24 * T ^ (-(2 * σ)) * (64 * y * S + 512 * y ^ 2 * (2 * σ - 1) / (G : ℝ) ^ 2) := by
  let F := fun g d e : ℕ =>
    if keepPair R G g (d / g) (e / g) then 0 else |residueCell T σ y J X d e|
  change (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F (Nat.gcd d e) d e) ≤ _
  rw [sum_gcd_classes N F]
  trans ∑ g ∈ Finset.Icc 1 N, 24 * T ^ (-(2 * σ)) * (32 * y * S * (g : ℝ) ^ (-(2 : ℝ)) +
    256 * y ^ 2 * (2 * σ - 1) * (if G < g then 1 / (g : ℝ) ^ 3 else 0))
  · apply Finset.sum_le_sum
    intro g hg
    have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
    have hz := poleZeta_pos hs
    apply le_trans _ (mass_by_g ht hs hy hw hg0 G (N / g) R hS (fun d _ => hr g d))
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D hD
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro E hE
    unfold F
    rw [Nat.mul_div_cancel _ hg0, Nat.mul_div_cancel _ hg0]
    by_cases hc : D.Coprime E
    · rw [if_pos hc]
      split_ifs with hm
      · simp
      have h := residueCell_bound ht hs hs' y J X
        (Nat.mul_pos (Finset.mem_Icc.mp hD).1 hg0) (Nat.mul_pos (Finset.mem_Icc.mp hE).1 hg0)
      rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at h
      exact h
    · rw [if_neg hc]
      split_ifs <;> positivity
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : rowPowerHead 2 N ≤ 2 := by
    have h := (rowPowerHead_pole (by norm_num : (1 : ℝ) / 2 < 1) N).trans
      (weightZeta_power_bounds (by norm_num : (1 : ℝ) / 2 < 1)).2
    norm_num at h
    exact h
  have h3 := cubic_head_tail N hG
  have hσ : 0 < 2 * σ - 1 := by linarith
  apply add_le_add
  · change 32 * y * S * rowPowerHead 2 N ≤ _
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 32 * y * S)]
  · apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 256 * y ^ 2 * (2 * σ - 1))).trans_eq
    ring

end RiemannResearch.Analysis.ConreyBaluyot
