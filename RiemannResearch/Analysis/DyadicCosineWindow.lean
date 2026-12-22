/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPhaseWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# No aliasing for the shifted dyadic cosine window

The phase variable is log a / log X. Use the open arc bounded by the
coordinates of X + 2 and 2X + 3. Its integer support therefore includes
2X + 2. The sign remains valid on the whole broad band, even for
transported composite values. The Fourier synthesis of the tapered
response and an independent lower estimate are separate obligations.
-/

noncomputable section
namespace RiemannResearch.Analysis.DyadicCosineWindow
open Real DyadicPhaseWindow

def carrier (l r x : ℝ) : ℝ :=
  cos (π * (2 * x - (l + r))) - cos (π * (r - l))

theorem cosine_factor (l r x : ℝ) :
    carrier l r x = 2 * sin (π * (x - l)) * sin (π * (r - x)) := by
  unfold carrier
  rw [show π * (2 * x - (l + r)) = π * (x - l) - π * (r - x) by ring,
    show π * (r - l) = π * (x - l) + π * (r - x) by ring, cos_sub, cos_add]
  ring

theorem cosine_positive_iff {l r x : ℝ} (hlr : l < r) (hwidth : r < l + 1)
    (ha : r ≤ x + 1) (hb : x ≤ l + 1) :
    0 < carrier l r x ↔ l < x ∧ x < r := by
  have sn {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) : 0 ≤ sin (π * y) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hy)
      (mul_le_of_le_one_right pi_pos.le hu)
  have sp {y : ℝ} (hy : 0 < y) (hu : y < 1) : 0 < sin (π * y) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hy)
      (mul_lt_of_lt_one_right pi_pos hu)
  have neg {y : ℝ} (hy : y ≤ 0) (hu : -1 ≤ y) : sin (π * y) ≤ 0 := by
    have hh := sn (y := -y) (by linarith) (by linarith)
    rw [mul_neg, sin_neg] at hh
    exact neg_nonneg.mp hh
  rw [cosine_factor]
  constructor
  · intro hp
    constructor
    · by_contra! h
      exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg (by linarith) (by linarith)))
        (sn (by linarith) (by linarith)))
    · by_contra! h
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sn (by linarith) (by linarith)))
        (neg (by linarith) (by linarith)))
  · rintro ⟨h₁, h₂⟩
    exact mul_pos (mul_pos (by norm_num) (sp (by linarith) (by linarith)))
      (sp (by linarith) (by linarith))

theorem normalizer_pos {l r : ℝ} (hlr : l < r) (hw : r < l + 1) :
    0 < 1 - cos (π * (r - l)) := by
  have h := (cosine_positive_iff (x := (l + r) / 2) hlr hw (by linarith)
    (by linarith)).mpr ⟨by linarith, by linarith⟩
  unfold carrier at h
  rwa [show 2 * ((l + r) / 2) - (l + r) = 0 by ring, mul_zero, cos_zero] at h

def coord (X a : ℕ) : ℝ := log a / log X

theorem coord_order {X a b : ℕ} (hX : 3 ≤ X) (ha : 0 < a) (hb : 0 < b) :
    coord X a < coord X b ↔ a < b := by
  have hp : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold coord
  rw [div_lt_div_iff_of_pos_right hp,
    log_lt_log_iff (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp

theorem coord_shift {X a : ℕ} (hX : 3 ≤ X) (ha : 0 < a) :
    coord X (a * X) = coord X a + 1 := by
  have hp : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hx : 0 < X := by omega
  unfold coord
  rw [Nat.cast_mul, log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hx.ne'),
    add_div, div_self hp.ne']

def window (X a : ℕ) : ℝ :=
  carrier (coord X (X + 2)) (coord X (2 * X + 3)) (coord X a) /
    (1 - cos (π * (coord X (2 * X + 3) - coord X (X + 2))))

/-- The upper open endpoint is one integer beyond the last allowed partner. -/
theorem dyadic_sign {X a : ℕ} (hX : 3 ≤ X) (ha : 4 ≤ a) (hb : a ≤ (X + 2) * X) :
    0 < window X a ↔ inside X a := by
  have hx : 0 < X := by omega
  have hax : 0 < a * X := Nat.mul_pos (by omega) hx
  have hlx : 0 < (X + 2) * X := Nat.mul_pos (by omega) hx
  have hlt : 2 * X + 3 < 4 * X := by omega
  have hlr : coord X (X + 2) < coord X (2 * X + 3) :=
    (coord_order hX (by omega) (by omega)).mpr (by omega)
  have hw : coord X (2 * X + 3) < coord X (X + 2) + 1 := by
    rw [← coord_shift hX (by omega)]
    exact (coord_order hX (by omega) hlx).mpr
      (hlt.trans_le (Nat.mul_le_mul_right X (by omega)))
  have hlo : coord X (2 * X + 3) ≤ coord X a + 1 := by
    rw [← coord_shift hX (by omega)]
    exact ((coord_order hX (by omega) hax).mpr
      (hlt.trans_le (Nat.mul_le_mul_right X ha))).le
  have hhi : coord X a ≤ coord X (X + 2) + 1 := by
    rw [← coord_shift hX (by omega), ← not_lt, coord_order hX hlx (by omega)]
    exact not_lt.mpr hb
  unfold window inside
  rw [lt_div_iff₀ (normalizer_pos hlr hw), zero_mul, cosine_positive_iff hlr hw hlo hhi,
    coord_order hX (by omega) (by omega), coord_order hX (by omega) (by omega)]
  omega

/-- Any nonnegative taper, including a squared norm, preserves the exterior sign.
Only a response identity is required on the actual intersection. -/
theorem exterior_response {ι : Type} (J : Finset ι) (d : ι → ℂ) (t s : ι → ℝ)
    (A B : Finset ℕ) (g : ℕ → ℂ) {X : ℕ} (hX : 3 ≤ X)
    (band : ∀ a ∈ A ∩ B, 4 ≤ a ∧ a ≤ (X + 2) * X)
    (hs : ∀ a ∈ A ∩ B, response J d t s a = window X a * ‖g a‖ ^ 2) :
    ∀ a ∈ A ∩ B, ¬ inside X a → response J d t s a ≤ 0 := by
  intro a ia ho
  obtain ⟨ha, hb⟩ := band a ia
  rw [hs a ia]
  exact mul_nonpos_of_nonpos_of_nonneg
    (not_lt.mp (mt (dyadic_sign hX ha hb).mp ho)) (sq_nonneg _)

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.cosine_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cosine_factor

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.cosine_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cosine_positive_iff

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.normalizer_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizer_pos

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.coord_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coord_order

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.coord_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coord_shift

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.dyadic_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_sign

/--
info: 'RiemannResearch.Analysis.DyadicCosineWindow.exterior_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exterior_response

end RiemannResearch.Analysis.DyadicCosineWindow
