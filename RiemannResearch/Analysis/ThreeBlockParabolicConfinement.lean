import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact interface penalties for three unequal parabolic slabs

The edge calibration is that of the common-clock construction in
`RiemannResearch/RH/ThreeBlockPrimePassage.md` and the parabolic convention
of Dauvergne–Ortmann–Virág, *The directed landscape*, arXiv:1812.00309.
The identities below isolate each interface displacement from the optimal
straight path. The reward envelope in the final theorem is an assumption
on the proposed native rewards.
-/

namespace RiemannResearch.Analysis.PrimePhasePassage.ParabolicConfinement

/-- Action of two prescribed interface positions on a three-leg path. -/
noncomputable def action (a b c x y u v : ℝ) : ℝ :=
  (u - x) ^ 2 / a + (v - u) ^ 2 / b + (y - v) ^ 2 / c

/-- The interface of a straight path with left and right durations `a` and `b`. -/
noncomputable def seam (a b x y : ℝ) : ℝ :=
  x + a * (y - x) / (a + b)

/-- The exact energy above the straight path, at a fixed interface. -/
theorem two_leg_exact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y u : ℝ) :
    (u - x) ^ 2 / a + (y - u) ^ 2 / b =
      (y - x) ^ 2 / (a + b) + (a + b) / (a * b) * (u - seam a b x y) ^ 2 := by
  unfold seam
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
  ring

/-- Fix the first interface and optimize the second. The second square is
the exact additional cost, and vanishes at its displayed conditional seam. -/
theorem first_seam_exact {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y u v : ℝ) :
    action a b c x y u v = (y - x) ^ 2 / (a + (b + c)) +
      (a + (b + c)) / (a * (b + c)) * (u - seam a (b + c) x y) ^ 2 +
      (b + c) / (b * c) * (v - seam b c u y) ^ 2 := by
  unfold action
  rw [add_assoc, two_leg_exact hb hc u y v, ← add_assoc, two_leg_exact ha (add_pos hb hc)]

/-- Fix the second interface and optimize the first. -/
theorem second_seam_exact {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y u v : ℝ) :
    action a b c x y u v = (y - x) ^ 2 / ((a + b) + c) +
      ((a + b) + c) / ((a + b) * c) * (v - seam (a + b) c x y) ^ 2 +
      (a + b) / (a * b) * (u - seam a b x v) ^ 2 := by
  unfold action
  rw [two_leg_exact ha hb x v u, add_right_comm, two_leg_exact (add_pos ha hb) hc x y v]

/-- A path exiting the box about either straight interface incurs the smaller
of the two optimal one-interface penalties. -/
theorem exterior_cost {a b c R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hR : 0 ≤ R) (x y u v : ℝ)
    (hout : R ≤ |u - seam a (b + c) x y| ∨ R ≤ |v - seam (a + b) c x y|) :
    (y - x) ^ 2 / (a + b + c) +
      min ((a + (b + c)) / (a * (b + c))) ((a + b + c) / ((a + b) * c)) * R ^ 2 ≤
        action a b c x y u v := by
  have hsq {s : ℝ} (h : R ≤ |s|) : R ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ hR h 2)
  rcases hout with h | h
  · rw [first_seam_exact ha hb hc, ← add_assoc a b c]
    have hp : 0 ≤ (a + b + c) / (a * (b + c)) := by positivity
    have hlast : 0 ≤ (b + c) / (b * c) * (v - seam b c u y) ^ 2 := by positivity
    have hmul := mul_le_mul
      (min_le_left ((a + b + c) / (a * (b + c))) ((a + b + c) / ((a + b) * c)))
      (hsq h) (sq_nonneg R) hp
    linarith
  · rw [second_seam_exact ha hb hc]
    have hp : 0 ≤ (a + b + c) / ((a + b) * c) := by positivity
    have hlast : 0 ≤ (a + b) / (a * b) * (u - seam a b x v) ^ 2 := by positivity
    have hmul := mul_le_mul
      (min_le_right ((a + (b + c)) / (a * (b + c))) ((a + b + c) / ((a + b) * c)))
      (hsq h) (sq_nonneg R) hp
    linarith

/-- The optimized value on the straight-interface box is already the full
value whenever an exterior parabolic bound loses to a feasible boxed anchor.
The result permits tied exterior maximizers. -/
theorem full_value_of_box {a b c R κ A x y best : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hR : 0 ≤ R) (hk : 0 ≤ κ)
    (D : Set (ℝ × ℝ)) (score : ℝ × ℝ → ℝ)
    (box : Set (ℝ × ℝ))
    (hext : ∀ z ∈ D, z ∉ box →
      (R ≤ |z.1 - seam a (b + c) x y| ∨ R ≤ |z.2 - seam (a + b) c x y|) ∧
      score z ≤ A - κ * (action a b c x y z.1 z.2 - (y - x) ^ 2 / (a + b + c)))
    (anchor : ℝ × ℝ) (hin : anchor ∈ D ∩ box)
    (hmargin : A - κ * (min ((a + (b + c)) / (a * (b + c))) ((a + b + c) / ((a + b) * c)) * R ^ 2)
      ≤ score anchor)
    (hbest : IsGreatest (score '' (D ∩ box)) best) :
    IsGreatest (score '' D) best := by
  obtain ⟨z, hz, heq⟩ := hbest.1
  refine ⟨⟨z, hz.1, heq⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  by_cases hbox : w ∈ box
  · exact hbest.2 ⟨w, ⟨hw, hbox⟩, rfl⟩
  · obtain ⟨hout, hscore⟩ := hext w hw hbox
    have hcst := exterior_cost ha hb hc hR x y w.1 w.2 hout
    have hdiff : min ((a + (b + c)) / (a * (b + c))) ((a + b + c) / ((a + b) * c)) * R ^ 2 ≤
        action a b c x y w.1 w.2 - (y - x) ^ 2 / (a + b + c) := by linarith only [hcst]
    have hpen := mul_le_mul_of_nonneg_left hdiff hk
    have hanchor := hbest.2 (show score anchor ∈ score '' (D ∩ box) from ⟨anchor, hin, rfl⟩)
    linarith

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.ParabolicConfinement.full_value_of_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_value_of_box

end RiemannResearch.Analysis.PrimePhasePassage.ParabolicConfinement
