/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergTilt
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# A local dyadic arithmetic test for the quadratic boundary

The sum uses Selberg's second von Mangoldt function on [X / 2, 2X].
The analytic expansion is an explicit hypothesis here. The accompanying
catalog gives its Mellin argument on paper. The finite phase return
argument requires neither a prescribed total mass nor a lower gap bound.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open ActualZeroOrdinate SelbergSharp

def window (X t : ℝ) : ℝ := max 0 (min (2 - X / t) (2 * X / t - 1))

def residual (j : ℕ) : ℝ :=
  let X := (2 : ℝ) ^ j
  let L := Real.log 2
  ((∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (j + 1)), window X (n : ℝ) * lambdaTwo n) -
    2 * X * L * (Real.log X - Real.eulerMascheroniConstant + 3 * L / 2 - 1)) /
      (Real.sqrt X * Real.log X)

def orbit (ρ : NontrivialZero) : Circle := Circle.exp (ρ.val.im * Real.log 2)

def multiplier (t : ℝ) : ℝ :=
  (3 - 2 * Real.sqrt 2 * Real.cos (t * Real.log 2)) / (1 / 4 + t ^ 2)

def charge (ρ : NontrivialZero) : ℝ :=
  (zeroMult ρ.val : ℝ) * ((zeroMult ρ.val : ℝ) - 1) * multiplier ρ.val.im

def Expansion : Prop := Approx orbit charge residual

theorem multiplier_pos (t : ℝ) : 0 < multiplier t := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine div_pos ?_ (by positivity)
  linarith only [hs, mul_le_of_le_one_right (show 0 ≤ 2 * Real.sqrt 2 by positivity)
    (Real.cos_le_one (t * Real.log 2))]

theorem charge_nonneg (ρ : NontrivialZero) : 0 ≤ charge ρ := by
  have hm : (1 : ℝ) ≤ zeroMult ρ.val := by
    exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm))
    (multiplier_pos _).le

/-- A single nonzero charge forces a positive reading in every sufficiently
late row of a fixed finite length. No summability assumption is needed. -/
theorem forced_reading (he : Expansion) (ρ : NontrivialZero) (hp : 0 < charge ρ) :
    ∃ H N : ℕ, ∀ k : ℕ, N < k → ∃ r : ℕ, 0 < r ∧ r ≤ H ∧
      charge ρ / 4 < residual (k * r) := by
  classical
  obtain ⟨S, ha, hi⟩ := ((he (charge ρ / 4) (by positivity)).and
    (eventually_ge_atTop ({ρ} : Finset NontrivialZero))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  obtain ⟨H, hu⟩ := uniform_return S (1 / 2) (by norm_num)
  refine ⟨H, N, fun k hk => ?_⟩
  obtain ⟨r, hr, hrH, hz⟩ := hu (fun i : S => orbit i ^ k)
  refine ⟨r, hr, hrH, ?_⟩
  have hw (i : NontrivialZero) (h : i ∈ S) : 1 / 2 ≤ wave (orbit i) (k * r) := by
    have hd : dist (orbit i ^ (k * r)) 1 < 1 / 2 := by
      simpa only [pow_mul] using hz ⟨i, h⟩
    linarith only [wave_close (orbit i) (k * r) (1 / 2) hd]
  have hρ : ρ ∈ S := hi (Finset.mem_singleton_self ρ)
  have hl : charge ρ * (1 / 2) ≤ ∑ i ∈ S, charge i * wave (orbit i) (k * r) :=
    (mul_le_mul_of_nonneg_left (hw ρ hρ) hp.le).trans
      (Finset.single_le_sum (f := fun i => charge i * wave (orbit i) (k * r))
        (fun i h => mul_nonneg (charge_nonneg i) (le_trans (by norm_num) (hw i h))) hρ)
  have hclose := (abs_lt.mp (hN (k * r) (hk.le.trans (Nat.le_mul_of_pos_right _ hr)))).1
  linarith only [hclose, hl]

theorem cap_iff_simple (he : Expansion) :
    DilationCap residual 0 ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro hc ρ hz
    by_contra h
    have hm := zetaSeam.one_le_mult ρ hz
    have hg : (1 : ℝ) < zeroMult ρ := by exact_mod_cast (show 1 < zeroMult ρ by omega)
    let z : NontrivialZero := ⟨ρ, hz⟩
    have hp : 0 < charge z :=
      mul_pos (mul_pos (zero_lt_one.trans hg) (sub_pos.mpr hg)) (multiplier_pos _)
    obtain ⟨H, N, hu⟩ := forced_reading he z hp
    obtain ⟨k, hk, hv⟩ := hc (charge z / 4) (by positivity) H N
    obtain ⟨r, hr, hrH, ha⟩ := hu k hk
    exact (not_lt_of_ge (by simpa only [zero_add] using hv r hr hrH)) ha
  · intro hs
    apply Upper.dilation
    intro ε hε
    obtain ⟨S, hS⟩ := (he ε hε).exists
    have hw : ∀ i : NontrivialZero, charge i = 0 := by
      intro i
      simp [charge, hs i.val i.property]
    filter_upwards [hS] with j hj
    simpa [hw] using (abs_lt.mp hj).2.le

theorem cap_iff_boundary (rh : RiemannHypothesis) (he : Expansion) (b : ℝ → ℝ) :
    DilationCap residual 0 ↔ ∃ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      quadraticSelbergTilt T (b T) 0 < 1 + 2 / (Ncount 0 T : ℝ) :=
  (cap_iff_simple he).trans (quadratic_boundary_cofinal_iff rh b).symm

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.forced_reading' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forced_reading

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.cap_iff_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_iff_boundary

end RiemannResearch.Analysis.QuadraticSelbergWindow
