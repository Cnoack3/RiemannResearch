/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.PrimeContourCells
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# Prime-power Mellin moments at one actual ordinate

The left jump of the inclusive signed prefix resolves an entire ordinate fiber.
Its demodulated value at k log p is the kth power sum of the positive marks
p^(β−1/2), with analytic orders as weights, even for tied ordinates.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeMellinJumps

open ActualZeroOrdinate ActualZeroCoshMass PrimeCountingWindow PrimeContourCells ZeroOrdinate

open scoped Classical in
/-- Distinct actual zeros with this positive ordinate, to be weighted by their orders. -/
def ordinateFiber (t : ℝ) : Finset ℂ := (cutoff t).filter (fun ρ => ρ.im = t)

private theorem exists_left_gap (t : ℝ) :
    ∃ b : ℝ, b < t ∧ ∀ s ∈ Ioo b t, cutoff s = cutoff t \ ordinateFiber t := by
  classical
  let H := insert (t - 1) (((cutoff t).image Complex.im).filter (· < t))
  have hn : H.Nonempty := Finset.insert_nonempty _ _
  let b := H.max' hn
  have hbt : b < t := by
    rcases Finset.mem_insert.mp (Finset.max'_mem H hn) with h | h
    · change H.max' hn < t
      rw [h]
      linarith
    · exact (Finset.mem_filter.mp h).2
  refine ⟨b, hbt, ?_⟩
  intro s hs
  ext ρ
  constructor
  · intro hρ
    refine Finset.mem_sdiff.mpr ⟨cutoff_subset_of_le hs.2.le hρ, ?_⟩
    intro hm
    have he : ρ.im = t := (Finset.mem_filter.mp hm).2
    have hle := (mem_cutoff.mp hρ).2.2
    linarith only [hs.2, he, hle]
  · intro hρ
    obtain ⟨hm, hn'⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hz,hp,ht⟩ := mem_cutoff.mp hm
    have hne : ρ.im ≠ t := fun h => hn' (Finset.mem_filter.mpr ⟨hm,h⟩)
    have hmem : ρ.im ∈ H := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨ρ, hm, rfl⟩, lt_of_le_of_ne ht hne⟩)
    have hle : ρ.im ≤ b := Finset.le_max' H _ hmem
    exact mem_cutoff.mpr ⟨hz, hp, hle.trans hs.1.le⟩

/-- Complex jump of the height-resolved arithmetic prefix. -/
def primeJump (A t u : ℝ) : ℂ :=
  markedPrimePrefix A t u - limUnder (𝓝[<] t) (fun s => markedPrimePrefix A s u)

theorem primeJump_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    primeJump A t u = ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℂ) *
      Complex.exp ((u : ℂ) * (ρ - 1 / 2)) := by
  classical
  let f : ℂ → ℂ := fun ρ => (zeroMult ρ : ℂ) * Complex.exp ((u : ℂ) * (ρ - 1 / 2))
  obtain ⟨b,hbt,hg⟩ := exists_left_gap t
  have hev : ∀ᶠ s in 𝓝[<] t, markedPrimePrefix A s u = ∑ ρ ∈ cutoff t \ ordinateFiber t, f ρ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds] with s hs hbs
    have hst : s < t := hs
    rw [markedPrimePrefix_eq_landauSum hA hb, landauSum, sum, hg s ⟨hbs, hst⟩]
  have hlim : Tendsto (fun s => markedPrimePrefix A s u) (𝓝[<] t)
      (𝓝 (∑ ρ ∈ cutoff t \ ordinateFiber t, f ρ)) :=
    tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
  have hsub : ordinateFiber t ⊆ cutoff t := Finset.filter_subset _ _
  rw [primeJump, hlim.limUnder_eq, markedPrimePrefix_eq_landauSum hA hb]
  change (∑ ρ ∈ cutoff t, f ρ) - (∑ ρ ∈ cutoff t \ ordinateFiber t, f ρ) = ∑ ρ ∈ ordinateFiber t, f ρ
  rw [← Finset.sum_sdiff (f := f) hsub]
  abel

/-- Mellin mark at frequency u. Taking u = log p fixes a single prime. -/
def mark (u : ℝ) (ρ : ℂ) : ℝ := Real.exp (u * (ρ.re - 1 / 2))

/-- Real power moment of the jumping prime prefix after removing its ordinate phase. -/
def jumpMoment (A t u : ℝ) (k : ℕ) : ℝ :=
  (phase ((k : ℝ) * u) (-t) * primeJump A t ((k : ℝ) * u)).re

private theorem exp_harmonic (u d : ℝ) (k : ℕ) :
    Real.exp (((k : ℝ) * u) * d) = (Real.exp (u * d)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (((k : ℝ) + 1) * u) * d = ((k : ℝ) * u) * d + u * d by ring,
      Real.exp_add, ih, pow_succ]

/-- At one ordinate the p^k contour gives the kth power sum of the actual marked labels. -/
theorem jumpMoment_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) (k : ℕ) :
    jumpMoment A t u k = ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℝ) * (mark u ρ) ^ k := by
  classical
  let w : ℂ → ℝ := fun ρ => (zeroMult ρ : ℝ) * (mark u ρ) ^ k
  have hJ : primeJump A t ((k : ℝ) * u) =
      ∑ ρ ∈ ordinateFiber t, (w ρ : ℂ) * phase ((k : ℝ) * u) ρ.im := by
    rw [primeJump_eq hA hb]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [exp_centered_eq, exp_harmonic]
    dsimp [w, mark]
    push_cast
    ring
  rw [jumpMoment, hJ, project_weighted_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have he : ρ.im = t := (Finset.mem_filter.mp hρ).2
  simp [he, w]

theorem reflect_mem_fiber {t : ℝ} {ρ : ℂ} (hm : ρ ∈ ordinateFiber t) :
    reflect ρ ∈ ordinateFiber t := by
  classical
  obtain ⟨hcut,ht⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨reflect_mem hcut,by simpa only [Zeta23.reflect_im] using ht⟩

private theorem realFiber_reflect (t : ℝ) (f : ℂ → ℝ) :
    (∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ) * f (reflect ρ)) =
      ∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ) * f ρ := by
  classical
  apply Finset.sum_bij (fun ρ _ => reflect ρ)
  · exact fun _ h => reflect_mem_fiber h
  · intro a _ b _ hab
    simpa only [reflect_reflect] using congrArg reflect hab
  · intro ρ hρ
    exact ⟨reflect ρ,reflect_mem_fiber hρ,reflect_reflect ρ⟩
  · intro ρ hρ
    rw [zetaSeam.mult_reflect ρ (mem_cutoff.mp (Finset.mem_filter.mp hρ).1).1]

/-- Functional-equation reflection leaves a single genuine prime sufficient:
the jump at p minus the counting jump is the positive fiber cosh charge. -/
theorem prime_jump_excess_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    jumpMoment A t u 1 - jumpMoment A t u 0 = ∑ ρ ∈ ordinateFiber t, singleCharge u ρ := by
  classical
  have hr := realFiber_reflect t (mark u)
  have hdouble : 2 * (∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ)*Real.cosh (u*(ρ.re-1/2))) =
      (∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ)*mark u ρ) +
        ∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ)*mark u (reflect ρ) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    simp only [mark,Real.cosh_eq,Zeta23.reflect_re]
    rw [show u*(1-ρ.re-1/2) = -(u*(ρ.re-1/2)) by ring]
    ring
  rw [hr] at hdouble
  have he : (∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ)*mark u ρ) =
      ∑ ρ ∈ ordinateFiber t, (zeroMult ρ:ℝ)*Real.cosh (u*(ρ.re-1/2)) := by linarith
  simp only [jumpMoment_eq hA hb,pow_one,pow_zero,mul_one]
  rw [he,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [singleCharge,coshDefect]
  ring

theorem single_prime_jump_zero_iff {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    jumpMoment A t u 1 = jumpMoment A t u 0 ↔ ∀ ρ ∈ ordinateFiber t, ρ.re = 1/2 := by
  classical
  rw [← sub_eq_zero,prime_jump_excess_eq hA hb]
  constructor
  · intro he ρ hm
    by_contra hn
    have hpos := mul_pos (Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hm).1))
      (coshDefect_pos hu hn)
    have hs := Finset.single_le_sum (f:=singleCharge u)
      (fun w _ => singleCharge_nonneg u w) hm
    rw [he] at hs
    exact (not_lt_of_ge hs) hpos
  · intro h
    apply Finset.sum_eq_zero
    intro ρ hm
    simp [singleCharge,coshDefect,h ρ hm]

/-- Equality of the counting jump and the one-prime jump at every height is a
pointwise criterion for the actual Riemann hypothesis. -/
theorem all_one_prime_jumps_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0) :
    (∀ t : ℝ, jumpMoment A t u 1 = jumpMoment A t u 0) ↔ RiemannHypothesis := by
  classical
  have hrh : (∀ T : ℝ, ∀ ρ ∈ cutoff T, ρ.re=1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hrh]
  constructor
  · intro h T ρ hρ
    obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
    have hm : ρ ∈ ordinateFiber ρ.im := Finset.mem_filter.mpr
      ⟨mem_cutoff.mpr ⟨hz,hp,le_rfl⟩,rfl⟩
    exact ((single_prime_jump_zero_iff hA hb ρ.im hu).mp (h ρ.im)) ρ hm
  · intro h t
    apply (single_prime_jump_zero_iff hA hb t hu).mpr
    intro ρ hm
    exact h t ρ (Finset.mem_filter.mp hm).1

/-- At p and p² the same exact fiber supplies a nonnegative squared mark. -/
theorem quadratic_jump_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    jumpMoment A t u 2 - 2 * jumpMoment A t u 1 + jumpMoment A t u 0 =
      ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℝ) * (mark u ρ - 1) ^ 2 := by
  classical
  simp only [jumpMoment_eq hA hb, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

theorem mark_eq_one_iff {u : ℝ} (hu : u ≠ 0) (ρ : ℂ) : mark u ρ = 1 ↔ ρ.re = 1 / 2 := by
  rw [mark, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hu, sub_eq_zero]

/-- The first three jumps certify whether every zero at a specified ordinate is on the line. -/
theorem quadratic_jump_zero_iff {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    jumpMoment A t u 2 - 2 * jumpMoment A t u 1 + jumpMoment A t u 0 = 0 ↔
      ∀ ρ ∈ ordinateFiber t, ρ.re = 1 / 2 := by
  classical
  rw [quadratic_jump_eq hA hb]
  constructor
  · intro hz ρ hm
    have hp : 0 < (zeroMult ρ : ℝ) :=
      Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hm).1)
    have hle := Finset.single_le_sum (f := fun σ => (zeroMult σ : ℝ) * (mark u σ - 1) ^ 2)
      (fun σ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hm
    rw [hz] at hle
    by_contra hn
    have hx : mark u ρ - 1 ≠ 0 := sub_ne_zero.mpr (fun he => hn ((mark_eq_one_iff hu ρ).mp he))
    exact (not_lt_of_ge hle) (mul_pos hp (sq_pos_of_ne_zero hx))
  · intro h
    apply Finset.sum_eq_zero
    intro ρ hρ
    rw [(mark_eq_one_iff hu ρ).mpr (h ρ hρ)]
    ring

/--
info: 'RiemannResearch.Analysis.PrimeMellinJumps.jumpMoment_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jumpMoment_eq

/--
info: 'RiemannResearch.Analysis.PrimeMellinJumps.quadratic_jump_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_jump_zero_iff

/--
info: 'RiemannResearch.Analysis.PrimeMellinJumps.single_prime_jump_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms single_prime_jump_zero_iff

end RiemannResearch.Analysis.PrimeMellinJumps
