import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.PrimeMellinWindowEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical sliding windows for the signed Mellin jumps

Window starts range over the entire real line. An atom at x belongs to
(t,t+h] exactly for starts in [x-h,x), including when the atom is the last
one in the observation cutoff. Each occupied height occurs once; its Mellin
jump already includes all zero orders there.

Source: user-provided sliding-window argument, 2026-12-07. The unweighted
overlap geometry is shared with `OrdinateWindowVariance.overlap_triangle`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeMellinSlidingEnergy
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps PrimeMellinWindowEnergy

/-- Signed mass of the atoms in the forward half-open window. -/
def slidingJump (s : Finset ℝ) (d : ℝ → ℝ) (h t : ℝ) : ℝ :=
  ∑ x ∈ s, (Ico (x - h) x).indicator (fun _ => d x) t

theorem slidingJump_eq (s : Finset ℝ) (d : ℝ → ℝ) (h t : ℝ) :
    slidingJump s d h t = ∑ x ∈ s, if t < x ∧ x ≤ t + h then d x else 0 := by
  classical
  unfold slidingJump
  apply Finset.sum_congr rfl
  intro x _
  simp only [indicator, mem_Ico, sub_le_iff_le_add, and_comm]

/-- Absolute energy, normalized only by physical bandwidth. -/
def slidingEnergy (s : Finset ℝ) (d : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∫ t : ℝ, slidingJump s d h t ^ 2) / h

private theorem weighted_overlap (h x y c e t : ℝ) :
    (Ico (x - h) x).indicator (fun _ => c) t *
      (Ico (y - h) y).indicator (fun _ => e) t =
    (Ico (max (x-h) (y-h)) (min x y)).indicator (fun _ => c*e) t := by
  rw [← Ico_inter_Ico]
  simp only [indicator, mem_inter_iff]
  split_ifs <;> simp_all

private theorem overlap_integrable (l r c : ℝ) :
    Integrable ((Ico l r).indicator (fun _ => c)) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem slidingJump_square (s : Finset ℝ) (d : ℝ → ℝ) (h t : ℝ) :
    slidingJump s d h t ^ 2 = ∑ x ∈ s, ∑ y ∈ s,
      (Ico (max (x-h) (y-h)) (min x y)).indicator (fun _ => d x * d y) t := by
  simp only [slidingJump, pow_two, Finset.sum_mul, Finset.mul_sum, weighted_overlap]
  rw [Finset.sum_comm]

theorem slidingJump_integrable (s : Finset ℝ) (d : ℝ → ℝ) (h : ℝ) :
    Integrable (slidingJump s d h) :=
  integrable_finsetSum s (fun x _ => overlap_integrable _ _ (d x))

theorem slidingJump_sq_integrable (s : Finset ℝ) (d : ℝ → ℝ) (h : ℝ) :
    Integrable (fun t => slidingJump s d h t ^ 2) := by
  simp_rw [slidingJump_square]
  exact integrable_finsetSum s (fun x _ => integrable_finsetSum s
    (fun y _ => overlap_integrable _ _ (d x * d y)))

private theorem normalized_overlap {h : ℝ} (hh : 0 < h) (v : ℝ) :
    max (h - v) 0 / h = max (1 - v / h) 0 := by
  by_cases hv : v ≤ h
  · rw [max_eq_left (sub_nonneg.mpr hv),
      max_eq_left (sub_nonneg.mpr ((div_le_one hh).mpr hv)), sub_div, div_self hh.ne']
  · have hv' := le_of_not_ge hv
    rw [max_eq_right (sub_nonpos.mpr hv'), zero_div,
      max_eq_right (sub_nonpos.mpr ((one_le_div hh).mpr hv'))]

/-- The exact finite triangle expansion holds for signed real weights as well. -/
theorem slidingEnergy_eq (s : Finset ℝ) (d : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    slidingEnergy s d h = ∑ x ∈ s, ∑ y ∈ s,
      d x * d y * max (1 - |x - y| / h) 0 := by
  classical
  unfold slidingEnergy
  simp_rw [slidingJump_square]
  rw [integral_finsetSum s (fun x _ => integrable_finsetSum s
    (fun y _ => overlap_integrable _ _ (d x * d y))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum s (fun y _ => overlap_integrable _ _ (d x * d y)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
    OrdinateWindowVariance.overlap_triangle, smul_eq_mul, mul_comm _ (d x * d y),
    mul_div_assoc, normalized_overlap hh]

theorem diagonal_le_slidingEnergy (s : Finset ℝ) (d : ℝ → ℝ)
    (hd : ∀ x ∈ s, 0 ≤ d x) {h : ℝ} (hh : 0 < h) :
    (∑ x ∈ s, (d x)^2) ≤ slidingEnergy s d h := by
  rw [slidingEnergy_eq s d hh]
  apply Finset.sum_le_sum
  intro x hx
  have le := Finset.single_le_sum (f := fun y : ℝ =>
    d x * d y * max (1 - |x-y| / h) 0)
    (fun y hy => mul_nonneg (mul_nonneg (hd x hx) (hd y hy)) (le_max_right _ _)) hx
  simpa [pow_two] using le

/-- A single atom has exactly the same absolute energy at every positive width. -/
theorem slidingEnergy_singleton (x : ℝ) (d : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    slidingEnergy {x} d h = (d x)^2 := by
  simp [slidingEnergy_eq _ _ hh, pow_two]

/-- A fixed zero supplies a width-independent, multiplicity-sensitive floor. -/
theorem fixed_zero_le_slidingEnergy {A T u h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 < h) {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    ((zeroMult ρ : ℝ) * ((u * (ρ.re - 1/2))^2 / 2))^2 ≤
      slidingEnergy (windowHeights 0 T) (jumpExcess A u) h := by
  classical
  obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
  have hf : ρ ∈ ordinateFiber ρ.im :=
    Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, hp, le_rfl⟩, rfl⟩
  have hw : ρ.im ∈ windowHeights 0 T :=
    Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hp.le⟩, rfl⟩
  calc
    _ ≤ (jumpExcess A u ρ.im)^2 := pow_le_pow_left₀ (by positivity)
      (quadratic_charge_le_jump (u := u) hA hb hf) 2
    _ ≤ ∑ x ∈ windowHeights 0 T, (jumpExcess A u x)^2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (jumpExcess A u x)) hw
    _ ≤ _ := diagonal_le_slidingEnergy _ _ (fun x _ => jumpExcess_nonneg hA hb u x) hh

/-- Arbitrarily small absolute energies along a cofinal height schedule
characterize RH. The positive widths may vary freely with the index. -/
theorem cofinal_slidingEnergy_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      slidingEnergy (windowHeights 0 (T n)) (jumpExcess A u) (h n) < ε) ↔
        RiemannHypothesis := by
  classical
  constructor
  · intro hs
    apply (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp
    intro B ρ hρ
    by_contra hoff
    have hcharge : 0 < ((zeroMult ρ : ℝ) * ((u * (ρ.re - 1/2))^2 / 2))^2 :=
      sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ))
        (div_pos (sq_pos_of_ne_zero (mul_ne_zero hu (sub_ne_zero.mpr hoff))) (by norm_num)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hT) B)
    obtain ⟨n, hn, he⟩ := hs _ hcharge N
    exact (not_lt_of_ge (fixed_zero_le_slidingEnergy hA hb (hh n)
      (cutoff_subset_of_le (hN n hn) hρ))) he
  · intro hr ε hε N
    have hz (x : ℝ) : jumpExcess A u x = 0 :=
      sub_eq_zero.mpr ((all_one_prime_jumps_iff_RH hA hb hu).mpr hr x)
    exact ⟨N, le_rfl, by simp [slidingEnergy_eq _ _ (hh N), hz, hε]⟩

/-- At the single prime 2 one may require convergence on the entire chosen
height schedule. A positive empty lower contour endpoint exists unconditionally. -/
theorem exists_base_logTwo_tendsto_iff_RH :
    ∃ A : ℝ, 0 < A ∧ cutoff A = ∅ ∧
      ∀ (T h : ℕ → ℝ), Tendsto T atTop atTop → (∀ n, 0 < h n) →
      (Tendsto (fun n => slidingEnergy (windowHeights 0 (T n))
        (jumpExcess A (Real.log 2)) (h n)) atTop (𝓝 0) ↔ RiemannHypothesis) := by
  obtain ⟨A, hA, _, hb⟩ := exists_empty_lower_landau_cutoff
  have hu : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨A, hA, hb, ?_⟩
  intro T h hT hh
  constructor
  · intro he
    apply (cofinal_slidingEnergy_iff_RH hA hb hu hT hh).mp
    intro ε hε N
    obtain ⟨K, hK⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
    exact ⟨max N K, le_max_left _ _, hK _ (le_max_right _ _)⟩
  · intro hr
    have hz (x : ℝ) : jumpExcess A (Real.log 2) x = 0 :=
      sub_eq_zero.mpr ((all_one_prime_jumps_iff_RH hA hb hu).mpr hr x)
    have he (n : ℕ) : slidingEnergy (windowHeights 0 (T n))
        (jumpExcess A (Real.log 2)) (h n) = 0 := by
      simp [slidingEnergy_eq _ _ (hh n), hz]
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- info: 'RiemannResearch.Analysis.PrimeMellinSlidingEnergy.slidingEnergy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slidingEnergy_eq

/-- info: 'RiemannResearch.Analysis.PrimeMellinSlidingEnergy.cofinal_slidingEnergy_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_slidingEnergy_iff_RH

end RiemannResearch.Analysis.PrimeMellinSlidingEnergy
