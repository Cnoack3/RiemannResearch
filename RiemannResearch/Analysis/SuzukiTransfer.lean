/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A finite transfer estimate for the complementary component

For the equations and the common factor see M. Suzuki,
https://arxiv.org/html/2612.17242v1, (1.14), (1.15), Theorem 4.4 and §7.2.
At iY normalize both real components by ξ(1/2). Use the cell masses of
Y γ and Y / γ. The first row of a product of positive matrices then
bounds the first component directly. We retain both local errors and
the terminal second component. The realization and the required lower
estimate for the first entry of the product are separate inputs.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Zeta23
namespace RiemannResearch.Analysis.SuzukiTailMass
open ActualZeroOrdinate

/-- Enclose one component drop by the mass times the two opposite endpoints. -/
theorem drop_bounds {s t : ℝ} {f g h : ℝ → ℝ}
    (hg : Antitone g) (hh : ∀ x ∈ Set.Ioc s t, 0 ≤ h x)
    (hi : IntegrableOn h (Set.Ioc s t))
    (hj : IntegrableOn (fun x => h x * g x) (Set.Ioc s t))
    (he : f s - f t = ∫ x in Set.Ioc s t, h x * g x) :
    (∫ x in Set.Ioc s t, h x) * g t ≤ f s - f t ∧
    f s - f t ≤ (∫ x in Set.Ioc s t, h x) * g s := by
  rw [he, ← integral_mul_const, ← integral_mul_const]
  constructor
  · apply setIntegral_mono_on (hi.mul_const _) hj measurableSet_Ioc
    exact fun x hx => mul_le_mul_of_nonneg_left (hg hx.2) (hh x hx)
  · apply setIntegral_mono_on hj (hi.mul_const _) measurableSet_Ioc
    exact fun x hx => mul_le_mul_of_nonneg_left (hg hx.1.le) (hh x hx)

/-- c,d are the sampled components and A,B the scaled coefficient masses.
Only cells strictly before n are used. -/
structure Grid (n : ℕ) (A B c d : ℕ → ℝ) : Prop where
  cpos : ∀ i ≤ n, 0 ≤ c i
  dpos : ∀ i ≤ n, 0 ≤ d i
  apos : ∀ i < n, 0 ≤ A i
  bpos : ∀ i < n, 0 ≤ B i
  first : ∀ i < n, A i * d (i+1) ≤ c i - c (i+1) ∧ c i - c (i+1) ≤ A i * d i
  second : ∀ i < n, B i * c (i+1) ≤ d i - d (i+1) ∧ d i - d (i+1) ≤ B i * c i

/-- Local integrated equations with no regularity of the mesh spacing required. -/
theorem Grid.of_integrals (n : ℕ) (t : ℕ → ℝ) (f g h k : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hfp : ∀ i ≤ n, 0 ≤ f (t i)) (hgp : ∀ i ≤ n, 0 ≤ g (t i))
    (hp : ∀ i < n, ∀ x ∈ Set.Ioc (t i) (t (i+1)), 0 ≤ h x ∧ 0 ≤ k x)
    (hu : ∀ i < n, IntegrableOn h (Set.Ioc (t i) (t (i+1))) ∧
      IntegrableOn (fun x => h x * g x) (Set.Ioc (t i) (t (i+1))) ∧
      f (t i) - f (t (i+1)) = ∫ x in Set.Ioc (t i) (t (i+1)), h x * g x)
    (hv : ∀ i < n, IntegrableOn k (Set.Ioc (t i) (t (i+1))) ∧
      IntegrableOn (fun x => k x * f x) (Set.Ioc (t i) (t (i+1))) ∧
      g (t i) - g (t (i+1)) = ∫ x in Set.Ioc (t i) (t (i+1)), k x * f x) :
    Grid n (fun i => ∫ x in Set.Ioc (t i) (t (i+1)), h x)
      (fun i => ∫ x in Set.Ioc (t i) (t (i+1)), k x) (f ∘ t) (g ∘ t) where
  cpos := hfp
  dpos := hgp
  apos i hi := setIntegral_nonneg measurableSet_Ioc fun x hx => (hp i hi x hx).1
  bpos i hi := setIntegral_nonneg measurableSet_Ioc fun x hx => (hp i hi x hx).2
  first i hi := drop_bounds (f := f) (h := h) hg (fun x hx => (hp i hi x hx).1)
    (hu i hi).1 (hu i hi).2.1 (hu i hi).2.2
  second i hi := drop_bounds (f := g) (h := k) hf (fun x hx => (hp i hi x hx).2)
    (hv i hi).1 (hv i hi).2.1 (hv i hi).2.2

/-- First row after multiplying [[1,Aᵢ],[Bᵢ,1]] in chronological order. -/
def transferRow (A B : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | i+1 => let r := transferRow A B i
           (r.1 + r.2 * B i, r.2 + r.1 * A i)

variable {n : ℕ} {A B c d : ℕ → ℝ}

def paired (A B c d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (transferRow A B i).1 * c i + (transferRow A B i).2 * d i

def cellError (A B c d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (transferRow A B i).1 * (c i - c (i+1) - A i * d (i+1)) +
  (transferRow A B i).2 * (d i - d (i+1) - B i * c (i+1))

theorem paired_step (A B c d : ℕ → ℝ) (i : ℕ) :
    paired A B c d i = paired A B c d (i+1) + cellError A B c d i := by
  simp only [paired, cellError, transferRow]
  ring

theorem transfer_exact (A B c d : ℕ → ℝ) (n : ℕ) :
    c 0 = paired A B c d n + ∑ i ∈ Finset.range n, cellError A B c d i := by
  induction n with
  | zero => simp [paired, transferRow]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, paired_step A B c d i]
    ring

theorem Grid.row_bounds (s : Grid n A B c d) (i : ℕ) (hi : i ≤ n) :
    1 ≤ (transferRow A B i).1 ∧ 0 ≤ (transferRow A B i).2 ∧
    (transferRow A B i).2 ≤ (transferRow A B i).1 * ∑ j ∈ Finset.range i, A j := by
  induction i with
  | zero => simp [transferRow]
  | succ i ih =>
    obtain ⟨hp,hq,hu⟩ := ih (by omega)
    have ha := s.apos i hi
    have hb := s.bpos i hi
    have h := mul_nonneg hq hb
    have hs : 0 ≤ ∑ j ∈ Finset.range i, A j :=
      Finset.sum_nonneg fun j hj => s.apos j ((Finset.mem_range.mp hj).trans_le (by omega))
    simp only [transferRow, Finset.sum_range_succ]
    refine ⟨hp.trans (le_add_of_nonneg_right h), add_nonneg hq
      (mul_nonneg (zero_le_one.trans hp) ha), ?_⟩
    exact (add_le_add hu (le_refl ((transferRow A B i).1 * A i))).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h) (add_nonneg hs ha))

theorem Grid.cell_bounds (s : Grid n A B c d) (i : ℕ) (hi : i < n) :
    0 ≤ cellError A B c d i ∧
    cellError A B c d i ≤ A i * B i * paired A B c d i := by
  obtain ⟨hp,hq,_⟩ := s.row_bounds i hi.le
  have h := zero_le_one.trans hp
  obtain ⟨hl,hu⟩ := s.first i hi
  obtain ⟨kl,ku⟩ := s.second i hi
  have hc : c i - c (i+1) - A i * d (i+1) ≤ A i * (B i * c i) := by
    linarith only [hu, mul_le_mul_of_nonneg_left ku (s.apos i hi)]
  have hd : d i - d (i+1) - B i * c (i+1) ≤ B i * (A i * d i) := by
    linarith only [ku, mul_le_mul_of_nonneg_left hu (s.bpos i hi)]
  unfold cellError paired
  refine ⟨add_nonneg (mul_nonneg h (sub_nonneg.mpr hl))
    (mul_nonneg hq (sub_nonneg.mpr kl)), ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hc h)
    (mul_le_mul_of_nonneg_left hd hq)).trans_eq (by ring)

theorem Grid.error_bounds (s : Grid n A B c d) :
    0 ≤ ∑ i ∈ Finset.range n, cellError A B c d i ∧
    ∑ i ∈ Finset.range n, cellError A B c d i ≤
      (∑ i ∈ Finset.range n, A i * B i) * c 0 := by
  refine ⟨Finset.sum_nonneg fun i hi => (s.cell_bounds i (Finset.mem_range.mp hi)).1, ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : paired A B c d i ≤ c 0 := by
    have hn : 0 ≤ ∑ j ∈ Finset.range i, cellError A B c d j :=
      Finset.sum_nonneg fun j hj => (s.cell_bounds j ((Finset.mem_range.mp hj).trans hi')).1
    exact (le_add_of_nonneg_right hn).trans_eq (transfer_exact A B c d i).symm
  exact (s.cell_bounds i hi').2.trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (s.apos i hi') (s.bpos i hi')))

/-- The computable first entry gives a direct bound, without a lower
estimate on any reciprocal tail. The other direction quantifies its
sharpness using a terminal ratio bound and the mesh error. -/
theorem Grid.enclosure (s : Grid n A B c d) {R : ℝ} (hr : d n ≤ R * c n) :
    (transferRow A B n).1 * c n ≤ c 0 ∧
    (1 - ∑ i ∈ Finset.range n, A i * B i) * c 0 ≤
      (transferRow A B n).1 * c n * (1 + (∑ i ∈ Finset.range n, A i) * R) := by
  obtain ⟨_,hq,hu⟩ := s.row_bounds n le_rfl
  obtain ⟨hl,he⟩ := s.error_bounds
  have hx := transfer_exact A B c d n
  unfold paired at hx
  constructor
  · linarith only [hx, hl, mul_nonneg hq (s.dpos n le_rfl)]
  · have ht := mul_le_mul hu hr (s.dpos n le_rfl) (hq.trans hu)
    linarith only [hx, he, ht]

/-- A single repeated zero caps every first entry at this probe. -/
theorem Grid.collision (s : Grid n A B c d) {H Y : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c n) :
    (ρ.im^2 + Y^2) * (transferRow A B n).1 ≤ ρ.im^2 * c 0 := by
  obtain ⟨_,hpos,_⟩ := mem_cutoff.mp hρ
  obtain ⟨hp,hq,_⟩ := s.row_bounds n le_rfl
  have hx := transfer_exact A B c d n
  unfold paired at hx
  have hb : (transferRow A B n).1 * c n ≤ c 0 := by
    linarith only [hx, s.error_bounds.1, mul_nonneg hq (s.dpos n le_rfl)]
  have h := (mul_le_mul_of_nonneg_left ((repeated_floor hρ hm Y).trans link)
    (zero_le_one.trans hp)).trans hb
  field_simp at h
  linarith only [h]

/-- A tail mass upper bound supplies the terminal ratio when the
second component becomes arbitrarily small along the tail. -/
theorem terminal_bound {a R : ℝ} {f g k : ℝ → ℝ}
    (hf : Antitone f) (ha : 0 ≤ f a)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, a ≤ b ∧ g b ≤ ε ∧
      (∀ x ∈ Set.Ioc a b, 0 ≤ k x) ∧ IntegrableOn k (Set.Ioc a b) ∧
      IntegrableOn (fun x => k x * f x) (Set.Ioc a b) ∧
      g a - g b = (∫ x in Set.Ioc a b, k x * f x) ∧
      (∫ x in Set.Ioc a b, k x) ≤ R) :
    g a ≤ R * f a := by
  by_contra! h
  obtain ⟨b,_,hg,hk,hi,hj,he,hr⟩ := tail ((g a - R * f a)/2) (by linarith)
  have hd := (drop_bounds (f := g) (s := a) (t := b) hf hk hi hj he).2
  linarith only [h, hg, hd, mul_le_mul_of_nonneg_right hr ha]

/-- A cap on just the A masses suffices for the discretization error. -/
theorem Grid.mesh_bound (s : Grid n A B c d) {δ : ℝ} (h : ∀ i < n, A i ≤ δ) :
    (∑ i ∈ Finset.range n, A i * B i) ≤ δ * ∑ i ∈ Finset.range n, B i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (h i (Finset.mem_range.mp hi)) (s.bpos i (Finset.mem_range.mp hi))

/-- A fine grid and a small terminal ratio make the entry sharp within
a factor four. No lower mass hypothesis appears in either direction. -/
theorem Grid.sharp (s : Grid n A B c d) {R : ℝ} (hr : d n ≤ R * c n)
    (hm : (∑ i ∈ Finset.range n, A i * B i) ≤ 1 / 2)
    (ht : (∑ i ∈ Finset.range n, A i) * R ≤ 1) :
    c 0 ≤ 4 * ((transferRow A B n).1 * c n) := by
  have hp := mul_nonneg (zero_le_one.trans (s.row_bounds n le_rfl).1) (s.cpos n le_rfl)
  linarith only [(s.enclosure hr).2, mul_le_mul_of_nonneg_right hm (s.cpos 0 (Nat.zero_le n)),
    mul_le_mul_of_nonneg_left ht hp]

/-- Conditional reduction. The family and comparison are fixed first.
The strict growth test uses only the initial value and two arrays of
cell masses, with no sampled components among its variables. -/
theorem simple_of_transfer (rh : RiemannHypothesis)
    {ι : Type*} (Y F : ι → ℝ) (N : ι → ℕ) (A B c d : ι → ℕ → ℝ)
    (system : ∀ j, Grid (N j) (A j) (B j) (c j) (d j))
    (initial : ∀ j, c j 0 = F j)
    (link : ∀ j H, repeatedProduct H (Y j) ≤ c j (N j))
    (growth : ∀ K : ℝ, 0 < K → ∃ j, K * F j <
      (Y j)^2 * (transferRow (A j) (B j) (N j)).1) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 from
    (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp this).2
  intro H ρ hρ
  obtain ⟨hz,hpos,_⟩ := mem_cutoff.mp hρ
  refine ⟨RH_implies_on_line rh hz, ?_⟩
  by_contra hne
  have hmul := multiplicity_pos hρ
  obtain ⟨j,hgt⟩ := growth (ρ.im^2) (by positivity)
  rw [← initial j] at hgt
  have hp := ((system j).row_bounds (N j) le_rfl).1
  linarith only [(system j).collision hρ (by omega) (link j H), hgt,
    mul_nonneg (sq_nonneg ρ.im) (zero_le_one.trans hp)]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Grid.of_integrals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.of_integrals

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Grid.enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.enclosure

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.simple_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_transfer

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.terminal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Grid.mesh_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.mesh_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Grid.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.sharp

end RiemannResearch.Analysis.SuzukiTailMass
