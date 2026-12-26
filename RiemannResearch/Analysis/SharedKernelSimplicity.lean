import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.SharedKernelMesh
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite CY certificates at the actual zeta zeros

Source: ZS-02 papers 213, 1114, 1209 and 2006. These are conditional
reductions. The analytic CY mass and first-moment transfer and all
independent sampling estimates are separate inputs. No successful
cofinal estimate is asserted here.
-/

noncomputable section
open Finset Zeta23

namespace RiemannResearch.Analysis.SharedKernelSamples

open ActualZeroOrdinate

/-- Each distinct positive zero is charged for *every* copy after the first. -/
def cutoffExcess (H : ℝ) : ℝ :=
  ∑ z ∈ cutoff H, ((zeroMult z - 1 : ℕ) : ℝ) / z.im ^ 2

/-- Adding the one-copy term recovers the complete multiplicity sum. -/
theorem cutoffExcess_balance (H : ℝ) :
    cutoffExcess H + (∑ z ∈ cutoff H, 1 / z.im ^ 2) =
      realSum H (fun z => 1 / z.im ^ 2) := by
  unfold cutoffExcess realSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [Nat.cast_sub (show 1 ≤ zeroMult z from multiplicity_pos hz), Nat.cast_one]
  ring

theorem repeat_cost {H : ℝ} {z : ℂ} (hz : z ∈ cutoff H) (hrep : zeroMult z ≠ 1) :
    1 / H ^ 2 ≤ cutoffExcess H := by
  obtain ⟨_, hp, ht⟩ := mem_cutoff.mp hz
  have hm := multiplicity_pos hz
  have hm' : (1 : ℝ) ≤ ((zeroMult z - 1 : ℕ) : ℝ) := by
    have h2 : 1 ≤ zeroMult z - 1 := by omega
    exact_mod_cast h2
  have hs : z.im ^ 2 ≤ H ^ 2 := by
    exact pow_le_pow_left₀ hp.le ht 2
  have hz2 : 0 < z.im ^ 2 := pow_pos hp _
  calc
    _ ≤ 1 / z.im ^ 2 := div_le_div_of_nonneg_left zero_le_one hz2 hs
    _ ≤ ((zeroMult z - 1 : ℕ) : ℝ) / z.im ^ 2 :=
      div_le_div_of_nonneg_right hm' hz2.le
    _ ≤ cutoffExcess H := single_le_sum
      (f := fun w : ℂ => ((zeroMult w - 1 : ℕ) : ℝ) / w.im ^ 2)
      (fun w _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hz

/-- A strict comparison on the analytic side permits equality at the
threshold. This equivalence gives the precise cofinal quantifier. -/
theorem simple_iff_cutoffExcess :
    (∀ T : ℝ, ∀ z ∈ cutoff T, zeroMult z = 1) ↔
      ∀ X : ℝ, ∃ H : ℝ, X ≤ H ∧ 0 < H ∧ cutoffExcess H < 1 / H ^ 2 := by
  constructor
  · intro hs X
    let H := max X 1
    have hp : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨H, le_max_left _ _, hp, ?_⟩
    have he : cutoffExcess H = 0 := by
      exact sum_eq_zero fun z hz => by simp [hs H z hz]
    rw [he]
    exact div_pos zero_lt_one (pow_pos hp _)
  · intro h X z hz
    obtain ⟨H, hX, _, he⟩ := h X
    obtain ⟨hv, hp, ht⟩ := mem_cutoff.mp hz
    by_contra hrep
    exact (not_lt_of_ge (repeat_cost (mem_cutoff.mpr ⟨hv, hp, ht.trans hX⟩) hrep)) he

/-- A finite signed-score estimate at the actual cutoff. The CY transfer
is only used in the direction bounding the finite excess by the full one.
Neither a small observed score nor simplicity is a hypothesis. -/
theorem cutoff_signed (n : ℕ) (a c v b m q D F P : ℕ → ℝ) (H ε L R : ℝ)
    (hcy : cutoffExcess H ≤ L - R)
    (h : Opposed n a c) (hv : ∀ i < n, v i ≤ v (i + 1))
    (h0 : 0 ≤ a 0 * c 0 - v 0) (hd : ∀ i ≤ n, 0 ≤ D i)
    (hε : 0 ≤ ε) (hsmall : ε < 1) (he : ∀ i ≤ n, |F i - D i| ≤ ε * D i)
    (hm : ∑ i ∈ range (n + 1), m i = 2 * L)
    (hq : ∑ i ∈ range (n + 1), q i = R)
    (hy : ∀ i ≤ n, b i * m i ≤ q i) (ht : b n * m n < q n)
    (hw : ∀ i ≤ n, (1 / 2 - b i) * m i ≤ (a i * c i - v i) * slab n D i)
    (hp : P 0 = 0)
    (hstep : ∀ i < n, c i * (a i - a (i + 1)) + (v (i + 1) - v i) ≤ P (i + 1) - P i)
    (hcell : ∀ i ≤ n, P i * slab n D i ≤ q i) :
    (1 + ε) * cutoffExcess H < signedScore n (fun i => a i * c i - v i) F + 2 * ε * L := by
  have hdown := downMass_le n a c v D P q R hd hp hstep hcell hq
  have hgap := signedScore_strict n (fun i => a i * c i - v i) b m q D L R hm hq hy ht hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcy (add_nonneg zero_le_one hε))
    (relative_deficit n a c v D F ε L R h hv h0 hd hε hsmall he hdown hgap)

/-- Signed endpoint displacements remain explicit. This is valid for
separate shifts with a certified log correction, including a common shift
with zero correction. The last shift can be extended constantly to n. -/
theorem cutoff_trial (n : ℕ) (h z J K t T F ξ r u q : ℕ → ℝ)
    (H L R B ε δ κ : ℝ) (hcy : cutoffExcess H ≤ L - R)
    (hq : ∑ i ∈ range (n + 1), q i = R)
    (hsq : ∀ i < n, 2 * h i * z i - J i * z i ^ 2 ≤ q i + t i * (T i - T (i + 1)))
    (htail : B * T n < q n)
    (hk : ∀ i < n, K i - J i = ξ (i + 1) - ξ i + r i)
    (hx : ∀ i < n, |ξ (i + 1)| ≤ u (i + 1))
    (hf : ∀ i < n, |F (i + 1) - T (i + 1)| ≤ δ)
    (hr : ∀ i < n, |z i ^ 2 * r i| ≤ |t (i + 1) - t i| * κ)
    (hu : u 0 = 0) (hz : z n = 0)
    (hb : ∀ i < n, u i + u (i + 1) ≤ ε * J i) :
    cutoffExcess H < L - trial n h z K t F B + boundary n z t T F ξ B +
      ε * (∑ i ∈ range n, J i * z i ^ 2) + variation n t * (δ + κ) := by
  have hg : 0 < R - trial n h z J t T B := by
    rw [trial_gap n h z J t T q B R hq]
    exact add_pos_of_nonneg_of_pos
      (sum_nonneg fun i hi => sub_nonneg.mpr (hsq i (mem_range.mp hi))) (sub_pos.mpr htail)
  have herr := trial_budget n h z J K t T F ξ r u B ε δ κ hk hx hf hr hu hz hb
  linarith only [hcy, hg, (abs_le.mp herr).2]

end RiemannResearch.Analysis.SharedKernelSamples

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.cutoffExcess_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.cutoffExcess_balance

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.simple_iff_cutoffExcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.simple_iff_cutoffExcess

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.cutoff_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.cutoff_signed

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.cutoff_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.cutoff_trial
