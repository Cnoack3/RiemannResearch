import RiemannResearch.Analysis.PassageMomentRate
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From zero counts to the Chapter 04 moment

Source: the December 15 Chapter 04 moment estimate. A finite rank argument
avoids a moving partition and keeps every copy at the boundary. The coarse
uniform estimate uses only the project's Ingham--Littlewood theorem.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine

open RiemannResearch.Analysis.ZeroOrdinate
namespace PassageMoment

/-- Weak L¹ to L¹ on a finite set. At equal arguments we charge every tie.
The proof removes a largest argument, whose rank is the full cardinality. -/
theorem sum_le_of_ranks {ι : Type*} (u : ι → ℝ) (f : ι → ℝ)
    (s : Finset ι) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ s, (∑ j ∈ s, if u j ≤ u i then (1 : ℝ) else 0) * f i ≤ B) :
    ∑ i ∈ s, f i ≤ B * (1 + Real.log s.card) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hm⟩ := s.exists_max_image u hs
      have hb := h i hi
      have hcard : (∑ j ∈ s, if u j ≤ u i then (1 : ℝ) else 0) = (s.card:ℝ) := by
        calc
          _ = ∑ _j ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun j hj => if_pos (hm j hj)
          _ = _ := by simp
      rw [hcard] at hb
      have hc : s.card = (s.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      have hn : (s.card:ℝ) = ((s.erase i).card:ℝ) + 1 := by exact_mod_cast hc
      rw [← Finset.sum_erase_add _ _ hi]
      by_cases he : s.erase i = ∅
      · rw [he, Finset.sum_empty, zero_add, hc, he]
        rw [hc, he] at hb
        simpa using hb
      have hi' := ih (s.erase i) (Finset.erase_ssubset hi) (fun j hj =>
        le_trans (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i s)
            (fun k _ _ => by split <;> norm_num)) (hf j))
          (h j (Finset.mem_of_mem_erase hj)))
      have ht : (0:ℝ) < (s.erase i).card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have hn' : (0:ℝ) < s.card := by linarith
      have hl := Real.log_le_sub_one_of_pos (div_pos ht hn')
      rw [Real.log_div ht.ne' hn'.ne'] at hl
      have hf' : f i ≤ B * (Real.log s.card - Real.log (s.erase i).card) := by
        apply (mul_le_mul_iff_right₀ hn').mp
        refine hb.trans ?_
        have hlog : 1 ≤ (s.card:ℝ) * (Real.log s.card - Real.log (s.erase i).card) := by
          have hu := (le_div_iff₀ hn').mp (show
            Real.log (s.erase i).card - Real.log s.card + 1 ≤
            ((s.erase i).card:ℝ) / (s.card:ℝ) by linarith)
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hlog hB]
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hB]

theorem rank_le (T : ℝ) (ρ : ℂ) :
    (∑ c : Copies T, if gap c.1.1 ≤ gap ρ then (1 : ℝ) else 0) ≤
      2 * rightInclusiveCount T (1 - gap ρ) := by
  let g : ℂ → ℝ := fun z => if 1 - gap ρ ≤ z.re then 1 else 0
  have he : 2 * rightInclusiveCount T (1 - gap ρ) =
      realSum T (fun z => g z + g (reflect z)) := by
    rw [realSum_add, realSum_reflect, two_mul]
    rfl
  rw [he, realSum_eq_copies]
  apply Finset.sum_le_sum
  intro c _
  have hg (z : ℂ) : 0 ≤ g z := by unfold g; split <;> norm_num
  by_cases h : gap c.1.1 ≤ gap ρ
  · rw [if_pos h]
    have hv : 1 - gap ρ ≤ c.1.1.re ∨ 1 - gap ρ ≤ (reflect c.1.1).re := by
      rw [reflect_re]
      unfold gap at h ⊢
      rcases le_total 0 (c.1.1.re - 1 / 2) with hc | hc
      · rw [abs_of_nonneg hc] at h
        left; linarith
      · rw [abs_of_nonpos hc] at h
        right; linarith
    rcases hv with hv | hv
    · have he' : g c.1.1 = 1 := if_pos hv
      rw [he']
      exact le_add_of_nonneg_right (hg _)
    · have he' : g (reflect c.1.1) = 1 := if_pos hv
      rw [he']
      exact le_add_of_nonneg_left (hg _)
  · rw [if_neg h]
    exact add_nonneg (hg _) (hg _)

/-- Only the thresholds occupied by actual occurrences need checking. -/
theorem mass_of_count {T s B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
      rightInclusiveCount T (1 - gap ρ) ≤ B * Real.exp (s * gap ρ)) :
    mass T s ≤ 2 * B * (1 + Real.log (Ncount 0 T : ℝ)) := by
  unfold mass
  rw [realSum_eq_copies, ← card_copies, ← Finset.card_univ]
  apply sum_le_of_ranks (fun c : Copies T => gap c.1.1) _ _ (by positivity)
    (fun _ => (Real.exp_pos _).le)
  intro c _
  refine (mul_le_mul_of_nonneg_right
    ((rank_le T c.1.1).trans (mul_le_mul_of_nonneg_left (h _ c.1.2) (by norm_num)))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_assoc (2*B), ← Real.exp_add]
  rw [show s * gap c.1.1 + -s * gap c.1.1 = 0 by ring, Real.exp_zero, mul_one]

/-- A linear majorant of the logarithmic count on the occupied gaps, with
an arbitrary intercept. The normalization is exact even if p varies. -/
theorem log_mass_bound {T s b E : ℝ}
    (h : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, rightInclusiveCount T (1 - gap ρ) ≤
      Real.exp (E + s * (gap ρ - b))) :
    mass T s ≤ 2 * Real.exp (E - s * b) * (1 + Real.log (Ncount 0 T : ℝ)) := by
  apply mass_of_count (Real.exp_pos _).le
  intro ρ hρ
  rw [← Real.exp_add]
  exact (h ρ hρ).trans_eq (by congr 1; ring)

def charge (T : ℝ) := Real.log (2 * (1 + Real.log (Ncount 0 T : ℝ)))

theorem rate_of_counts (o : RowOrder) {T p b E r : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hN : 0 < Ncount 0 T) (hr : Real.log 2 ≤ r * top n)
    (h : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, rightInclusiveCount T (1 - gap ρ) ≤
      Real.exp (E + p * top n * (gap ρ - b)))
    (hc : E + charge T ≤ Real.log (Ncount 0 T : ℝ) + p * top n * (r - 1 / 2 + b)) :
    rate o n T p ≤ r := by
  have hNp : (1 : ℝ) ≤ Ncount 0 T := by exact_mod_cast hN
  have hl := Real.log_nonneg hNp
  have he : Real.exp (charge T) = 2 * (1 + Real.log (Ncount 0 T : ℝ)) :=
    Real.exp_log (by positivity)
  apply rate_le o hn hp hN hr
  refine (log_mass_bound h).trans ?_
  calc
    _ = Real.exp (E - p * top n * b + charge T) := by rw [Real.exp_add, he]; ring
    _ ≤ Real.exp (p * top n * (r - 1/2) + Real.log (Ncount 0 T : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < Ncount 0 T)]

/-- Internal Ingham--Littlewood estimate at every occupied threshold.
All factors independent of T are absorbed by one extra logarithm. -/
theorem ingham_at_gaps :
    ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
      rightInclusiveCount T (1 - gap ρ) ≤
        Real.exp (4 * Real.log (Real.log T) + 3 * Real.log T * gap ρ) := by
  obtain ⟨C, hC, h⟩ := exists_ingham_littlewood_density_all_heights
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL hL1
  intro ρ hρ
  have hu := gap_pos hρ
  have hv : gap ρ ≤ 1/2 := sub_le_self _ (abs_nonneg _)
  have hs : 1 - gap ρ ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith, by linarith⟩
  let q := 3 * (1 - (1 - gap ρ)) / (2 - (1 - gap ρ))
  have hq : q ≤ 3 * gap ρ := by
    unfold q
    apply (div_le_iff₀ (by linarith : 0 < 2 - (1 - gap ρ))).mpr
    nlinarith [sq_nonneg (gap ρ)]
  have hq' : q ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by linarith : 0 < 2 - (1 - gap ρ))).mpr
    linarith
  have hTp : 0 < T := by linarith
  have hLp : 0 < Real.log T := by linarith
  refine (h T hT _ hs).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_)
  change C * (T ^ q * Real.log T ^ ((2:ℝ) + q)) ≤ _
  calc
    _ ≤ Real.log T * (T ^ (3 * gap ρ) * Real.log T ^ (3:ℝ)) := by
      have hT1 : 1 ≤ T := by linarith
      gcongr
      linarith
    _ = _ := by
      rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLp,
        show 4 * Real.log (Real.log T) + 3 * Real.log T * gap ρ =
          Real.log (Real.log T) + (Real.log T * (3 * gap ρ) + Real.log (Real.log T) * 3) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hLp]

theorem eventually_cost :
    ∀ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      Real.log T ≤ Real.log (Ncount 0 T : ℝ) ∧
      Real.log (Ncount 0 T : ℝ) ≤ Real.log T + Real.log (Real.log T) ∧
      charge T ≤ 2 * Real.log (Real.log T) := by
  have hc : 1 / (2 * Real.pi) < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith [Real.pi_gt_three]
  filter_upwards [eventually_count_ge_log, eventually_count_le_log_of_lt hc,
    Real.tendsto_log_atTop.eventually_ge_atTop (16 * Real.pi),
    eventually_gt_atTop (1:ℝ)] with T hlo hhi hL hT
  have hTp : 0 < T := by linarith
  have hLp : 0 < Real.log T := Real.log_pos hT
  have ht : T ≤ (Ncount 0 T : ℝ) := by
    refine le_trans ?_ hlo
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  have hNp := hTp.trans_le ht
  have hl := Real.log_le_log hTp ht
  have hu := Real.log_le_log hNp hhi
  rw [one_mul, Real.log_mul hTp.ne' hLp.ne'] at hu
  refine ⟨by exact_mod_cast hNp, hl, hu, ?_⟩
  have hm : 6 ≤ Real.log T := by linarith [Real.pi_gt_three]
  have hb : 2 * (1 + Real.log (Ncount 0 T : ℝ)) ≤ Real.log T * Real.log T := by
    nlinarith [Real.log_le_sub_one_of_pos hLp]
  unfold charge
  rw [two_mul (Real.log (Real.log T)), ← Real.log_mul hLp.ne' hLp.ne']
  exact Real.log_le_log (by linarith) hb

theorem eventually_mass_internal :
    ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 3 * Real.log T ≤ s →
      mass T s ≤ Real.exp (6 * Real.log (Real.log T)) := by
  filter_upwards [ingham_at_gaps, eventually_cost] with T h hh
  intro s hs
  have hN : (1:ℝ) ≤ Ncount 0 T := by exact_mod_cast hh.1
  have hl := Real.log_nonneg hN
  have he : Real.exp (charge T) = 2 * (1 + Real.log (Ncount 0 T : ℝ)) :=
    Real.exp_log (by positivity)
  have hu : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, rightInclusiveCount T (1 - gap ρ) ≤
      Real.exp (4 * Real.log (Real.log T) + s * (gap ρ - 0)) := by
    intro ρ hρ
    simp only [sub_zero]
    exact (h ρ hρ).trans (Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right hs (gap_pos hρ).le) _))
  refine (log_mass_bound hu).trans ?_
  calc
    _ = Real.exp (4 * Real.log (Real.log T) + charge T) := by rw [Real.exp_add, he]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hh.2.2.2])

/-- No external density or strip assumption. Uniform for all p and n
satisfying the explicit finite inequalities, with a saving on the mesh scale. -/
theorem moving_saving (o : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      3 * Real.log T ≤ p * top n →
      6 * Real.log (Real.log T) ≤ p * Real.log (4/3) →
      Real.log 6 ≤ top n / 2 - Real.log T / p →
      rate o n T p ≤ (top n / 2 - Real.log T / p - Real.log (6/5)) / top n := by
  filter_upwards [eventually_cost, eventually_mass_internal] with T hc hm
  intro n hn p hp hs hL ht
  let x := top n / 2 - Real.log T / p
  let b := (x + Real.log (4/3)) / top n
  have hb : b * top n = x + Real.log (4/3) := div_mul_cancel₀ _ (top_pos n).ne'
  have hu : mass T (p * top n) ≤
      Real.exp (p * top n * (b - 1/2)) * (Ncount 0 T : ℝ) := by
    refine (hm _ hs).trans ?_
    have hNp : (0:ℝ) < Ncount 0 T := by exact_mod_cast hc.1
    calc
      _ ≤ Real.exp (p * top n * (b - 1/2) + Real.log (Ncount 0 T : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hbe : p * top n * (b - 1/2) = p * Real.log (4/3) - Real.log T := by
          dsimp [b, x]
          have hn' := top_pos n
          field_simp
          ring
        linarith [hc.2.1]
      _ = _ := by rw [Real.exp_add, Real.exp_log hNp]
  refine (rate_bound o hn hp hc.1 hu).trans (div_le_div_of_nonneg_right ?_ (top_pos n).le)
  have hx : 6 ≤ Real.exp x := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<6)).mp ht
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  change 1 + Real.exp (b * top n) / 2 ≤ Real.exp (x - Real.log (6/5))
  rw [hb, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<4/3), Real.exp_sub x (Real.log (6/5)),
    Real.exp_log (by norm_num : (0:ℝ)<6/5)]
  linarith

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
