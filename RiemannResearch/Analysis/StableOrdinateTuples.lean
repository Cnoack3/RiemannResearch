import RiemannResearch.Analysis.MarkedHalfMass
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact tuple counts under signed changes of ordinate weights

Use the spectral bound and plateau_count from PrimeSpectrumHeight.
The common prefix retains analytic copies. The weight w is subtracted
from unit mass at each copy. The height normalization is unchanged.
This stability result gives no lower bound on the tuple count.
-/

noncomputable section
open Zeta23 Finset

namespace RiemannResearch.Analysis.StableOrdinateTuples
open ActualZeroOrdinate PrimeWordSampling MarkedHalfMass

variable {T : ℝ}

def adjusted (w : Copies T → ℝ) (n : ℕ) : ℝ :=
  fullRow T n - ∑ i : Copies T, w i * removed T i n

theorem row_expansion (w : Copies T → ℝ) (n : ℕ) :
    adjusted w n = ∑ i : Copies T, (1 - w i) * removed T i n := by
  have h : fullRow T n = ∑ i : Copies T, removed T i n := by
    rw [fullRow, trace_copies, Finset.mul_sum]
    rfl
  rw [adjusted, h, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem full_eq_spectral (T : ℝ) {n : ℕ} (hn : 1 < n) :
    fullRow T n = spectralScore T n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : Real.exp (Real.log n / 2) = Real.sqrt n := by
    rw [← Real.log_sqrt hn0.le, Real.exp_log (Real.sqrt_pos_of_pos hn0)]
  rw [fullRow, waveRe, UnifiedPrimeOrdinate.coeff, spectralScore, he]
  ring

theorem change_bound {Z Y : ℝ} (w : Copies T → ℝ) (hT : 0 < T) (hZ : 1 < Z)
    {n : ℕ} (hl : Z ≤ (n : ℝ)) (hu : (n : ℝ) ≤ Y) :
    |adjusted w n - fullRow T n| ≤
      2 * Real.pi * Real.sqrt Y * (∑ i, |w i|) / (T * Real.log Z) := by
  have hz : 0 < Z := by linarith
  have hn := lt_of_lt_of_le hZ hl
  have hzlog := Real.log_pos hZ
  have hnlog := Real.log_pos hn
  have hc : |UnifiedPrimeOrdinate.coeff n / T| ≤
      2 * Real.pi * Real.sqrt Y / (T * Real.log Z) := by
    rw [UnifiedPrimeOrdinate.coeff, abs_div, abs_div, abs_neg,
      abs_of_pos hnlog, abs_of_pos hT, abs_of_nonneg (by positivity : 0 ≤
        2 * Real.pi * Real.sqrt n), ← div_mul_eq_div_div, mul_comm (Real.log n)]
    have hnum : 2 * Real.pi * Real.sqrt n ≤ 2 * Real.pi * Real.sqrt Y :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity)
    have hden := mul_le_mul_of_nonneg_left (Real.log_le_log hz hl) hT.le
    exact (div_le_div_of_nonneg_right hnum (mul_pos hT hnlog).le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hT hzlog) hden)
  rw [adjusted, sub_right_comm, sub_self, zero_sub, abs_neg]
  calc
    _ ≤ ∑ i, |w i * removed T i n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * (2 * Real.pi * Real.sqrt Y / (T * Real.log Z)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, removed, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The constant works simultaneously for every band, weight function,
finite set of candidate starts and finite set of offsets. -/
theorem stable_counts (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z Y T : ℝ), 1 < Z → 1 < T → T ≤ Y ^ 2 →
      16 * (K * Y * Real.log Y) ≤ T →
      ∀ w : Copies T → ℝ,
      32 * Real.pi * Real.sqrt Y * (∑ i, |w i|) ≤ T * Real.log Z →
      ∀ I offsets : Finset ℕ,
      (∀ n ∈ I, ∀ j ∈ offsets, Z ≤ ((n+j : ℕ) : ℝ) ∧ ((n+j : ℕ) : ℝ) ≤ Y) →
      (∑ n ∈ I, ∏ j ∈ offsets, plateau (adjusted w (n+j))) =
        ((I.filter fun n => ∀ j ∈ offsets, (n+j).Prime).card : ℝ) := by
  classical
  obtain ⟨K, hk, spec⟩ := spectral_bound
  refine ⟨K, hk, ?_⟩
  intro Z Y T hz ht htop hsize w hw I offsets hI
  apply plateau_count
  intro n hn j hj
  obtain ⟨hl,hu⟩ := hI n hn j hj
  have ha : 1 < n+j := by exact_mod_cast (lt_of_lt_of_le hz hl)
  refine ⟨ha, ?_⟩
  have ht0 : 0 < T := by linarith
  have hbase := spec Y T ht htop
    (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1) (n+j) ha hu
  have hzero : |fullRow T (n+j) - score (n+j)| ≤ 1/16 := by
    rw [full_eq_spectral T ha]
    apply le_of_mul_le_mul_right _ ht0
    linarith only [hbase, hsize]
  have hpert : |adjusted w (n+j) - fullRow T (n+j)| ≤ 1/16 := by
    refine (change_bound w ht0 hz hl hu).trans ?_
    apply (div_le_iff₀ (mul_pos ht0 (Real.log_pos hz))).mpr
    linarith only [hw]
  exact (abs_sub_le _ (fullRow T (n+j)) _).trans (by linarith only [hzero, hpert])

open scoped Classical in
/-- Deleting labels is allowed even when several labels have equal ordinates. -/
theorem deletion_counts (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z Y T : ℝ), 1 < Z → 1 < T → T ≤ Y ^ 2 →
      16 * (K * Y * Real.log Y) ≤ T →
      ∀ E : Finset (Copies T),
      32 * Real.pi * Real.sqrt Y * E.card ≤ T * Real.log Z →
      ∀ I offsets : Finset ℕ,
      (∀ n ∈ I, ∀ j ∈ offsets, Z ≤ ((n+j : ℕ) : ℝ) ∧ ((n+j : ℕ) : ℝ) ≤ Y) →
      (∑ n ∈ I, ∏ j ∈ offsets, plateau
        (∑ i ∈ (univ \ E), removed T i (n+j))) =
        ((I.filter fun n => ∀ j ∈ offsets, (n+j).Prime).card : ℝ) := by
  classical
  obtain ⟨K,hk,h⟩ := stable_counts rh
  refine ⟨K,hk,?_⟩
  intro Z Y T hz ht htop hsize E he I offsets hI
  let w : Copies T → ℝ := fun i => if i ∈ E then 1 else 0
  have hw : (∑ i, |w i|) = (E.card : ℝ) := by
    have hf : univ.filter (fun i => i ∈ E) = E := by ext; simp
    simp only [w, apply_ite abs, abs_one, abs_zero, ← sum_filter, hf, sum_const,
      nsmul_eq_mul, mul_one]
  have hr (m : ℕ) : adjusted w m = ∑ i ∈ (univ \ E), removed T i m := by
    rw [row_expansion]
    have hf : univ.filter (fun i => i ∉ E) = univ \ E := by ext; simp
    rw [← hf, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ E <;> simp [w, hi]
  have r := h Z Y T hz ht htop hsize w (by rw [hw]; exact he) I offsets hI
  simp_rw [hr] at r
  exact r

/--
info: 'RiemannResearch.Analysis.StableOrdinateTuples.row_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_expansion

/--
info: 'RiemannResearch.Analysis.StableOrdinateTuples.full_eq_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_eq_spectral

/--
info: 'RiemannResearch.Analysis.StableOrdinateTuples.change_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms change_bound

/--
info: 'RiemannResearch.Analysis.StableOrdinateTuples.stable_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stable_counts

/--
info: 'RiemannResearch.Analysis.StableOrdinateTuples.deletion_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deletion_counts

end RiemannResearch.Analysis.StableOrdinateTuples
