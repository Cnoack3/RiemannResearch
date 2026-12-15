import RiemannResearch.Analysis.MicroscopicRetainedProfile
import RiemannResearch.Analysis.MicroscopicRankBinomialCover
import RiemannResearch.Analysis.OrdinateWindowVariance
import Mathlib.Tactic

/-!
# Exact integral of a chronological rank band

Use whole-line pulses with the height cutoff already in the list. Windows
meeting either endpoint therefore retain their full overlap length.
Tied ordinates are consecutive labels and retain their index distances.
-/
noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.MicroscopicRankCover
open OrdinateWindowVariance

def lineLabels (n : ℕ) (x : ℕ → ℝ) (h t : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun i => t ∈ Ioc (x i-h) (x i)

def population (n : ℕ) (x : ℕ → ℝ) (h t : ℝ) := (lineLabels n x h t).card

theorem lineLabels_convex {x : ℕ → ℝ} (hx : Monotone x) (n : ℕ) (h t : ℝ) :
    ∀ i ∈ lineLabels n x h t, ∀ j ∈ lineLabels n x h t,
      ∀ k : ℕ, i ≤ k → k ≤ j → k ∈ lineLabels n x h t := by
  intro i hi j hj k hik hkj
  obtain ⟨_,hiw⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hjw⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_lt (Finset.mem_range.mp hj')),
    (sub_le_sub_right (hx hkj) h).trans_lt hjw.1,hiw.2.trans (hx hik)⟩

theorem population_eq (n : ℕ) (x : ℕ → ℝ) (h t : ℝ) :
    (population n x h t : ℝ) = ∑ i ∈ Finset.range n, pulse (x i-h) (x i) t := by
  rw [show (population n x h t : ℝ) = ∑ _i ∈ lineLabels n x h t, (1:ℝ) by
    simp [population],lineLabels,Finset.sum_filter]
  simp only [pulse, Set.indicator]

theorem population_double (n : ℕ) (x : ℕ → ℝ) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    population n x (2*h) t = population n x h t + population n x h (t+h) := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add, population_eq, population_eq, population_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pulse, Set.indicator, mem_Ioc]
  split_ifs <;> norm_num <;> grind

theorem population_integrable (n : ℕ) (x : ℕ → ℝ) (h : ℝ) :
    Integrable (fun t => (population n x h t : ℝ)) := by
  simp_rw [population_eq]
  exact integrable_finsetSum _ fun _ _ => pulse_integrable _ _

theorem population_integral (n : ℕ) (x : ℕ → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t : ℝ, (population n x h t : ℝ)) = n*h := by
  simp_rw [population_eq]
  rw [integral_finsetSum _ (fun _ _ => pulse_integrable _ _)]
  simp [integral_pulse, max_eq_left hh]

theorem retained_eq_pairs (s : Finset ℕ) (J : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℕ, i ≤ k → k ≤ j → k ∈ s) :
    retained J s.card = ∑ i ∈ s, ∑ j ∈ s, if j ≤ i+J ∧ i ≤ j+J then (1:ℝ) else 0 := by
  have hc' : (∑ i ∈ s, ∑ j ∈ s, if i + J < j then (1:ℝ) else 0) =
      ((s.card-J).choose 2 : ℝ) := by exact_mod_cast convex_rank_pair_count s J hc
  have hp (i j : ℕ) : (if j ≤ i+J ∧ i ≤ j+J then (1:ℝ) else 0) =
      1 - (if i + J < j then 1 else 0) - (if j + J < i then 1 else 0) := by
    split_ifs <;> norm_num <;> omega
  simp_rw [hp, Finset.sum_sub_distrib]
  rw [show (∑ i ∈ s, ∑ j ∈ s, if j + J < i then (1:ℝ) else 0) =
    (∑ i ∈ s, ∑ j ∈ s, if i + J < j then (1:ℝ) else 0) from Finset.sum_comm, hc']
  simp [retained, pow_two]
  <;> ring

def bandPulse (J : ℕ) (x : ℕ → ℝ) (h : ℝ) (i j : ℕ) (t : ℝ) :=
  if j ≤ i+J ∧ i ≤ j+J then pulse (x i-h) (x i) t * pulse (x j-h) (x j) t else 0

theorem retained_window_eq {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ) (h t : ℝ) :
    retained J (population n x h t) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, bandPulse J x h i j t := by
  rw [population, retained_eq_pairs _ J (lineLabels_convex hx n h t)]
  simp only [lineLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t ∈ Ioc (x i-h) (x i)
  · rw [if_pos hi]
    apply Finset.sum_congr rfl
    intro j _
    simp only [bandPulse, pulse, Set.indicator, hi, if_true]
    split_ifs <;> norm_num
  rw [if_neg hi]
  symm
  exact Finset.sum_eq_zero fun j _ => by simp [bandPulse,pulse,hi]

theorem bandPulse_integrable (J : ℕ) (x : ℕ → ℝ) (h : ℝ) (i j : ℕ) :
    Integrable (fun t => bandPulse J x h i j t) := by
  by_cases hp : j ≤ i+J ∧ i ≤ j+J
  · simp only [bandPulse, if_pos hp, pulse_mul]
    exact pulse_integrable _ _
  simp [bandPulse,hp]

theorem retained_integrable {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ) (h : ℝ) :
    Integrable (fun t => retained J (population n x h t)) := by
  simp_rw [retained_window_eq hx]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    bandPulse_integrable J x h i j

theorem retained_integral {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ) (h : ℝ) :
    (∫ t : ℝ, retained J (population n x h t)) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j ≤ i+J ∧ i ≤ j+J then
      max (h - |x i-x j|) 0 else 0 := by
  simp_rw [retained_window_eq hx]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    bandPulse_integrable J x h i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => bandPulse_integrable J x h i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : j ≤ i+J ∧ i ≤ j+J
  · simp only [bandPulse,if_pos hp,pulse_mul,integral_pulse,overlap_triangle]
  simp [bandPulse,hp]

end RiemannResearch.Analysis.MicroscopicRankCover
