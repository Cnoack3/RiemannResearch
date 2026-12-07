import RiemannResearch.RH.PhysicalCardinalDual26Data
import RiemannResearch.RH.PhysicalCardinalResidueTrials

/-!
# The first obstruction to the rank-64 reflected method

For every real trial on conductors 2 through 65, the first 2000 physical sites
alone exceed the site-26 reflected threshold by at least 1/25000.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.ReflectedDual26

def normalizedWeight (j : ℕ) : ℝ := (weight j : ℝ) / scale

private theorem normalized_moment (d : ℕ) (hd : d ∈ Finset.Icc 2 65) :
    ∑ j ∈ offSites, normalizedWeight j * residue d j =
      -(2 * positiveWeight 26) * residue d 26 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hd
  let t : Fin 64 := ⟨d - 2, by omega⟩
  have ht : t.val + 2 = d := by dsimp [t]; omega
  have hm := all_moments t
  rw [ht] at hm
  have hr : (∑ j ∈ offSites, (weight j : ℝ) * (j % d : ℕ)) =
      -(charge : ℝ) * (26 % d : ℕ) := by
    unfold moment at hm
    have hcast := congrArg (fun x : ℤ => (x : ℝ)) hm
    push_cast at hcast
    exact hcast
  calc
    _ = (∑ j ∈ offSites, (weight j : ℝ) * (j % d : ℕ)) / scale := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      unfold normalizedWeight residue
      ring
    _ = _ := by
      rw [hr]
      unfold positiveWeight residue charge scale
      push_cast
      ring

private theorem normalized_gain :
    (1 : ℝ) / 25000 ≤ ∑ j ∈ offSites,
      (2 * normalizedWeight j - ((j : ℝ) * (j + 1)) * (normalizedWeight j) ^ 2) := by
  have h :
      (∑ j ∈ offSites, (2 * normalizedWeight j -
        ((j : ℝ) * (j + 1)) * (normalizedWeight j) ^ 2)) =
      (gain : ℝ) / (scale : ℝ) ^ 2 := by
    unfold gain
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hS : (scale : ℝ) ≠ 0 := by norm_num [scale]
    unfold normalizedWeight
    field_simp [hS]
  rw [h, gain_eq]
  norm_num [scale]

theorem site26_reflected_threshold_lt_head (s : Finset ℕ) (α : ℕ → ℝ)
    (hs : s ⊆ Finset.Icc 2 65) :
    positiveWeight 26 * (1 + finiteResidueTrialValue s α 26) ^ 2 + 1 / 25000 ≤
      ∑ j ∈ Finset.Icc 1 2000, positiveWeight j * (1 - finiteResidueTrialValue s α j) ^ 2 := by
  have hpos (j : ℕ) (hj : j ∈ offSites) : 0 < j :=
    (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
  have hm := residue_moments_apply_to_trial offSites s 26 normalizedWeight α
    (fun d hd => normalized_moment d (hs hd))
  have hb := finite_reflected_dual_bound offSites 26 normalizedWeight (finiteResidueTrialValue s α)
    (Finset.notMem_erase _ _) hpos hm
  have hI : insert 26 offSites = Finset.Icc 1 2000 :=
    Finset.insert_erase (Finset.mem_Icc.mpr (by decide))
  rw [hI] at hb
  exact (add_le_add (le_refl _) normalized_gain).trans hb

open ResidueCeiling

theorem site26_reflected_threshold_lt_energy (D : ℕ) (a : List ℤ) (hD : 0 < D)
    (hr : a.length ≤ 64) :
    positiveWeight 26 * (1 + (rawValue 0 a 26 : ℝ) / D) ^ 2 + 1 / 25000 ≤
      ‖hilbertOne - trial D a‖ ^ 2 := by
  have hs : listResidueTrialSupport 0 a ⊆ Finset.Icc 2 65 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    apply Finset.mem_Icc.mpr
    omega
  have h := site26_reflected_threshold_lt_head _ (listResidueTrialCoefficient 0 D a) hs
  simp only [finiteResidueTrialValue_listResidueTrialCoefficient,
    listResidueTrialValue_eq_rawValue_div 0 D a _ hD] at h
  exact h.trans (list_trial_head_le_energy _ D a (fun j hj => (Finset.mem_Icc.mp hj).1))

open PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal

theorem no_rank64_reflected_witness_at_26 (D : ℕ) (a : List ℤ) (C : ℚ)
    (hD : 0 < D) (hr : a.length ≤ 64) (hb : ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ)) :
    ¬ reflectedTest D a C 26 := by
  rintro ⟨_, hc⟩
  have h' : (C : ℝ) <
      (((1 / ((26 : ℚ) * (26 + 1))) * (1 + (rawValue 0 a 26 : ℚ) / D) ^ 2 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hc
  push_cast at h'
  have h := (site26_reflected_threshold_lt_energy D a hD hr).trans hb
  unfold positiveWeight at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

#print axioms site26_reflected_threshold_lt_head
#print axioms no_rank64_reflected_witness_at_26

end RiemannResearch.RH.Pareto.ReflectedDual26
