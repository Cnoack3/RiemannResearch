import RiemannResearch.Analysis.ZetaFockScaling
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.ParetoGramTransport
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity

/-!
# A cumulative simplicity criterion from off-diagonal coherent energy

Each ordered label pair contributes separately. An exact collision costs
at least two in the energy, at every positive displacement. The resulting
criterion leaves the strict inequality at unbounded cutoffs open.
-/
noncomputable section
open Filter Topology Zeta23
namespace RiemannResearch.Analysis.ZetaFockScaling
open ActualZeroOrdinate RiemannResearch.RH.Pareto.GramTransport

def overlap (t d : ℝ) : ℂ :=
  riemannZeta (1 + (t : ℂ) + (d : ℂ) * Complex.I) / riemannZeta (1 + (t : ℂ))

theorem overlap_scaled (t u : ℝ) : overlap t (t * u) = entry t u := by
  unfold overlap entry z
  push_cast
  congr 2
  ring

theorem overlap_zero {t : ℝ} (ht : 0 < t) : overlap t 0 = 1 := by
  simp only [overlap, Complex.ofReal_zero, zero_mul, add_zero]
  exact div_self (riemannZeta_ne_zero_of_one_lt_re (by simpa using ht))

theorem overlap_limit {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun t => overlap t d) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.ofReal
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hr : Tendsto (fun t : ℝ => (t : ℂ) * riemannZeta (1 + (t : ℂ))) (𝓝[>] 0)
      (𝓝 1) := by
    simpa [z] using residue hid hp
      (tendsto_const_nhds (x := (0 : ℝ)))
  have hn : 1 + (d : ℂ) * Complex.I ≠ 1 := by
    simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero
  have hs : Tendsto (fun t : ℝ => 1 + (t : ℂ) + (d : ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (1 + (d : ℂ) * Complex.I)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add ht).add
      (tendsto_const_nhds (x := (d : ℂ) * Complex.I))
  have hh := (ht.mul ((differentiableAt_riemannZeta hn).continuousAt.tendsto.comp hs)).div
    hr one_ne_zero
  rw [zero_mul, zero_div] at hh
  apply hh.congr'
  filter_upwards [hp] with t h
  simp only [Pi.div_apply, Function.comp_apply, overlap]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr h.ne')]

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖overlap t (x p.2 - x p.1)‖ ^ 2

theorem tie_energy (x : ι → ℝ) {t : ℝ} (ht : 0 < t)
    {i j : ι} (hne : i ≠ j) (he : x i = x j) : 2 ≤ energy x t := by
  classical
  have hs : ({(i,j), (j,i)} : Finset (ι × ι)) ⊆ (Finset.univ : Finset ι).offDiag := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Finset.mem_offDiag, hne, Ne.symm hne]
  unfold energy
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  have hij : (i,j) ≠ (j,i) := by simp [hne]
  rw [Finset.sum_pair hij]
  norm_num [he, overlap_zero ht]

theorem energy_test (x : ι → ℝ) :
    (∃ t : ℝ, 0 < t ∧ energy x t < 2) ↔ Function.Injective x := by
  constructor
  · rintro ⟨t, ht, h⟩ i j he
    exact Classical.byContradiction fun hne => h.not_ge (tie_energy x ht hne he)
  · intro hi
    have h : Tendsto (energy x) (𝓝[>] 0) (𝓝 0) := by
      unfold energy
      have hh := tendsto_finsetSum (Finset.univ : Finset ι).offDiag
        (f := fun p (t : ℝ) => ‖overlap t (x p.2 - x p.1)‖ ^ 2)
        (a := fun _ => (0 : ℝ)) (x := 𝓝[>] 0)
        (fun p hp => by
          have hd := (Finset.mem_offDiag.mp hp).2.2
          simpa using (overlap_limit (sub_ne_zero.mpr (hi.ne hd.symm))).norm.pow 2)
      simpa using hh
    exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)))).exists

theorem simple_iff_energy (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∃ᶠ T : ℝ in atTop, ∃ t : ℝ, 0 < t ∧ energy (copyOrdinate T) t < 2 := by
  rw [← cofinal_unique_iff_simple rh]
  apply frequently_congr
  filter_upwards with T
  rw [unique_iff rh, energy_test, copyOrdinate_injective_iff]
  exact ⟨fun h ρ hρ => ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, h ρ hρ⟩,
    fun h ρ hρ => (h ρ hρ).2⟩

end RiemannResearch.Analysis.ZetaFockScaling
