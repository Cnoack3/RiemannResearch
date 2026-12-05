import RiemannResearch.Analysis.ArithmeticSignedRowTable

/-! A single rational offset shrinks with the table level. Fixing one
column before taking the limit suffices even if a dyadic endpoint is
itself a zero ordinate. This module concerns exact residuals. -/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate PrimeCountingWindow

def ShiftedRowTable (K : ℕ) (η : ℚ) : Prop :=
  0 < η ∧ (η : ℝ) < 1/(K:ℝ) ∧ ∀ k : Fin (K+1),
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ (2:ℝ)^k.val+η) ∧
    ∀ j : Fin (2^K), signedRowResidual ((2:ℝ)^k.val+η) (2^K) j < 1

private theorem shift_residual {a b : ℝ} (hb : ActualZeroOrdinate.cutoff a =
    ActualZeroOrdinate.cutoff b) (n : ℕ) (j : Fin n) :
    signedRowResidual a n j = signedRowResidual b n j := by
  simp only [signedRowResidual_eq, reflectedPrimeRowTrace, ActualZeroOrdinate.realSum,
    ActualZeroOrdinate.count_eq_sum, hb]

private theorem cofinal_gap {H b : ℝ} (h : H < b) :
    ∀ᶠ K : ℕ in atTop, 1/(K:ℝ) < b-H :=
  (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (sub_pos.mpr h)

theorem all_shifted_tables_of_RH (hrh : RiemannHypothesis) {K : ℕ} (hK : 1 ≤ K) :
    ∃ η : ℚ, ShiftedRowTable K η := by
  let t (a : ℕ) : ℚ := 1/((a:ℚ)+1)
  have hlim : Tendsto (fun a => (t a : ℝ)) atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hpos (a : ℕ) : 0 < t a := by dsimp [t]; positivity
  have ha (k : Fin (K+1)) : ∀ᶠ a : ℕ in atTop,
      ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ (2:ℝ)^k.val+t a := by
    let H := (2:ℝ)^k.val
    obtain ⟨b,hb,hh⟩ := PrimeCountingWindow.exists_right_gap H
    filter_upwards [hlim.eventually_lt_const (sub_pos.mpr hb)] with a hsmall
    have hpos' : 0 < (t a : ℝ) := by exact_mod_cast hpos a
    have hab : H + t a ∈ Set.Ioo H b := ⟨by linarith, by linarith⟩
    exact (hh _ hab).2 (add_pos (pow_pos (by norm_num) _) hpos')
  have hl := hlim.eventually_lt_const (show 0 < 1/(K:ℝ) by
    have : 0 < K := by omega
    positivity)
  obtain ⟨a,hsize,hreg⟩ := (hl.and (eventually_all.mpr ha)).exists
  refine ⟨t a,hpos a,hsize,fun k => ⟨hreg k,fun j => ?_⟩⟩
  exact (signedRowResidual_nonpos_of_RH hrh _ _ j).trans_lt zero_lt_one

/-- Passing exact tables at cofinally many levels with 0<η<1/K forces RH.
There is no assumption that the gaps after different dyadic heights are uniform. -/
theorem cofinal_shifted_tables_iff_RH :
    (∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ ∃ η : ℚ, ShiftedRowTable K η) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply RH_of_critical_dyadic_row_heights
    intro k
    let H := (2:ℝ)^k
    obtain ⟨b,hb,hgap⟩ := PrimeCountingWindow.exists_right_gap H
    obtain ⟨A,hA⟩ := eventually_atTop.mp (cofinal_gap hb)
    apply (fixedReflectedRowTraceBound_iff_critical H).mp
    refine ⟨1+(Ncount 0 H:ℝ),?_⟩
    intro N
    obtain ⟨K,hK,η,hη,hsize,htab⟩ := h (max (max k N) A)
    have hk : k ≤ K := (le_max_left k N).trans ((le_max_left _ _).trans hK)
    have hN : N ≤ K := (le_max_right k N).trans ((le_max_left _ _).trans hK)
    have ha : A ≤ K := (le_max_right _ _).trans hK
    have hpos : 0 < (η:ℝ) := by exact_mod_cast hη
    have hab : H+(η:ℝ) ∈ Set.Ioo H b := ⟨by linarith, by linarith [hA K ha]⟩
    refine ⟨2^K,hN.trans (rowLevel_lt_two_pow K).le,fun j => ?_⟩
    have hu : signedRowResidual (H+η) (2^K) j < 1 := (htab ⟨k,by omega⟩).2 j
    rw [shift_residual (hgap _ hab).1, signedRowResidual_eq] at hu
    linarith
  · intro hrh L
    exact ⟨max L 1,le_max_left _ _,all_shifted_tables_of_RH hrh (le_max_right _ _)⟩

#print axioms cofinal_shifted_tables_iff_RH
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
