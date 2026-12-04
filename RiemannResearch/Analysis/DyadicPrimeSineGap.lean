import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD

/-! # The prime-only sine kernel at a dyadic zeta gap

Sorting the occurrence labels in (T,2T] counts analytic multiplicities.
Only genuine consecutive pairs enter the empirical mean. Its exact first
moment is the unfolded span divided by the number of pairs. Together with
the dyadic Riemann–von Mangoldt count this controls the kernel error.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicPrimeSineGap
open MontgomeryPrimeTrace MontgomeryLocalMass MontgomeryPositiveGap

/-- The complete ordered multiset of heights in the half-open dyadic window. -/
def ordinateList (T : ℝ) : List ℝ :=
  ((univ : Finset (WindowCopies T (2*T))).toList.map (fun c => c.1.val.im)).mergeSort (· ≤ ·)

@[simp] theorem ordinateList_length (T : ℝ) : (ordinateList T).length = Ncount T (2*T) := by
  simp only [ordinateList, List.length_mergeSort, List.length_map, Finset.length_toList,
    Finset.card_univ]
  exact card_windowCopies T (2*T)

def ordinate (T : ℝ) (j : ℕ) := (ordinateList T).getD j (2*T)

theorem ordinate_bounds_of_valid {T : ℝ} {j : ℕ} (hj : j < Ncount T (2*T)) :
    T < ordinate T j ∧ ordinate T j ≤ 2*T := by
  have hlen : j < (ordinateList T).length := by simpa using hj
  have hmem : ordinate T j ∈ ordinateList T := by
    rw [ordinate, List.getD_eq_get _ _ ⟨j,hlen⟩]
    exact List.get_mem _ _
  unfold ordinateList at hmem
  rw [(List.mergeSort_perm _ _).mem_iff] at hmem
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem
  rw [← hc]
  exact ((zerosIn_finite T (2*T)).mem_toFinset.mp c.1.property).2

theorem ordinate_monotone (T : ℝ) : Monotone (ordinate T) := by
  intro i j hij
  by_cases hj : j < (ordinateList T).length
  · have hi := lt_of_le_of_lt hij hj
    simp only [ordinate]
    rw [List.getD_eq_get _ _ ⟨i,hi⟩, List.getD_eq_get _ _ ⟨j,hj⟩]
    exact (show (ordinateList T).SortedLE from List.sortedLE_mergeSort).monotone_get hij
  · have hjd : ordinate T j = 2*T := List.getD_eq_default _ _ (le_of_not_gt hj)
    rw [hjd]
    by_cases hi : i < (ordinateList T).length
    · exact (ordinate_bounds_of_valid (by simpa using hi)).2
    · rw [ordinate, List.getD_eq_default _ _ (le_of_not_gt hi)]

def pairCount (T : ℝ) := Ncount T (2*T) - 1

def gap (T : ℝ) (j : ℕ) := unfoldingScale T * (ordinate T (j+1) - ordinate T j)

/-- Expectation under the uniform law on admissible starts, with value zero for an empty sum. -/
def gapMean (T : ℝ) (f : ℝ → ℝ) : ℝ := (∑ j ∈ range (pairCount T), f (gap T j)) / pairCount T

theorem gap_nonneg {T : ℝ} (hT : 1 ≤ T) (j : ℕ) : 0 ≤ gap T j :=
  mul_nonneg (div_nonneg (Real.log_nonneg hT) (by positivity))
    (sub_nonneg.mpr (ordinate_monotone T (Nat.le_succ j)))

theorem dyadic_gap_mean_eq_span (T : ℝ) :
    gapMean T id = unfoldingScale T * (ordinate T (pairCount T) - ordinate T 0) / pairCount T := by
  simp only [gapMean, id_eq, gap, ← mul_sum, sum_range_sub]

private theorem eventual_pair_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      0 < pairCount T ∧ c * T * Real.log T ≤ (pairCount T : ℝ) := by
  obtain ⟨a, _, ha, _, hmass⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  refine ⟨a/2, half_pos ha, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop (2/a),
    eventually_ge_atTop (Real.exp 1)] with T hM hT he
  have hlog : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) he
  have hat : 2 ≤ a*T := by linarith [(div_le_iff₀ ha).mp hT]
  have hatL : 2 ≤ a*T*Real.log T :=
    hat.trans (le_mul_of_one_le_right (by linarith) hlog)
  have hmass' : a*T*Real.log T ≤ (Ncount T (2*T) : ℝ) := hM.1
  have hn : 2 ≤ Ncount T (2*T) := by exact_mod_cast hatL.trans hmass'
  constructor
  · unfold pairCount
    omega
  · simp only [pairCount, Nat.cast_sub (by omega : 1 ≤ Ncount T (2*T)), Nat.cast_one]
    linarith

theorem eventually_bounded_dyadic_gap_mean :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, gapMean T id ≤ B := by
  obtain ⟨c, hc, hm⟩ := eventual_pair_mass
  refine ⟨1/(2*Real.pi*c), by positivity, ?_⟩
  filter_upwards [hm, eventually_gt_atTop (1:ℝ)] with T hM hT
  have hpos := hM.1
  have hn : pairCount T < Ncount T (2*T) := by
    unfold pairCount at hpos ⊢
    omega
  have h0 : 0 < Ncount T (2*T) := by omega
  have hspan : ordinate T (pairCount T) - ordinate T 0 ≤ T := by
    linarith [(ordinate_bounds_of_valid hn).2, (ordinate_bounds_of_valid h0).1]
  have hscale : 0 ≤ unfoldingScale T := div_nonneg (Real.log_pos hT).le (by positivity)
  rw [dyadic_gap_mean_eq_span, div_le_iff₀ (by exact_mod_cast hM.1 : 0 < (pairCount T : ℝ))]
  calc
    _ ≤ unfoldingScale T * T := mul_le_mul_of_nonneg_left hspan hscale
    _ = (1/(2*Real.pi*c)) * (c*T*Real.log T) := by
      unfold unfoldingScale
      field_simp [Real.pi_ne_zero, hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hM.2 (by positivity)

/-- Mean absolute approximation at a genuine, uniformly sampled dyadic gap. -/
def meanKernelError (T : ℝ) := gapMean T fun h =>
  ‖primeOnlyKernel T h - (Real.sinc (Real.pi*h) : ℂ)‖

theorem dyadic_primeOnly_mean_error_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, meanKernelError T ≤ A / Real.log T := by
  obtain ⟨C,hC,he⟩ := exists_primeOnlyKernel_sine_bound
  obtain ⟨B,hB,hmean⟩ := eventually_bounded_dyadic_gap_mean
  obtain ⟨_,_,hcounts⟩ := eventual_pair_mass
  refine ⟨C*(1+B), by positivity, ?_⟩
  filter_upwards [hmean,hcounts,eventually_gt_atTop (1:ℝ)] with T hm hc hT
  have hn : (pairCount T : ℝ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hL := Real.log_pos hT
  calc
    meanKernelError T ≤ (∑ j ∈ range (pairCount T),
        C*(1+gap T j)/Real.log T) / pairCount T := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j _
      simpa [abs_of_nonneg (gap_nonneg hT.le j)] using he T hT (gap T j)
    _ = C*(1+gapMean T id)/Real.log T := by
      simp only [← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        mul_one, gapMean, id_eq]
      field_simp [hn, hL.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) hL.le

theorem dyadic_primeOnly_mean_error_tendsto : Tendsto meanKernelError atTop (𝓝 0) := by
  obtain ⟨A, _, hA⟩ := dyadic_primeOnly_mean_error_rate
  apply squeeze_zero' _ hA (Real.tendsto_log_atTop.const_div_atTop A)
  exact Eventually.of_forall fun T =>
    div_nonneg (sum_nonneg fun j _ => norm_nonneg _) (Nat.cast_nonneg _)

#print axioms dyadic_gap_mean_eq_span
#print axioms dyadic_primeOnly_mean_error_rate

end RiemannResearch.Analysis.DyadicPrimeSineGap
