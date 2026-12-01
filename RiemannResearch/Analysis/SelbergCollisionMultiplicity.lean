import RiemannResearch.Analysis.PrimeWindowCollisionStrip

/-!
# Same-height multiplicity moments from translated Selberg windows

For a given occurrence, all the other labels tied with it are visible whenever
its own pulse is one. Integration over a supported window of length h costs
exactly h per label. This gives the needed second moment of tied neighbors
directly from the single unshifted Selberg fourth moment at one mean spacing.
See Goldston, *Notes on pair correlation of zeros and prime numbers*, Theorem 8
(10.5) for the analytic premise.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open MontgomeryPositiveGap MicroscopicRankCover OrdinateCollisionCertificate

private theorem windowPulse_nonnegative (T h y t : ℝ) :
    0 ≤ windowPulse T h y t := by
  by_cases ht : t ∈ Ioc (max 0 (y-h)) (min T y) <;> simp [windowPulse,pulse,ht]

private theorem tiedNeighbors_le_active_window (T h t : ℝ) (i : Copies T)
    (hi : t ∈ Ioc (max 0 (copyOrdinate T i-h)) (min T (copyOrdinate T i))) :
    (tiedNeighbors T i : ℝ) ≤ actualWindowCount T h t := by
  classical
  simp only [tiedNeighbors, Nat.cast_sum, actualWindowCount, windowCount]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j
  · have hj : t ∈ Ioc (max 0 (copyOrdinate T j - h)) (min T (copyOrdinate T j)) := by
      rw [← he.2]
      exact hi
    simp only [if_pos he, Nat.cast_one]
    change 1 ≤ (Ioc (max 0 (copyOrdinate T j - h)) (min T (copyOrdinate T j))).indicator
      (fun _ => (1 : ℝ)) t
    rw [Set.indicator_of_mem hj]
  · simpa [he] using windowPulse_nonnegative T h j.1.1.im t

/-- Exact finite bookkeeping for the moment of the tied neighbors of each label. -/
theorem integral_pulse_mul_tiedNeighbors (T h : ℝ) (k : ℕ) (hh : 0 ≤ h)
    (hlow : ∀ i : Copies T, h ≤ i.1.1.im) :
    (∫ t : ℝ, ∑ i : Copies T, windowPulse T h (copyOrdinate T i) t *
      (tiedNeighbors T i : ℝ)^k) = h * ∑ i : Copies T, (tiedNeighbors T i : ℝ)^k := by
  classical
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (windowPulse_integrable T h (copyOrdinate T i)).mul_const _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hy : copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2.2
  have hl : h ≤ copyOrdinate T i := hlow i
  simp only [integral_mul_const, windowPulse, integral_pulse, min_eq_right hy,
    max_eq_right (sub_nonneg.mpr hl)]
  simp [sub_sub_cancel, max_eq_left hh]

/-- The integrated (k+1)st local count moment controls the kth moment of other
same-height labels, retaining their actual analytic multiplicities. -/
theorem tiedNeighbors_moment_le_window (T h : ℝ) (k : ℕ) (hh : 0 ≤ h)
    (hlow : ∀ i : Copies T, h ≤ i.1.1.im)
    (hint : Integrable (fun t : ℝ => actualWindowCount T h t^(k+1))) :
    h * (∑ i : Copies T, (tiedNeighbors T i : ℝ)^k) ≤
      ∫ t : ℝ, actualWindowCount T h t^(k+1) := by
  classical
  rw [← integral_pulse_mul_tiedNeighbors T h k hh hlow]
  apply integral_mono (integrable_finsetSum _ (fun i _ =>
    (windowPulse_integrable T h (copyOrdinate T i)).mul_const _)) hint
  intro t
  calc
    (∑ i : Copies T, windowPulse T h (copyOrdinate T i) t * (tiedNeighbors T i : ℝ)^k) ≤
        ∑ i : Copies T, windowPulse T h (copyOrdinate T i) t * actualWindowCount T h t^k := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : t ∈ Ioc (max 0 (copyOrdinate T i-h)) (min T (copyOrdinate T i))
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (tiedNeighbors_le_active_window T h t i hi) k)
          (windowPulse_nonnegative _ _ _ _)
      · simp [windowPulse,pulse,hi]
    _ = _ := by
      rw [← Finset.sum_mul]
      change actualWindowCount T h t * actualWindowCount T h t ^ k =
        actualWindowCount T h t ^ (k+1)
      rw [pow_succ, mul_comm]

private theorem actual_count_cube_le_fourth (T h t : ℝ) :
    actualWindowCount T h t ^ 3 ≤ actualWindowCount T h t ^ 4 := by
  rw [ZeroDPPCorrelation.actualWindowCount_eq_card]
  let n := ZeroDPPCorrelation.translatedWindowCard T h t
  change (n : ℝ)^3 ≤ (n : ℝ)^4
  by_cases hz : n = 0
  · simp [hz]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact pow_le_pow_right₀ hn (by norm_num)

/-- At one mean spacing, the single unshifted fourth moment controls the
second moment of tied neighbors averaged over all actual occurrences. -/
theorem eventually_tiedNeighbors_second_of_selberg (hs : UnshiftedSelbergFourthMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (tiedNeighbors T i : ℝ)^2) / (Ncount 0 T : ℝ) ≤ C := by
  obtain ⟨A,hA,_,hbase⟩ := exists_empty_lower_landau_cutoff
  obtain ⟨C,hC,hbound⟩ := boundedRankWindowMoment_of_unshifted_fourth (r := 1) zero_le_one hs
  refine ⟨8*C, by positivity, ?_⟩
  filter_upwards [hbound,eventually_count_ge_log,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi/A)] with T hw hN hT hlog
  let h := 1 / (Real.log T / (2*Real.pi))
  have hl := Real.log_pos hT
  have hT0 := zero_lt_one.trans hT
  have hh : 0 < h := by dsimp [h]; positivity
  have he : h = 2*Real.pi/Real.log T := by dsimp [h]; field_simp
  have hA' : h ≤ A := by
    rw [he, div_le_iff₀ hl]
    exact ((div_le_iff₀ hA).mp hlog).trans_eq (mul_comm _ _)
  have hn : 0 < (Ncount 0 T : ℝ) := (mul_pos (mul_pos (by positivity) hT0) hl).trans_le hN
  have h3 := tiedNeighbors_moment_le_window T h 2 hh.le (width_below_copies hbase hA')
    (actual_cube_integrable T h)
  have h34 := integral_mono (actual_cube_integrable T h)
    (actual_window_pow_add_two_integrable T h 2)
    (actual_count_cube_le_fourth T h)
  change (∫ t : ℝ, actualWindowCount T h t ^ 4)/T ≤ C at hw
  have hTN : T ≤ 8*h*(Ncount 0 T : ℝ) := by
    have hid : 8*h*((1/(16*Real.pi))*T*Real.log T) = T := by
      rw [he]
      field_simp [hl.ne',Real.pi_ne_zero]
      ring
    calc
      T = _ := hid.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  apply (div_le_iff₀ hn).mpr
  refine le_of_mul_le_mul_left ?_ hh
  calc
    _ ≤ _ := h3.trans h34
    _ ≤ C*T := (div_le_iff₀ hT0).mp hw
    _ ≤ C*(8*h*(Ncount 0 T : ℝ)) := mul_le_mul_of_nonneg_left hTN hC
    _ = _ := by ring

/-- The repeated-label criterion needs only Selberg's unshifted fourth moment;
it no longer requires the full Fujii row-moment family. -/
theorem collision_density_iff_repeatedLabelFraction_of_selberg (hs : UnshiftedSelbergFourthMoment) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ Tendsto repeatedLabelFraction atTop (𝓝 0) := by
  apply collision_density_iff_repeatedLabelFraction_of_bound
  obtain ⟨C,hC,hb⟩ := eventually_tiedNeighbors_second_of_selberg hs
  refine ⟨C,hC,hb.mono fun T ht => (excess_sq_le_repeatedFraction_mul_tieMoment T).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ht (repeatedLabelFraction_nonneg T)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_density_iff_repeatedLabelFraction_of_selberg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_iff_repeatedLabelFraction_of_selberg

end RiemannResearch.Analysis.PrimeCountingWindow
