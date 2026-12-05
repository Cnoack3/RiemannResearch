import RiemannResearch.Analysis.SimultaneousPrimeRows
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-!
# Intervals of prime rows aligned with a finite prefix

For each backward shift t chosen by compactness, take the rows at the
two fractions exp(−t−ε/2) and exp(−t) of the array. The indexed prime
theorem gives the two endpoint logarithms, and monotonicity controls all
cells between them. The interval has length at least a fixed positive
fraction of n after rounding. The fraction and the logarithmic offset
may depend on the finite prefix. There is no uniformity in its height.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus

private theorem rowStart_mono (m : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    logCell m j 0 ≤ logCell m k 0 := by
  exact logCell_mono_index (Nat.add_le_add_right (Nat.mul_le_mul_right _ hjk) _)

private def intervalFraction (t ε : ℝ) : ℝ :=
  Real.exp (-t) * (1 - Real.exp (-(ε/2))) / 2

private theorem intervalFraction_pos (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < intervalFraction t ε := by
  have hs : Real.exp (-(ε/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < 1 - Real.exp (-(ε/2)) := sub_pos.mpr hs
  unfold intervalFraction
  positivity

private theorem intervalFraction_anti {t T ε : ℝ} (ht : t ≤ T) (he : 0 < ε) :
    intervalFraction T ε ≤ intervalFraction t ε := by
  have hs : Real.exp (-(ε/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold intervalFraction
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht)) (sub_nonneg.mpr hs.le))
    (by norm_num)

private theorem shifted_interval {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ l u : Fin n,
      intervalFraction t ε * (n : ℝ) ≤ (u.val : ℝ) - (l.val : ℝ) ∧
      ∀ j : Fin n, l ≤ j → j ≤ u → ∀ r < 3*n^3,
        |logCell (n^3) j r - (logCell (n^3) n 0 - t)| ≤ ε := by
  let a := Real.exp (-t + -(ε/2))
  let b := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hd := intervalFraction_pos t he
  have hw : b - a = 2 * intervalFraction t ε := by
    unfold a b intervalFraction
    rw [Real.exp_add]
    ring
  have hlo := row_log_shift a ha 0
  have hhi := row_log_shift b hb 1
  rw [show Real.log a = -t + -(ε/2) from Real.log_exp _] at hlo
  rw [show Real.log b = -t from Real.log_exp _] at hhi
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlo.eventually (eventually_gt_nhds (show -t - ε < -t + -(ε/2) by linarith)),
    hhi.eventually (eventually_lt_nhds (show -t < -t + ε by linarith)),
    hnat.eventually_gt_atTop (1 / intervalFraction t ε), eventually_gt_atTop (0 : ℕ)]
    with n hlo' hhi' hlarge hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let l := ⌊a * (n : ℝ)⌋₊
  let u := ⌊b * (n : ℝ)⌋₊
  have hl : l < n := (Nat.floor_lt (mul_nonneg ha.le hn'.le)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right ha1 hn')
  have hu : u < n := (Nat.floor_lt (mul_nonneg hb.le hn'.le)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hb1 hn')
  refine ⟨⟨l,hl⟩,⟨u,hu⟩,?_,?_⟩
  · change intervalFraction t ε * (n : ℝ) ≤ (u : ℝ) - (l : ℝ)
    have hl' : (l : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (mul_nonneg ha.le hn'.le)
    have hu' : b * (n : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hw' : (b-a) * (n : ℝ) = (2 * intervalFraction t ε) * (n : ℝ) := by rw [hw]
    have hbig := (div_lt_iff₀ hd).mp hlarge
    nlinarith only [hl',hu',hw',hbig]
  intro j hjl hju r hr
  change l ≤ j.val at hjl
  change j.val ≤ u at hju
  change -t - ε < logCell (n^3) l 0 - logCell (n^3) n 0 at hlo'
  change logCell (n^3) (u+1) 0 - logCell (n^3) n 0 < -t + ε at hhi'
  obtain ⟨h₁,h₂⟩ := logCell_interval (n^3) j.val r hr
  have h₃ := rowStart_mono (n^3) hjl
  have h₄ := rowStart_mono (n^3) (Nat.add_le_add_right hju 1)
  rw [abs_le]
  constructor <;> linarith only [hlo',hhi',h₁,h₂,h₃,h₄]

/-- A whole interval of rows, with specified endpoint separation and
logarithmic offset, aligns positively at every occurrence in the prefix. -/
def AlignedPrimeRowInterval (H δ C : ℝ) (n : ℕ) : Prop :=
  ∃ l u : Fin n, δ * (n : ℝ) ≤ (u.val : ℝ) - (l.val : ℝ) ∧
    ∀ j : Fin n, l ≤ j → j ≤ u → ∀ r < 3*n^3,
      lastLog n - C ≤ logCell (n^3) j r ∧
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (1/2 : ℝ) ≤ Real.cos (ρ.im * logCell (n^3) j r)

/-- All sufficiently large arrays contain a contiguous interval of
aligned rows of length at least δ times the total row count. -/
theorem positiveIntervalAlignedPrimeRows (H : ℝ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, AlignedPrimeRowInterval H δ C n := by
  classical
  obtain ⟨S,hpos,hS⟩ := finite_prefix_shifts H
  let ε := (1/6 : ℝ) / (|H|+1)
  let T := ∑ s ∈ S, s
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨intervalFraction T ε,intervalFraction_pos T he,T+ε,?_⟩
  have hrows : ∀ᶠ n : ℕ in atTop, ∀ t ∈ S, ∃ l u : Fin n,
      intervalFraction t ε * (n : ℝ) ≤ (u.val : ℝ) - (l.val : ℝ) ∧
      ∀ j : Fin n, l ≤ j → j ≤ u → ∀ r < 3*n^3,
        |logCell (n^3) j r - (logCell (n^3) n 0 - t)| ≤ ε :=
    (eventually_all_finset S).mpr (fun t ht => shifted_interval (hpos t ht) he)
  filter_upwards [hrows,reflectedTopLog_tendsto_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hr htop hn
  obtain ⟨t,ht,ha⟩ := hS _ htop
  obtain ⟨l,u,hw,hj⟩ := hr t ht
  have ht' : t ≤ T :=
    Finset.single_le_sum (f := fun s : ℝ => s) (fun s hs => (hpos s hs).le) ht
  refine ⟨l,u,(mul_le_mul_of_nonneg_right (intervalFraction_anti ht' he)
    (Nat.cast_nonneg n)).trans hw,?_⟩
  intro j hl hu r h
  refine ⟨?_,prefix_cos_lower (hj j hl hu r h) ha⟩
  linarith only [(abs_le.mp (hj j hl hu r h)).1,ht',lastLog_le_omitted hn]

#print axioms positiveIntervalAlignedPrimeRows

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
