/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellPassage
import RiemannResearch.Analysis.SparsePrimeCellTail
import RiemannResearch.Analysis.PrimePassageColumnSensitivity

/-! # Weak limits after the four actual prime-cell replacements

Only four rows change, in one mesh cell per row. The resulting supremum
norm estimate holds simultaneously at every endpoint in a compact set.
The weak-law statements display the underlying law and Selberg density
inputs separately.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualInfinitePrimeTorus ActualZeroOrdinate

private def originalData (v : View) (order : RowOrder) (d γ : ℝ) {n : ℕ} (m : ℕ)
    (i : Fin n) (r : ℕ) : ℝ :=
  reward v d γ (logCell m (order.index i) r)

private theorem endpointField_original (K : Set (ℝ × ℝ)) (v : View) (order : RowOrder)
    (T : ℝ) (ρ : ℂ) : Cells.endpointField K (mesh T)
      (@originalData v order (ρ.re-1/2) ρ.im (rows T) (mesh T)) = observation K v order T ρ := by
  ext z
  rfl

private theorem abs_reward_le (v : View) (d γ : ℝ) {L H : ℝ} (hL : 0 ≤ L) (hH : L ≤ H) :
    |reward v d γ L| ≤ 2 * Real.exp (|d| * H) := by
  have hd : |d*L| ≤ |d| * H := by rw [abs_mul, abs_of_nonneg hL]; gcongr
  have hp := Real.exp_le_exp.mpr ((le_abs_self _).trans hd)
  have hm := Real.exp_le_exp.mpr ((neg_le_abs _).trans hd)
  have hA : |v.amplitude (d*L)| ≤ Real.exp (|d| * H) := by
    cases v with
    | orbit => simpa [View.amplitude] using Real.one_le_exp (mul_nonneg (abs_nonneg d) (hL.trans hH))
    | ingham => simpa [View.amplitude, abs_of_pos (Real.exp_pos _)] using hp
    | pareto =>
      rw [View.amplitude, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      linarith
  have hc : |Real.sqrt 2 * Real.cos (γ*L)| ≤ 2 := by
    simpa [reward, View.amplitude] using orbit_reward_abs_le d γ L
  unfold reward
  rw [abs_mul, mul_comm 2]
  exact mul_le_mul hA hc (abs_nonneg _) (Real.exp_pos _).le

private theorem modifiedRowCount_le (n : ℕ) (order : RowOrder) :
    (Finset.univ.filter (fun i : Fin n => (order.index i).val < 4)).card ≤ 4 := by
  have hinj : Function.Injective (@RowOrder.index n order) := by
    intro i j hij
    have hi (k : Fin n) : order.index (order.index k) = k := by
      cases order <;> simp [RowOrder.index]
    simpa only [hi] using congrArg (@RowOrder.index n order) hij
  calc
    _ ≤ (Finset.range 4).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin n => (order.index i).val)
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij
        exact hinj (Fin.ext hij)
    _ = 4 := Finset.card_range _

private theorem column_in_range {m : ℕ} (hm : 0 < m) :
    centralColumn m ∈ Finset.range (3*m) := by
  apply Finset.mem_range.mpr
  have h := Nat.div_lt_self hm (by decide : 1 < 2)
  unfold centralColumn
  omega

/-- The sum counts at most four changed entries. Each new and old reward is
bounded before taking their difference. This applies to either row order. -/
theorem data_difference_sum_le (v : View) (order : RowOrder) {n m : ℕ}
    (hm : 0 < m) (T d γ H : ℝ)
    (hsp : ∀ j : Fin 4, 0 ≤ spikeLog T j ∧ spikeLog T j ≤ H)
    (hold : ∀ j : Fin n, ∀ r < 3*m, logCell m j r ≤ H) :
    (∑ i : Fin n, ∑ r ∈ Finset.range (3*m),
      |data v order T d γ m i r - originalData v order d γ m i r|)
        ≤ 16 * Real.exp (|d| * H) := by
  classical
  let B := 4 * Real.exp (|d| * H)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmem := column_in_range hm
  calc
    _ ≤ ∑ i : Fin n, if (order.index i).val < 4 then B else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (order.index i).val < 4
      · rw [if_pos hi, Finset.sum_eq_single (centralColumn m)]
        · have he : (order.index i).val < 4 ∧ centralColumn m = centralColumn m := ⟨hi, rfl⟩
          rw [data, originalData, replacedLog, if_pos he]
          let j : Fin 4 := ⟨(order.index i).val, hi⟩
          have hs := abs_reward_le v d γ (hsp j).1 (hsp j).2
          change |reward v d γ (spikeLog T (order.index i).val)| ≤ 2 * Real.exp (|d| * H) at hs
          have hlog : 0 ≤ logCell m (order.index i) (centralColumn m) := Real.log_nonneg
            (by exact_mod_cast (orderedPrime ((order.index i).val*(3*m) + centralColumn m)).property.one_le)
          have ho := abs_reward_le v d γ hlog (hold _ _ (Finset.mem_range.mp hmem))
          exact (abs_sub _ _).trans (by dsimp [B]; linarith only [hs, ho])
        · intro r hr hrc
          simp [data, originalData, replacedLog, hrc]
        · exact fun h => False.elim (h hmem)
      · simp [data, originalData, replacedLog, hi]
    _ = ((Finset.univ.filter fun i : Fin n => (order.index i).val < 4).card : ℝ) * B := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (4:ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast modifiedRowCount_le n order) hB
    _ = _ := by dsimp [B]; ring

/-- The height envelope in the written argument is exactly four times the
spike scale plus a deterministic error that tends to zero. -/
theorem eventually_modifiedObservation_dist_le_four (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (v : View),
      dist (modifiedObservation K v order T ρ) (observation K v order T ρ) ≤
        (rows T : ℝ) ^ (1/6 : ℝ) *
          (16 * Real.exp (|ρ.re-1/2| * (4*spikeScale T + spikeRoundoff T)) /
            Real.sqrt (mesh T : ℝ)) := by
  filter_upwards [eventually_dimension_le_spikeScale,
    (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 1,
    spikeScale_tendsto.eventually_ge_atTop 0] with T hdim hn hS ρ v
  have hn' : 0 < rows T := hn
  have hm : 0 < mesh T := pow_pos hn' _
  have h := Cells.endpointField_dist_le K hn' (mesh T)
    (@data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T))
    (@originalData v order (ρ.re-1/2) ρ.im (rows T) (mesh T))
  rw [endpointField_original] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply data_difference_sum_le v order hm T (ρ.re-1/2) ρ.im (4*spikeScale T + spikeRoundoff T)
  · intro j
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hS).trans (le_spikeLog T j),
      spikeLog_le_four_mul_add_roundoff T hS j⟩
  · intro j r hr
    exact (logCell_le_dimension j hr).trans (hdim.trans (by linarith [spikeRoundoff_nonneg T]))

/-- In the cubic mesh the edge factor times one cell increment is exactly
the power `n^(-4/3)`. -/
theorem cubic_column_weight {T : ℝ} (hn : 0 < rows T) (B : ℝ) :
    (rows T : ℝ) ^ (1/6 : ℝ) * (B / Real.sqrt (mesh T : ℝ)) =
      (rows T : ℝ) ^ (-(4/3) : ℝ) * B := by
  have hn0 : 0 < (rows T : ℝ) := Nat.cast_pos.mpr hn
  have hm : Real.sqrt (mesh T : ℝ) = (rows T : ℝ) ^ (3/2 : ℝ) := by
    rw [mesh, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (rows T : ℝ) 3,
      ← Real.rpow_mul hn0.le]
    norm_num
  rw [hm, show (-(4/3) : ℝ) = 1/6 - 3/2 by norm_num, Real.rpow_sub hn0]
  ring

/-- For all three actual fields the column is charged just once. The constant
4 is independent of the compact set, endpoints, order, occurrence and view.
The roundoff in the common logarithmic envelope tends to zero. -/
theorem eventually_modifiedObservation_column_bound (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (v : View),
      dist (modifiedObservation K v order T ρ) (observation K v order T ρ) ≤
        4 * (rows T : ℝ) ^ (-(4/3) : ℝ) *
          Real.exp ((4*spikeScale T + spikeRoundoff T) * |ρ.re-1/2|) := by
  filter_upwards [eventually_dimension_le_spikeScale,
    (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 1,
    spikeScale_tendsto.eventually_ge_atTop 0] with T hdim hn hs ρ v
  have hn' : 0 < rows T := hn
  have hm : 0 < mesh T := pow_pos hn' _
  let m := mesh T
  let r := centralColumn m
  let H := 4*spikeScale T + spikeRoundoff T
  let d := ρ.re-1/2
  let X := @data v order T d ρ.im (rows T) m
  let Y := @originalData v order d ρ.im (rows T) m
  have hr : r < 3*m := Finset.mem_range.mp (column_in_range hm)
  have hcol (i : Fin (rows T)) (k : ℕ) (_ : k < 3*m) (hk : k ≠ r) : X i k = Y i k := by
    simp only [X,Y,data,originalData,replacedLog,if_neg (show ¬ ((order.index i).val < 4 ∧
      k = centralColumn m) from fun h => hk h.2)]
  have hb (i : Fin (rows T)) : |X i r - Y i r| ≤ 4 * Real.exp (|d| * H) := by
    by_cases hi : (order.index i).val < 4
    · let j : Fin 4 := ⟨(order.index i).val,hi⟩
      have hnew := abs_reward_le v d ρ.im
        ((mul_nonneg (Nat.cast_nonneg _) hs).trans (le_spikeLog T j))
        (spikeLog_le_four_mul_add_roundoff T hs j)
      have hlog : 0 ≤ logCell m (order.index i) r := Real.log_nonneg
        (by exact_mod_cast (orderedPrime ((order.index i).val*(3*m)+r)).property.one_le)
      have hold := abs_reward_le v d ρ.im hlog
        ((logCell_le_dimension (order.index i) hr).trans
          (hdim.trans (show spikeScale T ≤ H by dsimp [H]; linarith [spikeRoundoff_nonneg T])))
      change |reward v d ρ.im (spikeLog T (order.index i).val)| ≤ 2 * Real.exp (|d| * H) at hnew
      change |reward v d ρ.im (logCell m (order.index i) r)| ≤ 2 * Real.exp (|d| * H) at hold
      have he : (order.index i).val < 4 ∧ r = centralColumn m := ⟨hi,rfl⟩
      simp only [X,Y,data,originalData,replacedLog,if_pos he]
      exact (abs_sub _ _).trans (by linarith only [hnew,hold])
    · simp [X,Y,data,originalData,replacedLog,hi] <;> positivity
  have hc := Cells.endpointField_column_dist_le K hn' m r hr X Y hcol (by positivity) hb
  change dist (modifiedObservation K v order T ρ)
    (Cells.endpointField K (mesh T) (@originalData v order d ρ.im (rows T) (mesh T))) ≤ _ at hc
  rw [endpointField_original, cubic_column_weight hn'] at hc
  calc
    _ ≤ _ := hc
    _ = _ := by dsimp [d,H]; rw [mul_comm |ρ.re-1/2| _]; ring

/-- Deterministic compact-uniform sensitivity for all marks and all views. -/
theorem eventually_modifiedObservation_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (v : View),
      dist (modifiedObservation K v order T ρ) (observation K v order T ρ) ≤
        (rows T : ℝ) ^ (1/6 : ℝ) *
          (16 * Real.exp (|ρ.re-1/2| * (5*spikeScale T)) / Real.sqrt (mesh T : ℝ)) := by
  filter_upwards [eventually_spikeLog_le, eventually_dimension_le_spikeScale,
    (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 1,
    spikeScale_tendsto.eventually_ge_atTop 0] with T hsp hdim hn hS ρ v
  have hn' : 0 < rows T := hn
  have hm : 0 < mesh T := pow_pos hn' _
  have h := Cells.endpointField_dist_le K hn' (mesh T)
    (@data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T))
    (@originalData v order (ρ.re-1/2) ρ.im (rows T) (mesh T))
  rw [endpointField_original] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply data_difference_sum_le v order hm T (ρ.re-1/2) ρ.im (5*spikeScale T)
  · intro j
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hS).trans (le_spikeLog T j), hsp j⟩
  · intro j r hr
    exact (logCell_le_dimension j hr).trans (hdim.trans (by linarith))

theorem good_modifiedObservation_bound (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re-1/2| ≤ spikeMarkCut T → ∀ v : View,
      dist (modifiedObservation K v order T ρ) (observation K v order T ρ) ≤ spikeBudget T := by
  filter_upwards [eventually_modifiedObservation_dist_le K order,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 1]
    with T h hL hn ρ hρ v
  refine (h ρ v).trans ?_
  rw [← four_cell_normalization (T := T) hn]
  have he := exp_spikeScale_le hL hn hρ
  gcongr

def modifiedThree (K : Set (ℝ × ℝ)) (order : RowOrder) (T : ℝ) (ρ : ℂ) : Triple K :=
  (modifiedObservation K .pareto order T ρ, modifiedObservation K .orbit order T ρ,
    modifiedObservation K .ingham order T ρ)

/-- The probability, on the actual cumulative occurrence sample, of any
of the three compact fields moving by more than epsilon tends to zero. -/
theorem modified_discrepancy_vanishes_of_tight (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (ht : ScaledHorizontalTight) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (∑ c : Copies T,
      if ε < dist (modifiedThree K order T c.1.1) (three K order T c.1.1) then (1:ℝ) else 0) /
        (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun T => div_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    _ (spike_exceptional_fraction_of_tight ht)
  filter_upwards [good_modifiedObservation_bound K order,
    spikeBudget_tendsto.eventually_le_const hε] with T hg hεT
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [strictTail_eq_realSum, realSum_eq_copies]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : |c.1.1.re-1/2| ≤ spikeMarkCut T
  · have hh := hg _ hc
    have hd : dist (modifiedThree K order T c.1.1) (three K order T c.1.1) ≤ ε := by
      simp only [modifiedThree, three, Prod.dist_eq, max_le_iff]
      exact ⟨(hh .pareto).trans hεT, (hh .orbit).trans hεT, (hh .ingham).trans hεT⟩
    rw [if_neg (not_lt.mpr hd)]
    split_ifs <;> norm_num
  · simp only [if_pos (lt_of_not_ge hc)]; split_ifs <;> norm_num

/-- Specialization to the classical Selberg exponent. -/
theorem modified_discrepancy_vanishes (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (∑ c : Copies T,
      if ε < dist (modifiedThree K order T c.1.1) (three K order T c.1.1) then (1:ℝ) else 0) /
        (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  modified_discrepancy_vanishes_of_tight K order (scaledHorizontalTight_of_density hslope hs) hε

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- All three fields on the same actual occurrence retain any previously
established joint weak limit. No independence is assumed. -/
theorem modified_three_tendsto_of_tight (order : RowOrder) (ht : ScaledHorizontalTight)
    (μ : ProbabilityMeasure (Triple K)) (hbase : Tendsto (fun T => sampleLaw T (three K order T))
      atTop (𝓝 μ)) :
    Tendsto (fun T => sampleLaw T (modifiedThree K order T)) atTop (𝓝 μ) := by
  apply sampleLaw_transfer_of_spikeExterior _ _ (spike_exceptional_fraction_of_tight ht) μ hbase
  filter_upwards [good_modifiedObservation_bound K order] with T hg ρ hρ
  simp only [modifiedThree, three, Prod.dist_eq, max_le_iff]
  exact ⟨hg _ hρ .pareto, hg _ hρ .orbit, hg _ hρ .ingham⟩

/-- Any supplied joint limit is preserved under the classical density input. -/
theorem modified_three_tendsto_of_base (order : RowOrder) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope)
    (μ : ProbabilityMeasure (Triple K)) (hbase : Tendsto (fun T => sampleLaw T (three K order T))
      atTop (𝓝 μ)) :
    Tendsto (fun T => sampleLaw T (modifiedThree K order T)) atTop (𝓝 μ) :=
  modified_three_tendsto_of_tight K order (scaledHorizontalTight_of_density hslope hs) μ hbase

/-- The common diagonal limit specializes the preceding result to the
reference orbit law. Identifying the reference with the Airy sheet is
independent of the four-cell perturbation. -/
theorem modified_three_tendsto_diagonal (order : RowOrder) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope)
    (sheet : ProbabilityMeasure C(K, ℝ))
    (hOrbit : Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (modifiedThree K order T)) atTop
      (𝓝 (sheet.map (f := diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) :=
  modified_three_tendsto_of_base K order hslope hs _ (three_tendsto_diagonal K order sheet hOrbit)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
