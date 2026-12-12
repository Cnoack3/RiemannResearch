/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellSelection
import RiemannResearch.Analysis.ActualScaledHorizontalTightness
import RiemannResearch.Analysis.SharedPrimeArrayPassage

/-! # The exceptional set for four sparse prime cells

The marked frequencies have height at most five times the spike scale.
We use a growing microscopic window, with half-width
`sqrt (log n) / (20 log T)` in the original horizontal coordinate.
The actual multiplicity-weighted count outside this window decays under
the one-logarithm Selberg density input. That input remains explicit.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate

theorem rows_real_tendsto : Tendsto (fun T : ℝ => (rows T : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (rowCount_tendsto (by norm_num : (0 : ℝ) < 1/5))

def spikeWidth (T : ℝ) : ℝ := Real.sqrt (Real.log (rows T : ℝ)) / 20

def spikeMarkCut (T : ℝ) : ℝ := spikeWidth T / Real.log T

def spikeBudget (T : ℝ) : ℝ := 16 * (rows T : ℝ) ^ (-(13 / 12) : ℝ)

theorem spikeWidth_tendsto : Tendsto spikeWidth atTop atTop := by
  change Tendsto (fun T : ℝ => Real.sqrt (Real.log (rows T : ℝ)) / 20) atTop atTop
  have h := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp rows_real_tendsto)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1/20)
  simpa only [spikeWidth, one_div, Function.comp_def, inv_mul_eq_div] using h

theorem spikeBudget_tendsto : Tendsto spikeBudget atTop (𝓝 0) := by
  change Tendsto (fun T : ℝ => 16 * (rows T : ℝ) ^ (-(13 / 12) : ℝ)) atTop (𝓝 0)
  simpa [spikeBudget] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13/12)).comp
    rows_real_tendsto).const_mul (16 : ℝ)

/-- A common nonnegative error for the four prime logarithms. -/
def spikeRoundoff (T : ℝ) : ℝ :=
  ∑ j : Fin 4, (spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T)

theorem spikeRoundoff_nonneg (T : ℝ) : 0 ≤ spikeRoundoff T :=
  Finset.sum_nonneg fun j _ => sub_nonneg.mpr (le_spikeLog T j)

theorem spikeRoundoff_tendsto : Tendsto spikeRoundoff atTop (𝓝 0) := by
  change Tendsto (fun T : ℝ => ∑ j : Fin 4,
    (spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T)) atTop (𝓝 0)
  simpa [spikeRoundoff] using (tendsto_finsetSum Finset.univ
    (fun j (_ : (j : Fin 4) ∈ Finset.univ) => spikeLog_error j))

theorem spikeLog_le_four_mul_add_roundoff (T : ℝ) (hT : 0 ≤ spikeScale T) (j : Fin 4) :
    spikeLog T j ≤ 4 * spikeScale T + spikeRoundoff T := by
  have h := Finset.single_le_sum
    (f := fun i : Fin 4 => spikeLog T i - ((i.val+1 : ℕ) : ℝ) * spikeScale T)
    (fun i _ => sub_nonneg.mpr (le_spikeLog T i)) (Finset.mem_univ j)
  change spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T ≤ spikeRoundoff T at h
  have h4 : ((j.val+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast j.isLt
  linarith [mul_le_mul_of_nonneg_right h4 hT]

/-- The replacements are four distinct increasing prime logarithms once
the scale exceeds their rounding errors. -/
theorem eventually_spikeLog_strictMono :
    ∀ᶠ T : ℝ in atTop, StrictMono (fun j : Fin 4 => spikeLog T j) := by
  have he : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4,
      spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T < 1 :=
    eventually_all.mpr fun j => (spikeLog_error j).eventually_lt_const zero_lt_one
  filter_upwards [he, spikeScale_tendsto.eventually_ge_atTop 1] with T hT hS
  intro j k hjk
  have hj : j.val < k.val := hjk
  have hcast : ((j.val+1 : ℕ) : ℝ) + 1 ≤ ((k.val+1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j.val+1+1 ≤ k.val+1)
  have hm := mul_le_mul_of_nonneg_right hcast (zero_le_one.trans hS)
  linarith [hT j, le_spikeLog T k]

/-- The four new prime logarithms obey one common estimate, for all
sufficiently large heights and all four labels. -/
theorem eventually_spikeLog_le : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4,
    spikeLog T j ≤ 5 * spikeScale T := by
  have h : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4,
      spikeLog T j - ((j.val+1 : ℕ) : ℝ) * spikeScale T < 1 :=
    eventually_all.mpr fun j => (spikeLog_error j).eventually_lt_const zero_lt_one
  filter_upwards [h, spikeScale_tendsto.eventually_ge_atTop 1] with T hT hs j
  have hj : ((j.val+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast j.isLt
  have hm := mul_le_mul_of_nonneg_right hj (zero_le_one.trans hs)
  linarith [hT j]

/-- Every old prime logarithm is strictly below the first marked frequency. -/
theorem eventually_dimension_lt_spikeScale :
    ∀ᶠ T : ℝ in atTop, (dimension (rows T) (mesh T) : ℝ) < spikeScale T := by
  filter_upwards [(rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp rows_real_tendsto)).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hn hx hs hL
  let X := Real.log (Real.log T)
  let n := rows T
  have hX : 0 ≤ X := zero_le_one.trans hx
  have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hfloor : (n : ℝ) ≤ X ^ (1/5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX _)
  have hpow : (n:ℝ)^5 ≤ X := calc
    _ ≤ (X^(1/5:ℝ))^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor _
    _ = X := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  have hdim : (dimension (rows T) (mesh T):ℝ) ≤ X := calc
    _ = 3*(n:ℝ)^4 := by simp [dimension, mesh, n] <;> ring
    _ ≤ (n:ℝ)^5 := by
      nlinarith only [mul_le_mul_of_nonneg_right hn3 (show 0 ≤ (n:ℝ)^4 by positivity)]
    _ ≤ _ := hpow
  have hle : X < Real.log T := by linarith [Real.log_le_sub_one_of_pos hL]
  exact hdim.trans_lt (hle.trans_le (le_mul_of_one_le_right hL.le hs))

theorem eventually_dimension_le_spikeScale :
    ∀ᶠ T : ℝ in atTop, (dimension (rows T) (mesh T) : ℝ) ≤ spikeScale T :=
  eventually_dimension_lt_spikeScale.mono fun _ h => h.le

/-- On the good set, each marked exponential costs at most a quarter
power of the number of rows. -/
theorem exp_spikeScale_le {T d : ℝ} (hL : 0 < Real.log T) (hn : 1 ≤ rows T)
    (hd : |d| ≤ spikeMarkCut T) :
    Real.exp (|d| * (5 * spikeScale T)) ≤ (rows T : ℝ) ^ (1/4 : ℝ) := by
  let n := (rows T : ℝ)
  have hn' : 1 ≤ n := by
    change (1:ℝ) ≤ (rows T : ℝ)
    exact_mod_cast hn
  have hnp : 0 < n := zero_lt_one.trans_le hn'
  have hl := Real.log_nonneg hn'
  have hh := Real.sq_sqrt hl
  rw [Real.rpow_def_of_pos hnp]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ spikeMarkCut T * (5 * spikeScale T) := mul_le_mul_of_nonneg_right hd
      (by unfold spikeScale; positivity)
    _ = (Real.sqrt (Real.log n)) ^ 2 * (1/4) := by
      change (Real.sqrt (Real.log n) / 20 / Real.log T) *
        (5 * (Real.log T * Real.sqrt (Real.log n))) = _
      field_simp [hL.ne'] <;> ring
    _ = Real.log n * (1/4) := by rw [hh]

theorem four_cell_normalization {T : ℝ} (hn : 0 < rows T) :
    (rows T : ℝ) ^ (1/6 : ℝ) *
      (16 * (rows T : ℝ) ^ (1/4 : ℝ) / Real.sqrt (mesh T : ℝ)) = spikeBudget T := by
  let n := (rows T : ℝ)
  have hn0 : 0 < n := Nat.cast_pos.mpr hn
  have hm : Real.sqrt (mesh T : ℝ) = n ^ (3/2 : ℝ) := by
    rw [mesh, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (rows T : ℝ) 3,
      ← Real.rpow_mul hn0.le]
    norm_num [n]
  rw [hm]
  change n ^ (1/6 : ℝ) * (16 * n ^ (1/4 : ℝ) / n ^ (3/2 : ℝ)) = 16 * n ^ (-(13/12) : ℝ)
  rw [show (-(13/12):ℝ) = 1/6 + 1/4 - 3/2 by norm_num, Real.rpow_sub hn0, Real.rpow_add hn0]
  ring

/-- Tightness suffices for the growing microscopic window in the four-cell proof. -/
theorem spike_exceptional_fraction_of_tight (ht : ScaledHorizontalTight) :
    Tendsto (fun T => strictTail T (spikeMarkCut T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  scaledHorizontalTail_moving_vanishes ht spikeWidth spikeWidth_tendsto

/-- Any positive one-log slope gives the required tightness. -/
theorem spike_exceptional_fraction {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) :
    Tendsto (fun T => strictTail T (spikeMarkCut T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  spike_exceptional_fraction_of_tight (scaledHorizontalTight_of_density hslope hs)

/-- A compact-field law keeps its weak limit under a coupled perturbation
bounded by the sparse budget on the good occurrence labels. -/
theorem sampleLaw_transfer_of_spikeExterior {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (x y : ℝ → ℂ → E)
    (hex : Tendsto (fun T => strictTail T (spikeMarkCut T) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (μ : ProbabilityMeasure E)
    (hy : Tendsto (fun T => sampleLaw T (y T)) atTop (𝓝 μ))
    (hg : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re-1/2| ≤ spikeMarkCut T →
      dist (x T ρ) (y T ρ) ≤ spikeBudget T) :
    Tendsto (fun T => sampleLaw T (x T)) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hM hL
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hy f hM hL
  obtain ⟨M,hM⟩ := hM
  obtain ⟨L,hL⟩ := hL
  have hdiff : Tendsto (fun T => (∫ z, f z ∂(sampleLaw T (x T))) -
      ∫ z, f z ∂(sampleLaw T (y T))) atTop (𝓝 0) := by
    have hz := (spikeBudget_tendsto.const_mul (L:ℝ)).add (hex.const_mul M)
    simp only [mul_zero, add_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_count_pos, hg] with T hN hgood
    rw [integral_sampleLaw T hN _ _ hL.continuous, integral_sampleLaw T hN _ _ hL.continuous,
      ← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))]
    have hN0 : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (div_le_iff₀ hN0).2
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ c : Copies T, ((L:ℝ) * spikeBudget T +
          M * (if spikeMarkCut T < |c.1.1.re-1/2| then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : |c.1.1.re-1/2| ≤ spikeMarkCut T
        · rw [if_neg (not_lt.mpr hc), mul_zero, add_zero]
          exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hgood _ hc) L.coe_nonneg)
        · rw [if_pos (lt_of_not_ge hc), mul_one]
          apply (hM _ _).trans
          have hb : 0 ≤ spikeBudget T := by unfold spikeBudget; positivity
          linarith [mul_nonneg L.coe_nonneg hb]
      _ = _ := by
        rw [strictTail_eq_realSum, realSum_eq_copies, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        field_simp <;> ring
  simpa only [sub_add_cancel, zero_add] using hdiff.add hi

/-- Density-based version of the good-set transfer. -/
theorem sampleLaw_transfer_of_spikeBudget {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (x y : ℝ → ℂ → E)
    {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) (μ : ProbabilityMeasure E)
    (hy : Tendsto (fun T => sampleLaw T (y T)) atTop (𝓝 μ))
    (hg : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, |ρ.re-1/2| ≤ spikeMarkCut T →
      dist (x T ρ) (y T ρ) ≤ spikeBudget T) :
    Tendsto (fun T => sampleLaw T (x T)) atTop (𝓝 μ) :=
  sampleLaw_transfer_of_spikeExterior x y (spike_exceptional_fraction hslope hs) μ hy hg

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
