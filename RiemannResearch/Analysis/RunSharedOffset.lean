import RiemannResearch.Analysis.RunPositiveIntegral
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunPrimeCriterion
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One common time offset for all Gaussian prime slopes

Extension of Prime Windows and Fixed Zeros, §§2–5. A deterministic sequence
of window starts is fixed first. A single almost-everywhere choice of shift
then recovers every growth rate, including at slopes with several leaders.
No independence or uniformity in the slope is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def pointLogRate (j : ℕ) (t : ℝ) : ℝ :=
  Real.log (1 + |runReading j t|) / t

theorem pointLogRate_upper {j : ℕ} (hj : 4 ≤ j) {u : ℝ} (hu : slopeRate j < u) :
    ∀ᶠ t in atTop, pointLogRate j t < u := by
  obtain ⟨C,hC,h⟩ := attenuated_bounded hj (le_refl (slopeRate j))
  have hd := sub_pos.mpr hu
  filter_upwards [h,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (Real.log (1+C) / (u-slopeRate j))] with t ht ht' ht''
  rw [attenuated,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀
    (Real.exp_pos _)] at ht
  have hh : 1 + |runReading j t| ≤ Real.exp (t*slopeRate j) * (1+C) := by
    rw [mul_add,mul_one]
    exact add_le_add (Real.one_le_exp_iff.mpr (mul_nonneg ht'.le (slopeRate_nonneg j))) ht
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp] at hl
  apply (div_lt_iff₀ ht').mpr
  linarith [(div_lt_iff₀ hd).mp ht'']

private theorem shifted_exceedance {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n:ℝ) ≤ x n)
    {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b) (hd : b < slopeRate j) :
    ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) 2 →
      ∀ᶠ n in atTop, Real.exp ((x n+s)*b) < |runReading j (x n+s)| := by
  obtain ⟨C,hC,h⟩ := prime_smallSet_decay hj hb hd
  let a := (slopeRate j-b)/(jetOrder j:ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hd) (Nat.cast_pos.mpr (jetOrder_pos (hb.trans_lt hd)))
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left C
  have hxt : Tendsto x atTop atTop := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hxt.eventually h)
  let bad := fun k : ℕ => (fun s => x (k+N)+s) ⁻¹' smallSet j b (x (k+N))
  have hm (k : ℕ) : volume (bad k) ≤ ENNReal.ofReal (C * Real.exp (-a)^k) := by
    unfold bad
    rw [(measurePreserving_add_left volume (x (k+N))).measure_preimage
      (measurableSet_smallSet j b _).nullMeasurableSet]
    refine (hN (k+N) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul,mul_neg]
    have hk : (k:ℝ) ≤ x (k+N) :=
      le_trans (Nat.cast_le.mpr (Nat.le_add_right k N)) (hx _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hk ha.le))) hC.le
  have hbc := ae_eventually_notMem (μ:=volume) (s:=bad)
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm))
  filter_upwards [hbc] with s hs'
  intro hs''
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs'
  filter_upwards [eventually_ge_atTop (K+N)] with n hn
  have hk := hK (n-N) (by omega)
  unfold bad at hk
  rw [Nat.sub_add_cancel (by omega : N ≤ n)] at hk
  exact lt_of_not_ge fun he =>
    hk ⟨⟨le_add_of_nonneg_right hs''.1,add_le_add le_rfl hs''.2⟩,he⟩

theorem sharedOffset_limit {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n:ℝ) ≤ x n) :
    ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 2), ∀ j : ℕ, 4 ≤ j →
      Tendsto (fun n => pointLogRate j (x n+s)) atTop (𝓝 (slopeRate j)) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h (j k : ℕ) : ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) 2 → 4 ≤ j →
      0 ≤ slopeRate j - 1/((k:ℝ)+1) →
      ∀ᶠ n in atTop, Real.exp ((x n+s)*(slopeRate j - 1/((k:ℝ)+1))) <
        |runReading j (x n+s)| := by
    by_cases hh : 4 ≤ j ∧ 0 ≤ slopeRate j - 1/((k:ℝ)+1)
    · filter_upwards [shifted_exceedance hx hh.1 hh.2 (sub_lt_self _ (by positivity))]
        with s hs hs' _ _
      exact hs hs'
    · exact Eventually.of_forall fun _ _ hj hb => (hh ⟨hj,hb⟩).elim
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (h j))] with s hs hI j hj
  have ht : Tendsto (fun n => x n+s) atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).trans (le_add_of_nonneg_right hI.1))
      tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb' : 0 ≤ b
    · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
      have hbk : b < slopeRate j - 1/((k:ℝ)+1) := by linarith
      filter_upwards [hs j k hI hj (hb'.trans hbk.le),ht.eventually_gt_atTop 0] with n hn hn'
      have hl := Real.log_lt_log (Real.exp_pos _) (hn.trans (lt_add_of_pos_left _ one_pos))
      rw [Real.log_exp] at hl
      exact hbk.trans ((lt_div_iff₀ hn').mpr (by rw [mul_comm]; exact hl))
    · filter_upwards [ht.eventually_gt_atTop 0] with n hn
      exact (lt_of_not_ge hb').trans_le (div_nonneg
        (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))) hn.le)
  · intro b hb
    exact ht.eventually (pointLogRate_upper hj hb)

theorem sharedOffset_iff_RH {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n:ℝ) ≤ x n) :
    ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 2),
      (∃ᶠ j : ℕ in atTop, ∃ᶠ n : ℕ in atTop,
        |runReading j (x n+s)| ≤ 1) ↔ RiemannHypothesis := by
  filter_upwards [sharedOffset_limit hx,ae_restrict_mem (μ:=volume)
    (measurableSet_Icc (a:=(0:ℝ)) (b:=2))] with s hs hI
  have ht : Tendsto (fun n => x n+s) atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).trans (le_add_of_nonneg_right hI.1))
      tendsto_natCast_atTop_atTop
  constructor
  · intro hf
    by_contra hr
    obtain ⟨j,hn,hj,hd⟩ := (hf.and_eventually ((eventually_ge_atTop 4).and
      (above_threshold hr))).exists
    have hl := ((tendsto_const_nhds (x:=Real.log 2)).div_atTop ht).eventually_lt
      (hs j hj) (lt_trans (by positivity) hd)
    obtain ⟨n,he,hn',hl'⟩ := (hn.and_eventually ((ht.eventually_gt_atTop 0).and hl)).exists
    exact hl'.not_ge (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith : 1 + |runReading j (x n+s)| ≤ 2)) hn'.le)
  · intro hr
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with j hj
    apply Eventually.frequently
    filter_upwards [ht.eventually ((prime_limit_of_RH hr hj).eventually
      (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)))] with n hn
    exact (abs_of_pos hn.1).trans_le hn.2.le


/-- The inner limsup is a genuine limit at every slope j ≥ 4, even in the
presence of ties. The outer limit ranges over all integer slopes. -/
theorem sharedOffset_displacement {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n:ℝ) ≤ x n) :
    ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 2),
      Tendsto (fun j => limsup (fun n => pointLogRate j (x n+s)) atTop)
        atTop (𝓝 maximalDisplacement) := by
  filter_upwards [sharedOffset_limit hx] with s hs
  apply slopeRate_tendsto.congr'
  filter_upwards [eventually_ge_atTop 4] with j hj
  exact (hs j hj).limsup_eq.symm

/-- A positive measure of successful offsets suffices. A specified offset
could lie in the null exceptional set. -/
theorem positiveMeasure_offsets_iff_RH {x : ℕ → ℝ} (hx : ∀ n : ℕ, (n:ℝ) ≤ x n) :
    0 < volume {s ∈ Icc (0:ℝ) 2 | ∃ᶠ j : ℕ in atTop, ∃ᶠ n : ℕ in atTop,
      |runReading j (x n+s)| ≤ 1} ↔ RiemannHypothesis := by
  let S := {s : ℝ | ∃ᶠ j : ℕ in atTop, ∃ᶠ n : ℕ in atTop, |runReading j (x n+s)| ≤ 1}
  have he : (Icc (0:ℝ) 2 ∩ S : Set ℝ) =ᵐ[volume]
      {s ∈ Icc (0:ℝ) 2 | RiemannHypothesis} := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (sharedOffset_iff_RH hx)]
      with s hs
    exact propext (and_congr_right hs)
  change 0 < volume (Icc (0:ℝ) 2 ∩ S) ↔ _
  rw [measure_congr he]
  by_cases h : RiemannHypothesis
  · simp only [h,and_true,iff_true]
    change 0 < volume (Icc (0:ℝ) 2)
    rw [Real.volume_Icc,ENNReal.ofReal_pos]
    norm_num
  · simp [h]

end RiemannResearch.Analysis.PrimeRuns
