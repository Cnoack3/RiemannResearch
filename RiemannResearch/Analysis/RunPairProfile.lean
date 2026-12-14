import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairEdge
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunRiseSaving
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualInghamSharpDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform two-position thresholds with a moving allowance

The set of slopes with a premature pass is independent of the allowance
and the progression. A positive leader at slope j has height squared at most
4 E(j) + 3 / 4, where E is the excess above the linear saving. This localizes
the counting argument even if no zero attains the maximal displacement.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- The largest rate, clipped from below at zero. -/
def pairRate (j : ℕ) : ℝ := 1 / 2 - riseSaving j / (j : ℝ)

theorem pairRate_nonneg {j : ℕ} (hj : 4 ≤ j) : 0 ≤ pairRate j := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  rw [pairRate, sub_nonneg, div_le_iff₀ hp]
  linarith only [riseSaving_cap j]

theorem pairRate_le_iff {j : ℕ} (hj : 4 ≤ j) {u : ℝ} (hu : 0 ≤ u) :
    pairRate j ≤ u ↔ ∀ z ∈ modes j, rate j z ≤ u := by
  have hp : 0 < j := by omega
  have hpos : 0 < (j : ℝ) := by positivity
  rw [pairRate, sub_le_comm, le_div_iff₀ hpos]
  constructor
  · intro h z hz
    have he := h.trans (riseSaving_le_line hj hz)
    rw [savingLine_eq z hp] at he
    linarith only [le_of_mul_le_mul_right he hpos]
  · intro h
    rcases riseSaving_attained j with he | ⟨z, hz, he⟩
    · rw [he]
      linarith only [mul_nonneg hu hpos.le]
    · rw [he, savingLine_eq z hp]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (h z hz) _) hpos.le

theorem pairRate_excess {j : ℕ} (hj : 4 ≤ j) :
    (maximalDisplacement - pairRate j) * j = riseExcess j := by
  have hp : 0 < j := by omega
  unfold pairRate riseExcess
  field_simp
  ring

theorem pairRate_limit : Tendsto pairRate atTop (𝓝 maximalDisplacement) := by
  have h := riseSaving_ratio_limit.const_sub (1 / 2 : ℝ)
  rw [sub_sub_cancel] at h
  exact h

theorem pairRate_mono {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) :
    pairRate i ≤ pairRate j := by
  obtain ⟨p, q, _, hq, he, h⟩ := riseSaving_support hi
  have h₁ : 0 < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have h₂ : 0 < (j : ℝ) := h₁.trans_le (Nat.cast_le.mpr hij)
  apply sub_le_sub_left
  rw [div_le_div_iff₀ h₂ h₁, he]
  nlinarith only [mul_le_mul_of_nonneg_right (h j (hi.trans hij)) h₁.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i : ℝ) ≤ j) hq]

theorem riseExcess_mono {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) :
    riseExcess i ≤ riseExcess j := by
  obtain ⟨p, q, hp, _, he, h⟩ := riseSaving_support (hi.trans hij)
  unfold riseExcess
  nlinarith only [he, h i hi, mul_nonneg (sub_nonneg.mpr hp)
    (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i : ℝ) ≤ j))]

/-- The closed threshold applies to every progression and every nonnegative
allowance simultaneously off the same exceptional set. -/
theorem pairRate_iff_off_exceptions {M j : ℕ} (hM : 4 ≤ M)
    (hj : j ∈ Finset.Icc M (M ^ 2)) (hne : j ∉ pairMissBand M)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expRiseWindows (testValuation j k) 2 u ↔ pairRate j ≤ u := by
  classical
  have h4 := hM.trans (Finset.mem_Icc.mp hj).1
  have hm : ¬ pairMiss j := fun h => hne (Finset.mem_filter.mpr ⟨hj, h⟩)
  exact (pairPass_exact h4 hm k hu).trans (pairRate_le_iff h4 hu).symm

/-- The threshold at positive displacement is strictly increasing once positive. -/
theorem pairRate_strict {i j : ℕ} (hi : 4 ≤ i) (hij : i < j) (hp : 0 < pairRate i) :
    pairRate i < pairRate j := by
  have hpos : 0 < i := by omega
  have hi' : 0 < (i : ℝ) := by positivity
  have hj' : 0 < (j : ℝ) := hi'.trans (Nat.cast_lt.mpr hij)
  rcases riseSaving_attained i with he | ⟨z, hz, he⟩
  · unfold pairRate at hp
    rw [he, sub_pos, div_lt_iff₀ hi'] at hp
    linarith
  have hq := rate_lt hi hz
  have hq' : 0 < riseIntercept z := by
    have h := savingLine_eq z hpos
    unfold savingLine at h
    unfold riseIntercept
    linarith only [h, mul_lt_mul_of_pos_right hq hi']
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ hj' hi', he]
  have h := mul_le_mul_of_nonneg_right (riseSaving_le_line (hi.trans hij.le) hz) hi'.le
  have h' := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij : (i : ℝ) < j) hq'
  unfold savingLine at h ⊢
  unfold riseIntercept at h'
  nlinarith only [h, h']

/-- Height cutoff from the excess at the largest slope. -/
def pairHeight (M : ℕ) : ℝ := Real.sqrt (4 * riseExcess (M ^ 2) + 3 / 4)

theorem pairLeader_height {j M : ℕ} (hj : 4 ≤ j) (hu : j ≤ M ^ 2)
    {z : ℂ} (hz : FirstLeader j z) (hp : 0 ≤ rate j z) :
    z ∈ cutoff (pairHeight M) := by
  have he : pairRate j = rate j z :=
    le_antisymm ((pairRate_le_iff hj hp).mpr hz.2.1)
      ((pairRate_le_iff hj (pairRate_nonneg hj)).mp le_rfl _ hz.1)
  have h₁ := pairRate_excess hj
  rw [he] at h₁
  have h₂ := savingLine_centered z j
  rw [savingLine_eq z (by omega : 0 < j)] at h₂
  have h₃ : riseIntercept z ≤ riseExcess (M ^ 2) := by
    refine le_trans ?_ (riseExcess_mono hj hu)
    have hd := (le_abs_self _).trans (displacement_le_maximal hz.1)
    linarith only [h₁, h₂, mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α := ℝ) j)]
  obtain ⟨hx, hi, _⟩ := mem_cutoff.mp hz.1
  refine mem_cutoff.mpr ⟨hx, hi, Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨_, hl, hr⟩ := hx
  unfold riseIntercept at h₃
  nlinarith only [h₃, mul_pos (sub_pos.mpr hr) (show 0 < 1 + z.re by positivity)]

/-- The same bound controls the union over all choices of test parameters.
There is no attainment hypothesis. -/
theorem pairMissBand_height_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((pairMissBand M).card : ℝ) ≤
      3 * rightInclusiveCount (pairHeight M) (1 / 2 + b) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (16 : ℕ)] with M hl hM
  apply pairMissBand_count_at_height hM
  intro j hj
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  obtain ⟨z, hz, hp⟩ := hN j (hl.trans h₁)
  have h4 : 4 ≤ j := by omega
  exact ⟨z, hz, pairLeader_height h4 h₂ hz (hb.trans hp.le),
    by linarith only [hp, rate_lt h4 hz.1]⟩

theorem pairMissBand_empty_of_edge (hd : 0 < maximalDisplacement) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (he : z.re - 1 / 2 = maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, pairMissBand M = ∅ := by
  classical
  obtain ⟨w, hw, he', _, hs⟩ := riseExcess_stabilizes hd hz he
  have ht := pair_threshold_of_stable hw he' hd hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and hs)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (4 : ℕ)] with M hM h4
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hj', k, u, hu, hwin, y, hy, hy'⟩ := Finset.mem_filter.mp hj
  have hl := (Finset.mem_Icc.mp hj').1
  obtain ⟨h₁, h₂⟩ := hN j (hM.trans hl)
  have hp : 0 < j := by omega
  have hw' := (h₁ k u hu).mp hwin
  have h := savingLine_centered w j
  rw [he', sub_self, zero_mul, zero_add, savingLine_eq w hp] at h
  have hr : pairRate j = rate j w := by
    apply mul_right_cancel₀ (show (j : ℝ) ≠ 0 by positivity)
    linarith only [pairRate_excess (h4.trans hl), h₂, h]
  exact hy'.not_ge ((pairRate_le_iff (h4.trans hl) hu).mp (hr.trans_le hw') _ hy)

theorem pairMissBand_empty_of_zero (hd : maximalDisplacement = 0) {M : ℕ} (hM : 4 ≤ M) :
    pairMissBand M = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hj', _, u, hu, _, y, hy, hy'⟩ := Finset.mem_filter.mp hj
  have h := (rate_lt (hM.trans (Finset.mem_Icc.mp hj').1) hy).trans_le
    ((le_abs_self _).trans (displacement_le_maximal hy))
  exact (hu.trans_lt hy').not_ge (h.trans_eq hd).le

private theorem pairHeight_atTop (hd : 0 < maximalDisplacement)
    (hn : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re - 1 / 2 ≠ maximalDisplacement) :
    Tendsto pairHeight atTop atTop := by
  have ht : Tendsto (fun M : ℕ => M ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M ^ 2) tendsto_id
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [((riseExcess_atTop hd hn).comp ht).eventually (eventually_ge_atTop (a ^ 2))]
    with M h
  change a ^ 2 ≤ riseExcess (M ^ 2) at h
  exact Real.le_sqrt_of_sq_le (by nlinarith only [h, sq_nonneg a])

/-- For every fixed counting line below the edge, the exceptional count is
little-o of every power above the corresponding Ingham exponent, measured
at the localized height. This also covers the bounded-height case. -/
theorem pairMissBand_height_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hb' : b < 1 / 2) (hs : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s) :
    Tendsto (fun M : ℕ => ((pairMissBand M).card : ℝ) / (pairHeight M) ^ s)
      atTop (𝓝 0) := by
  by_cases he : ∃ T : ℝ, ∃ z ∈ cutoff T, z.re - 1 / 2 = maximalDisplacement
  · obtain ⟨T, z, hz, he⟩ := he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [pairMissBand_empty_of_edge (hb.trans_lt hd) hz he] with M hM
    simp [hM]
  have ht := pairHeight_atTop (hb.trans_lt hd) (fun T z hz hz' => he ⟨T, z, hz, hz'⟩)
  let σ : ℝ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := by unfold σ; constructor <;> linarith
  obtain ⟨C, hC, hI⟩ := exists_ingham_density_sharp_all_heights
  have hz := ((isLittleO_log_rpow_rpow_atTop (3 + q) (show 0 < s - q from sub_pos.mpr hs)
    ).tendsto_div_nhds_zero.comp ht).const_mul (3 * C)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun M => div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))) ?_
  filter_upwards [pairMissBand_height_count hb hd, ht.eventually (eventually_ge_atTop 2)]
    with M hc hM
  have hp : 0 < pairHeight M := by linarith
  have hbound : rightInclusiveCount (pairHeight M) σ ≤
      C * (pairHeight M ^ q * Real.log (pairHeight M) ^ (3 + q)) :=
    (hI _ hM σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hh := hc.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 3))
  apply (div_le_div_of_nonneg_right hh (Real.rpow_nonneg hp.le s)).trans_eq
  change 3 * (C * (pairHeight M ^ q * Real.log (pairHeight M) ^ (3 + q))) / pairHeight M ^ s =
    3 * C * (Real.log (pairHeight M) ^ (3 + q) / pairHeight M ^ (s - q))
  rw [Real.rpow_sub hp, div_div_eq_mul_div]
  ring

/-- Unconditional even when D vanishes or is not attained. -/
theorem pairMissBand_height_zero :
    Tendsto (fun M : ℕ => ((pairMissBand M).card : ℝ) / pairHeight M) atTop (𝓝 0) := by
  rcases maximalDisplacement_nonneg.eq_or_lt with he | hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with M hM
    simp [pairMissBand_empty_of_zero he.symm hM]
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hd (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < 1 := by
    rw [div_lt_iff₀ (by linarith only [h₂] : 0 < 2 - (1 / 2 + b))]
    linarith only [hb]
  simpa only [Real.rpow_one] using pairMissBand_height_power_zero hb.le h₁ h₂ hq

theorem pairMissBand_zero :
    Tendsto (fun M : ℕ => ((pairMissBand M).card : ℝ) / M) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => M ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M ^ 2) tendsto_id
  have hz := pairMissBand_height_zero.const_mul 2
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    (pairRate_limit.comp ht).eventually_const_lt (show maximalDisplacement - 1 / 2 <
      maximalDisplacement by linarith)] with M hM h
  change maximalDisplacement - 1 / 2 < pairRate (M ^ 2) at h
  have h₄ : 4 ≤ M ^ 2 := by nlinarith
  have h₁ : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have h₂ : 0 < (M : ℝ) := by linarith
  have h₃ : 0 ≤ riseExcess (M ^ 2) := by
    obtain ⟨p, q, hp, hq, he, _⟩ := riseSaving_support h₄
    unfold riseExcess
    linarith only [he, hq, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (M ^ 2))]
  have hp : 0 < pairHeight M := by unfold pairHeight; positivity
  have hu : pairHeight M ≤ 2 * (M : ℝ) := by
    rw [pairHeight, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pairRate_excess h₄, Nat.cast_pow]
    nlinarith only [h₁, mul_lt_mul_of_pos_right h (sq_pos_of_pos h₂)]
  rw [← mul_div_assoc, div_le_div_iff₀ h₂ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (pairMissBand M).card)]

/-- Predicted successful slopes. This uses no unknown strip width. -/
def pairCore (u : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc M (M ^ 2)).filter fun j => pairRate j ≤ u

theorem pairCore_excess {M j : ℕ} (hM : 4 ≤ M) (hj : j ∈ Finset.Icc M (M ^ 2)) (u : ℝ) :
    j ∈ pairCore u M ↔ (maximalDisplacement - u) * j ≤ riseExcess j := by
  have h4 := hM.trans (Finset.mem_Icc.mp hj).1
  have hp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  rw [pairCore, Finset.mem_filter, and_iff_right hj, ← pairRate_excess h4]
  exact ⟨fun h => mul_le_mul_of_nonneg_right (sub_le_sub_left h _) hp.le,
    fun h => by linarith only [le_of_mul_le_mul_right h hp]⟩

theorem pairCore_subset {M : ℕ} (hM : 4 ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    pairCore u M ⊆ expBandPairs u M := by
  classical
  intro j hj
  obtain ⟨hj, hr⟩ := Finset.mem_filter.mp hj
  have h4 := hM.trans (Finset.mem_Icc.mp hj).1
  obtain ⟨hv, hs⟩ := testValuation_spec h4 0
  exact Finset.mem_filter.mpr ⟨hj, 0, expRiseWindows_of_le_rates hv hs hu
    ((pairRate_le_iff h4 hu).mp hr) 2⟩

/-- Exact remainder, before bounding it by the simultaneous exceptional set. -/
theorem expBandPairs_split {M : ℕ} (hM : 4 ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    (expBandPairs u M).card = (pairCore u M).card +
      (expBandPairs u M \ pairCore u M).card ∧
    expBandPairs u M \ pairCore u M ⊆ pairMissBand M := by
  classical
  constructor
  · have h := pairCore_subset hM hu
    rw [Finset.card_sdiff_of_subset h, Nat.add_sub_of_le (Finset.card_le_card h)]
  · intro j hj
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hi, k, hk⟩ := Finset.mem_filter.mp hw
    by_contra he
    exact hn (Finset.mem_filter.mpr ⟨hi, (pairRate_iff_off_exceptions hM hi he k hu).mp hk⟩)

/-- Uniform over arbitrary moving nonnegative exponents, even at equality. -/
theorem expBandPairs_moving_profile (u : ℕ → ℝ) (hu : ∀ᶠ M in atTop, 0 ≤ u M) :
    Tendsto (fun M : ℕ => (((expBandPairs (u M) M).card : ℝ) - (pairCore (u M) M).card) /
      M) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds pairMissBand_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℕ), hu] with M hM hh
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
      (Finset.card_le_card (pairCore_subset hM hh)))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (4 : ℕ), hu] with M hM hh
    obtain ⟨hs, he⟩ := expBandPairs_split hM hh
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [hs, Nat.cast_add, add_sub_cancel_left]
    exact Nat.cast_le.mpr (Finset.card_le_card he)

/-- At the exact rate of a chosen positive slope, the predicted interval
ends exactly there. -/
theorem pairCore_at_rate {M j : ℕ} (hM : 4 ≤ M) (hj : j ∈ Finset.Icc M (M ^ 2))
    (hp : 0 < pairRate j) : pairCore (pairRate j) M = Finset.Icc M j := by
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hj
  ext i
  rw [pairCore, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi, _⟩, hu⟩
    exact ⟨hi, le_of_not_gt fun h => (pairRate_strict (hM.trans hl) h hp).not_ge hu⟩
  · rintro ⟨hi, hij⟩
    exact ⟨⟨hi, hij.trans hr⟩, pairRate_mono (hM.trans hi) hij⟩

/-- Any moving rank, including ranks near the lower edge. The error scale is
M even though the band contains M² − M + 1 slopes. -/
theorem expBandPairs_at_rank (hd : 0 < maximalDisplacement) (j : ℕ → ℕ)
    (hj : ∀ᶠ M in atTop, j M ∈ Finset.Icc M (M ^ 2)) :
    Tendsto (fun M : ℕ => (((expBandPairs (pairRate (j M)) M).card : ℝ) -
      ((j M + 1 - M : ℕ) : ℝ)) / M) atTop (𝓝 0) := by
  have ht : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n, hj] with M hM hh
    exact hM.trans (Finset.mem_Icc.mp hh).1
  have hp := (pairRate_limit.comp ht).eventually_const_lt hd
  refine (expBandPairs_moving_profile (fun M => pairRate (j M))
    (hp.mono fun _ h => h.le)).congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ), hj, hp] with M hM hh h
  have hpos : 0 < pairRate (j M) := h
  simp only [pairCore_at_rate hM hh hpos, Nat.card_Icc]

#print axioms pairRate_iff_off_exceptions
#print axioms pairLeader_height
#print axioms pairMissBand_height_count
#print axioms pairMissBand_height_power_zero
#print axioms pairMissBand_height_zero
#print axioms pairMissBand_zero
#print axioms expBandPairs_moving_profile
#print axioms expBandPairs_at_rank

end RiemannResearch.Analysis.PrimeRuns
