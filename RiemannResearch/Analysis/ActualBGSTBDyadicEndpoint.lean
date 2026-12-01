/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBInghamLocalization

/-!
# One horizontal excess difference per dyadic height

Both excesses have the same height `2^j`. The smaller abscissa is the BGSTB
endpoint at the next dyadic height. The exact criterion is the dyadic test
in the [Ingham–Selberg endpoint notes](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#dyadic-endpoint).
BGSTB, Theorem 3 (<https://arxiv.org/abs/2306.04799>), assumes strong density
on a strip containing this endpoint. The equivalence below concerns the endpoint alone.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The inclusive count at the moving endpoint. -/
abbrev bgstbEndpointCount (T : ℝ) : ℝ := rightInclusiveCount T (bgstbLeftEndpoint T)

/-- Both terms are evaluated at height `2^j`, including the one at the next abscissa. -/
def bgstbDyadicExcess (j : ℕ) : ℝ :=
  rightLogExcessWindow 0 (2 ^ j) (bgstbLeftEndpoint (2 ^ (j + 1))) -
    rightLogExcessWindow 0 (2 ^ j) (bgstbLeftEndpoint (2 ^ j))

private theorem window_zero_eq_count (T σ : ℝ) :
    rightInclusiveWindow 0 T σ = rightInclusiveCount T σ := by
  unfold rightInclusiveWindow rightInclusiveCount realSum
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp [(mem_cutoff.mp hρ).2.1]

theorem bgstbEndpointCount_monotoneOn : MonotoneOn bgstbEndpointCount (Ioi 1) := by
  intro T hT U _ hTU
  have hL := Real.log_pos hT
  have hLU := Real.log_le_log (zero_lt_one.trans hT) hTU
  have hs : bgstbLeftEndpoint U ≤ bgstbLeftEndpoint T := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity : 0 < 2 * Real.log T)
      (mul_le_mul_of_nonneg_left hLU (by norm_num))
  exact ((rightInclusiveCount_antitone T) hs).trans
    (rightInclusiveCount_monotone_height _ hTU)

/-- Exact width of the dyadic horizontal interval. -/
theorem bgstb_dyadic_endpoint_gap {j : ℕ} (hj : 0 < j) :
    bgstbLeftEndpoint (2 ^ j) - bgstbLeftEndpoint (2 ^ (j + 1)) =
      1 / (2 * Real.log 2 * (j : ℝ) * (j + 1)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold bgstbLeftEndpoint bgstbHalfWidth
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The upper endpoint is inclusive; the open band is the exact remainder. -/
theorem bgstbDyadicExcess_exact {j : ℕ} (hj : 0 < j) :
    bgstbDyadicExcess j =
      (1 / (2 * Real.log 2 * (j : ℝ) * (j + 1))) * bgstbEndpointCount (2 ^ j) +
      rightLogExcessBandWindow 0 (2 ^ j) (bgstbLeftEndpoint (2 ^ (j + 1)))
        (bgstbLeftEndpoint (2 ^ j)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hg := bgstb_dyadic_endpoint_gap hj
  have hs : bgstbLeftEndpoint (2 ^ (j + 1)) ≤ bgstbLeftEndpoint (2 ^ j) :=
    sub_nonneg.mp (hg.symm ▸ (by positivity : 0 ≤ 1 / (2 * Real.log 2 * (j : ℝ) * (j + 1))))
  unfold bgstbDyadicExcess
  rw [rightLogExcessWindow_sub_exact _ _ _ _ hs, hg, window_zero_eq_count]

/-- The dyadic increment lies between its width times the endpoint counts
at two consecutive heights. -/
theorem bgstbDyadicExcess_sandwich {j : ℕ} (hj : 0 < j) :
    let h := 1 / (2 * Real.log 2 * (j : ℝ) * (j + 1))
    h * bgstbEndpointCount (2 ^ j) ≤ bgstbDyadicExcess j ∧
      bgstbDyadicExcess j ≤ h * bgstbEndpointCount (2 ^ (j + 1)) := by
  intro h
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hg := bgstb_dyadic_endpoint_gap hj
  have hs : bgstbLeftEndpoint (2 ^ (j + 1)) ≤ bgstbLeftEndpoint (2 ^ j) := by
    apply sub_nonneg.mp
    rw [hg]
    exact hh
  have hb := rightLogExcessWindow_sub_bounds 0 (2 ^ j) _ _ hs
  rw [hg, window_zero_eq_count, window_zero_eq_count] at hb
  exact ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left (rightInclusiveCount_monotone_height _
    (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j))) hh)⟩

/-- One sequence of fixed-height excess differences characterizes the
strong inclusive endpoint at all real heights. -/
theorem bgstb_endpoint_iff_dyadicExcess :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      (bgstbDyadicExcess =o[atTop] (fun j : ℕ => (2 : ℝ)^j / (j : ℝ)^2)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he := Real.exp_pos 1
  have cut (j : ℕ) (hj : 0 < j) : 0 ≤ bgstbDyadicExcess j := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    exact (mul_nonneg (by positivity) (rightInclusiveCount_nonneg _ _)).trans
      (bgstbDyadicExcess_sandwich hj).1
  constructor
  · intro hf
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hf
      (show 0 < ε * Real.log 2 * Real.exp 1 by positivity))
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    filter_upwards [hp.eventually (eventually_ge_atTop U), eventually_gt_atTop (0 : ℕ)]
      with j hUj hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hP : 0 < (2 : ℝ)^j := by positivity
    have hb := hU ((2 : ℝ)^(j+1)) (hUj.trans (pow_right_mono₀ (by norm_num) (Nat.le_succ j)))
    simp only [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
      bgstbEndpointCount, abs_of_pos (by positivity : 0 < (2 : ℝ)^(j+1) / Real.exp 1)] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (cut j hj), Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (bgstbDyadicExcess_sandwich hj).2.trans
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    rw [pow_succ]
    field_simp
    nlinarith [mul_pos hε hP]
  · intro hd
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hd
      (show 0 < ε / (8 * Real.log 2 * Real.exp 1) by positivity))
    filter_upwards [eventually_ge_atTop ((2 : ℝ)^K), eventually_gt_atTop (1 : ℝ)] with T hTK hT
    obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hT.le (by norm_num : (1 : ℝ) < 2)
    let j := k + 1
    have hj : 0 < j := Nat.succ_pos _
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hjp : 0 < (j : ℝ) := by linarith
    have hKj : K ≤ j := by
      by_contra! h
      have hpow : (2 : ℝ)^j ≤ (2 : ℝ)^K := pow_right_mono₀ (by norm_num) h.le
      linarith
    have h2T : (2 : ℝ)^j ≤ 2 * T := by
      dsimp [j]
      rw [pow_succ]
      linarith
    have hdj := hK j hKj
    simp only [Real.norm_eq_abs, abs_of_nonneg (cut j hj),
      abs_of_pos (by positivity : 0 < (2 : ℝ)^j / (j : ℝ)^2)] at hdj
    have hb := (bgstbDyadicExcess_sandwich hj).1.trans hdj
    have hc : bgstbEndpointCount (2 ^ j) ≤ ε * (T / Real.exp 1) := by
      rw [one_div_mul_eq_div] at hb
      have hx := (div_le_iff₀ (by positivity)).mp hb
      apply hx.trans
      calc
        _ = ε * ((2 : ℝ)^j) * ((j : ℝ) + 1) / (4 * Real.exp 1 * j) := by field_simp; ring
        _ ≤ ε * (2 * T) * (2 * (j : ℝ)) / (4 * Real.exp 1 * j) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2T hε.le) (by linarith)
            (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    simpa only [bgstbEndpointCount, Real.norm_eq_abs,
      abs_of_nonneg (rightInclusiveCount_nonneg _ _),
      abs_of_pos (div_pos (zero_lt_one.trans hT) he)] using
      (bgstbEndpointCount_monotoneOn hT (hT.trans hhi) hhi.le).trans hc

/-- Absolute excess one quarter-log unit to the right of the critical line
dominates the inclusive endpoint count. -/
theorem bgstbEndpointCount_le_quarterLogExcess {T : ℝ} (hT : 1 < T) :
    bgstbEndpointCount T ≤ 4 * Real.log T *
      rightLogExcessWindow 0 T (1 / 2 + 1 / (4 * Real.log T)) := by
  have hL := Real.log_pos hT
  have hgap : bgstbLeftEndpoint T - (1 / 2 + 1 / (4 * Real.log T)) = 1 / (4 * Real.log T) := by
    unfold bgstbLeftEndpoint bgstbHalfWidth
    ring
  have hb := rightInclusiveWindow_mul_gap_le 0 T _ _ (sub_nonneg.mp
    (hgap.symm ▸ (by positivity : 0 ≤ 1 / (4 * Real.log T))))
  rw [hgap, window_zero_eq_count, one_div_mul_eq_div] at hb
  simpa only [mul_comm, bgstbEndpointCount] using (div_le_iff₀ (by positivity)).mp hb

/-- A sufficient absolute-excess estimate for the strong endpoint. -/
theorem bgstb_endpoint_of_quarterLogExcess
    (hW : (fun T : ℝ => rightLogExcessWindow 0 T (1 / 2 + 1 / (4 * Real.log T))) =o[atTop]
      (fun T : ℝ => T / Real.log T)) :
    bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have he := Real.exp_pos 1
  filter_upwards [Asymptotics.isLittleO_iff.mp hW
    (show 0 < ε / (4 * Real.exp 1) by positivity), eventually_gt_atTop (1 : ℝ)] with T h hT
  have hL := Real.log_pos hT
  have ht := zero_lt_one.trans hT
  simp only [Real.norm_eq_abs, abs_of_nonneg (rightLogExcessWindow_nonneg _ _ _),
    abs_of_pos (div_pos ht hL)] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (rightInclusiveCount_nonneg _ _),
    Real.norm_eq_abs, abs_of_pos (div_pos ht he)]
  apply (bgstbEndpointCount_le_quarterLogExcess hT).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  field_simp

/-- The unconditional total count gives a bound of order `2^j/j` for the
complete difference at fixed height. -/
theorem bgstbDyadicExcess_one_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      bgstbDyadicExcess j ≤ C * ((2 : ℝ)^j / (j : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := exists_count_le_height_log
  refine ⟨C, hC, ?_⟩
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hp.eventually_ge_atTop 9, eventually_gt_atTop (0 : ℕ)] with j h9 hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl : (2 : ℝ)^j ≤ (2 : ℝ)^(j+1) := pow_right_mono₀ (by norm_num) (Nat.le_succ j)
  have ht := (rightInclusiveCount_le_count ((2 : ℝ)^(j+1)) (bgstbLeftEndpoint (2^(j+1)))).trans (hc _ (h9.trans hl))
  apply (bgstbDyadicExcess_sandwich hj).2.trans
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  <;> ring

/-- Split the fixed-height increment at the Ingham cutoff. Beyond this
cutoff every occurrence contributes exactly the dyadic width. -/
abbrev bgstbDyadicInghamCutoff (j : ℕ) : ℝ :=
  max (bgstbLeftEndpoint (2 ^ j)) (bgstbInghamCutoff (2 ^ j) (1 / 2))

def bgstbDyadicNearExcess (j : ℕ) : ℝ :=
  bgstbNearIncrement (2 ^ j) (bgstbLeftEndpoint (2 ^ (j + 1)))
    (bgstbLeftEndpoint (2 ^ j)) (bgstbDyadicInghamCutoff j)

def bgstbDyadicFarExcess (j : ℕ) : ℝ :=
  (1 / (2 * Real.log 2 * (j : ℝ) * (j + 1))) *
    rightInclusiveCount (2 ^ j) (bgstbDyadicInghamCutoff j)

theorem bgstbDyadicExcess_eq_near_add_far {j : ℕ} (hj : 0 < j) :
    bgstbDyadicExcess j = bgstbDyadicNearExcess j + bgstbDyadicFarExcess j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hg := bgstb_dyadic_endpoint_gap hj
  have hs : bgstbLeftEndpoint (2 ^ (j + 1)) ≤ bgstbLeftEndpoint (2 ^ j) := by
    apply sub_nonneg.mp
    rw [hg]
    positivity
  unfold bgstbDyadicExcess bgstbDyadicNearExcess bgstbDyadicFarExcess
  rw [bgstb_increment_near_add_far _ _ _ _ hs (le_max_left _ _), hg]

/-- Ingham alone gives a full factor of `j` beyond the target for the far
part at the original height. The constant is uniform in the dyadic index. -/
theorem bgstbDyadicFarExcess_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      bgstbDyadicFarExcess j ≤ C * ((2 : ℝ)^j / (j : ℝ)^3) := by
  obtain ⟨A, hA, hin⟩ := exists_bgstb_ingham_cutoff_bound
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨A / (2 * (Real.log 2)^2), by positivity, ?_⟩
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hp.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)]
    with j h2 hlog hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hcount := (rightInclusiveCount_antitone ((2 : ℝ)^j)
    (le_max_right (bgstbLeftEndpoint (2 ^ j)) (bgstbInghamCutoff (2 ^ j) (1 / 2)))).trans
    (hin _ h2 hlog (1 / 2) le_rfl)
  rw [show 2 * (1 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.log_pow] at hcount
  unfold bgstbDyadicFarExcess
  apply (mul_le_mul_of_nonneg_left hcount (by positivity)).trans
  calc
    _ = (A / (2 * (Real.log 2)^2) * ((2 : ℝ)^j / (j : ℝ)^3)) *
        ((j : ℝ) / (j + 1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem bgstbDyadicFarExcess_isLittleO :
    bgstbDyadicFarExcess =o[atTop] (fun j : ℕ => (2 : ℝ)^j / (j : ℝ)^2) := by
  obtain ⟨C, hC, hb⟩ := bgstbDyadicFarExcess_bound
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hb, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / ε),
    eventually_gt_atTop (0 : ℕ)] with j hj hjC hj0
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj0
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hf : 0 ≤ bgstbDyadicFarExcess j :=
    mul_nonneg (by positivity) (rightInclusiveCount_nonneg _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hf, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply hj.trans
  calc
    _ ≤ ((j : ℝ) * ε) * ((2 : ℝ)^j / (j : ℝ)^3) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hjC) (by positivity)
    _ = _ := by field_simp

/-- The outstanding decay at the dyadic endpoint lies entirely below the
Ingham cutoff. -/
theorem bgstb_endpoint_iff_dyadicNearExcess :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      (bgstbDyadicNearExcess =o[atTop] (fun j : ℕ => (2 : ℝ)^j / (j : ℝ)^2)) := by
  rw [bgstb_endpoint_iff_dyadicExcess]
  have he : bgstbDyadicExcess =ᶠ[atTop] bgstbDyadicNearExcess + bgstbDyadicFarExcess :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hj => bgstbDyadicExcess_eq_near_add_far hj
  constructor
  · intro h
    have hs : bgstbDyadicExcess - bgstbDyadicFarExcess =ᶠ[atTop] bgstbDyadicNearExcess := by
      filter_upwards [he] with j hj
      simpa only [Pi.sub_apply, Pi.add_apply] using sub_eq_iff_eq_add.mpr hj
    exact (h.sub bgstbDyadicFarExcess_isLittleO).congr' hs (Filter.EventuallyEq.rfl)
  · intro h
    exact (h.add bgstbDyadicFarExcess_isLittleO).congr' he.symm (Filter.EventuallyEq.rfl)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_iff_dyadicExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_iff_dyadicExcess

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_of_quarterLogExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_of_quarterLogExcess

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstbDyadicFarExcess_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstbDyadicFarExcess_bound

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.bgstb_endpoint_iff_dyadicNearExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bgstb_endpoint_iff_dyadicNearExcess

end RiemannResearch.Analysis.ActualZeroOrdinate
