import RiemannResearch.Analysis.TwinMellinMargin
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# The extended limsup in TP-06 paper 3101

A single pair has a polynomial-size contribution at its logarithmic order.
The exactly compensated criterion is unconditional. For the original score,
the linear coefficient estimate is kept separate from arithmetic positivity.
See TwinMellinLimsup.md for the analytic argument and the outstanding step.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.TwinMellinMargin

/-- Finite upper bound from the decreasing Stirling sequence. -/
theorem factorial_exp_le (j : ℕ) (hj : 1 ≤ j) :
    ((2 * j).factorial : ℝ) * Real.exp (2 * (j : ℝ)) ≤
      6 * Real.sqrt j * (2 * (j : ℝ)) ^ (2 * j) := by
  have hseq : Stirling.stirlingSeq (2 * j) ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨n, hn⟩ : ∃ n, 2 * j = n.succ := ⟨2 * j - 1, by omega⟩
    rw [hn]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have hb : Stirling.stirlingSeq (2 * j) ≤ 3 := by
    refine hseq.trans ?_
    rw [Stirling.stirlingSeq_one, div_le_iff₀ (by positivity)]
    have hs : 1 ≤ Real.sqrt 2 := by norm_num
    linarith [Real.exp_one_lt_d9]
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  rw [Stirling.stirlingSeq] at hb
  push_cast at hb
  have hs : Real.sqrt (2 * (2 * (j : ℝ))) = 2 * Real.sqrt j := by
    rw [show 2 * (2 * (j : ℝ)) = 2 ^ 2 * (j : ℝ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hs, div_le_iff₀ (by positivity), div_pow] at hb
  have he : Real.exp (2 * (j : ℝ)) = Real.exp 1 ^ (2 * j) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [he]
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
  linarith only [hb]

/-- Lower bound for one pair, uniform in the fractional part of log n. -/
theorem large_contribution {j n : ℕ} (hj : 1 ≤ j) (h : Twin n)
    (ha : (j : ℝ) ≤ Real.log n) (hb : Real.log n < (j : ℝ) + 1) :
    (j : ℝ) * Real.sqrt j / 54 ≤ moment j mass := by
  obtain ⟨hmem, _⟩ := log_band hj h ha hb
  have hn : 0 < (n : ℝ) := by exact_mod_cast h.1.pos
  have hp : (n : ℝ)^2 ≤ 9 * Real.exp (2 * (j : ℝ)) := by
    have hu : (n : ℝ) ≤ 3 * Real.exp j := by
      calc
        _ = Real.exp (Real.log n) := (Real.exp_log hn).symm
        _ ≤ Real.exp ((j : ℝ) + 1) := Real.exp_le_exp.mpr hb.le
        _ = Real.exp 1 * Real.exp j := by rw [Real.exp_add, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
    rw [two_mul, Real.exp_add, ← sq]
    calc
      _ ≤ (3 * Real.exp (j : ℝ))^2 := by gcongr
      _ = _ := by ring
  have hd : ((2*j).factorial : ℝ) * (n : ℝ)^2 ≤
      54 * Real.sqrt j * (2 * (j : ℝ)) ^ (2*j) := by
    calc
      _ ≤ ((2*j).factorial : ℝ) * (9 * Real.exp (2 * (j : ℝ))) := by gcongr
      _ = 9 * (((2*j).factorial : ℝ) * Real.exp (2 * (j : ℝ))) := by ring
      _ ≤ 9 * (6 * Real.sqrt j * (2 * (j : ℝ)) ^ (2*j)) := by
        exact mul_le_mul_of_nonneg_left (factorial_exp_le j hj) (by norm_num)
      _ = _ := by ring
  have hm : (j : ℝ)^2 ≤ mass n := by
    rw [mass, if_pos h, sq]
    exact mul_le_mul ha (ha.trans (Real.log_le_log hn (by push_cast; linarith)))
      (by positivity) ((Nat.cast_nonneg _).trans ha)
  refine le_trans ?_ (single_le_sum (f := fun m => weight j m * mass m)
    (fun m _ => mass_nonneg j m) hmem)
  rw [weight, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((j : ℝ) * Real.sqrt j / 54) *
        (54 * Real.sqrt j * (2 * (j : ℝ)) ^ (2*j)) := by gcongr
    _ = (2 * (j : ℝ)) ^ (2*j) * (j : ℝ)^2 := by
      have hs := Real.sq_sqrt (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linear_combination (j : ℝ) * (2 * (j : ℝ)) ^ (2*j) * hs
    _ ≤ _ := by gcongr

/-- The order can be forced past any bound with no density assumption. -/
theorem cofinal_large (h : {n | Twin n}.Infinite) (B : ℕ) :
    ∃ j > B, (j : ℝ) * Real.sqrt j / 54 ≤ moment j mass := by
  obtain ⟨p, hp, hgt⟩ := h.exists_gt ⌊Real.exp ((B+1 : ℕ) : ℝ)⌋₊
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (show Twin p from hp).1.pos
  have hlog : ((B+1 : ℕ) : ℝ) ≤ Real.log p := by
    have hh : Real.exp ((B+1 : ℕ) : ℝ) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
    exact ((Real.lt_log_iff_exp_lt hpos).mpr hh).le
  have hj : B+1 ≤ ⌊Real.log p⌋₊ := Nat.le_floor hlog
  exact ⟨_, hj, large_contribution (by omega) hp
    (Nat.floor_le ((Nat.cast_nonneg _).trans hlog)) (Nat.lt_floor_add_one _)⟩

/-- Absolute error on the scale of a single pair is allowed here. -/
theorem robust_iff (a : ℕ → ℝ)
    (ha : ∀ᶠ j in atTop, |a j - (moment j centered + moment j linear)| ≤
      (j : ℝ) * Real.sqrt j / 216) :
    {n | Twin n}.Infinite ↔
      ∀ B : ℕ, ∃ j > B, (j : ℝ) * Real.sqrt j / 108 ≤ a j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ha
  constructor
  · intro h B
    obtain ⟨j, hj, hl⟩ := cofinal_large h (max B J)
    have he := hJ j (by omega)
    rw [moment_split, abs_le] at he
    exact ⟨j, by omega, by linarith [show 0 ≤ (j : ℝ) * Real.sqrt j by positivity]⟩
  · intro h
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨j, hj, hl⟩ := h (max B J)
    have he := hJ j (by omega)
    rw [moment_split, abs_le] at he
    have hj' : 0 < j := by omega
    have hm : 0 < moment j mass := by
      linarith [show 0 < (j : ℝ) * Real.sqrt j by positivity]
    obtain ⟨p, hp, ht⟩ := witness hm
    have := (mem_Ioc.mp hp).1
    exact ⟨p, ht, by omega⟩

def scale (j : ℕ) : ℝ := (4 / 25 : ℝ) ^ j

def ratio (j : ℕ) : ℝ := (score j - threshold j) / scale j

def linearRatio (j : ℕ) : ℝ := deficit j / scale j

def upperLimit : EReal := limsup (fun j => (ratio j : EReal)) atTop

theorem ratio_balance (j : ℕ) :
    ratio j = moment j mass / scale j - linearRatio j := by
  rw [ratio, balance, sub_div, linearRatio]

theorem ratio_lower (j : ℕ) : -linearRatio j ≤ ratio j := by
  have hm : 0 ≤ moment j mass := sum_nonneg fun n _ => mass_nonneg j n
  have hs : 0 < scale j := by unfold scale; positivity
  rw [ratio_balance]
  linarith [div_nonneg hm hs.le]

theorem no_pairs_eventually (h : ¬ {n | Twin n}.Infinite) :
    ∀ᶠ j in atTop, moment j mass = 0 := by
  rw [Set.infinite_iff_exists_gt] at h
  push Not at h
  obtain ⟨N, hN⟩ := h
  filter_upwards [eventually_ge_atTop N] with j hj
  refine sum_eq_zero fun n hn => ?_
  have hne : ¬ Twin n := by
    intro ht
    exact (not_lt_of_ge ((hN n ht).trans hj)) (mem_Ioc.mp hn).1
  simp [mass, hne]

theorem finite_limit (hd : Tendsto linearRatio atTop (𝓝 (6 / 5)))
    (h : ¬ {n | Twin n}.Infinite) :
    Tendsto ratio atTop (𝓝 (-(6 / 5))) := by
  refine hd.neg.congr' ?_
  filter_upwards [no_pairs_eventually h] with j hj
  simp [ratio_balance, hj]

/-- A bounded normalized linear term suffices for divergence on a subsequence. -/
theorem infinite_limit (h : {n | Twin n}.Infinite) {C : ℝ}
    (hd : ∀ᶠ j in atTop, linearRatio j ≤ C) : upperLimit = ⊤ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hd
  apply top_unique
  refine le_of_tendsto EReal.tendsto_coe_atTop (Eventually.of_forall fun x => ?_)
  rw [upperLimit, limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun N => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (54 * (x + C))
  obtain ⟨j, hj, hl⟩ := cofinal_large h (max K (max J N))
  refine le_iSup_of_le j (le_iSup_of_le (show j ≥ N by omega) ?_)
  apply EReal.coe_le_coe_iff.mpr
  rw [ratio_balance]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hs : 1 ≤ Real.sqrt j := Real.one_le_sqrt.mpr hj1
  have hjK : (K : ℝ) ≤ j := by exact_mod_cast (show K ≤ j by omega)
  have hm : 0 ≤ moment j mass := sum_nonneg fun n _ => mass_nonneg j n
  have he : moment j mass ≤ moment j mass / scale j := by
    apply (le_div_iff₀ (by unfold scale; positivity)).2
    exact mul_le_of_le_one_right hm (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4/25) (by norm_num))
  have hu := hJ j (by omega)
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

/-- The strict inequality of paper 3101, with the linear estimate exposed. -/
theorem strict_iff (hd : Tendsto linearRatio atTop (𝓝 (6 / 5))) :
    ((-(6 / 5) : ℝ) : EReal) < upperLimit ↔ {n | Twin n}.Infinite := by
  constructor
  · intro hs
    by_contra h
    have he : upperLimit = ((-(6 / 5) : ℝ) : EReal) :=
      (EReal.tendsto_coe.mpr (finite_limit hd h)).limsup_eq
    exact (ne_of_lt hs) he.symm
  · intro h
    rw [infinite_limit h (hd.eventually (Iio_mem_nhds (show (6 / 5 : ℝ) < 2 by norm_num)) |>.mono
      fun _ hx => le_of_lt hx)]
    exact EReal.coe_lt_top _

/-- Rescaling for the contribution of the pole at s = -4. -/
def secondRatio (j : ℕ) : ℝ :=
  (linearRatio j - 6 / 5) / (25 / 36 : ℝ)^j

theorem second_identity (j : ℕ) :
    linearRatio j = 6 / 5 + secondRatio j * (25 / 36 : ℝ)^j := by
  rw [secondRatio, div_mul_cancel₀ _ (by positivity)]
  ring

theorem linear_limit (hd : Tendsto secondRatio atTop (𝓝 (-(13 / 3)))) :
    Tendsto linearRatio atTop (𝓝 (6 / 5)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 25 / 36)
    (by norm_num)
  have hl := (hd.mul hp).const_add (6 / 5 : ℝ)
  rw [mul_zero, add_zero] at hl
  exact hl.congr (fun j => (second_identity j).symm)

/-- Pointwise strictness is compatible with the limiting equality. -/
theorem pointwise_gain (hd : Tendsto secondRatio atTop (𝓝 (-(13 / 3)))) :
    ∀ᶠ j in atTop, -(6 / 5) < ratio j ∧
      -(6 / 5) + 4 * (25 / 36 : ℝ)^j ≤ ratio j := by
  have hu : ∀ᶠ j in atTop, secondRatio j < -4 :=
    hd.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hu] with j hj
  have hp : 0 < (25 / 36 : ℝ)^j := by positivity
  have hh := mul_lt_mul_of_pos_right hj hp
  constructor <;> linarith [ratio_lower j, second_identity j]

theorem pointwise_and_limit (hd : Tendsto secondRatio atTop (𝓝 (-(13 / 3))))
    (h : ¬ {n | Twin n}.Infinite) :
    (∀ᶠ j in atTop, -(6 / 5) < ratio j) ∧ upperLimit = ((-(6 / 5) : ℝ) : EReal) :=
  ⟨(pointwise_gain hd).mono fun _ hj => hj.1,
    (EReal.tendsto_coe.mpr (finite_limit (linear_limit hd) h)).limsup_eq⟩


/-- The pole at -5 fixes the next, much smaller, scale. -/
def thirdRatio (j : ℕ) : ℝ :=
  (secondRatio j + 13 / 3) / (36 / 49 : ℝ)^j

def cut (c : ℝ) (j : ℕ) : ℝ :=
  -(6 / 5) + 13 / 3 * (25 / 36 : ℝ)^j - c * (25 / 49 : ℝ)^j

theorem third_identity (j : ℕ) :
    secondRatio j = -(13 / 3) + thirdRatio j * (36 / 49 : ℝ)^j := by
  rw [thirdRatio, div_mul_cancel₀ _ (by positivity)]
  ring

theorem second_limit (hd : Tendsto thirdRatio atTop (𝓝 (90 / 7))) :
    Tendsto secondRatio atTop (𝓝 (-(13 / 3))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 36 / 49)
    (by norm_num)
  have hl := (hd.mul hp).const_add (-(13 / 3) : ℝ)
  rw [mul_zero, add_zero] at hl
  exact hl.congr (fun j => (third_identity j).symm)

theorem cut_balance (c : ℝ) (j : ℕ) :
    ratio j - cut c j = moment j mass / scale j +
      (c - thirdRatio j) * (25 / 49 : ℝ)^j := by
  rw [ratio_balance, second_identity, third_identity, cut,
    show (25 / 49 : ℝ)^j = (36 / 49 : ℝ)^j * (25 / 36 : ℝ)^j by
      rw [← mul_pow]; norm_num]
  ring

/-- On the easy side, every sufficiently large index passes. -/
theorem easy_side (hd : Tendsto thirdRatio atTop (𝓝 (90 / 7))) {c : ℝ}
    (hc : 90 / 7 < c) : ∀ᶠ j in atTop, cut c j < ratio j := by
  have hu : ∀ᶠ j in atTop, thirdRatio j < c := hd.eventually (Iio_mem_nhds hc)
  filter_upwards [hu] with j hj
  have hm : 0 ≤ moment j mass := sum_nonneg fun n _ => mass_nonneg j n
  have hs : 0 < scale j := by unfold scale; positivity
  rw [← sub_pos, cut_balance]
  exact add_pos_of_nonneg_of_pos (div_nonneg hm hs.le)
    (mul_pos (sub_pos.mpr hj) (by positivity))

/-- On the hard side, one successful index already locates a pair. -/
theorem cut_locate {c : ℝ} {j : ℕ} (hc : c < thirdRatio j)
    (hj : cut c j ≤ ratio j) : ∃ p ∈ band j, Twin p := by
  apply witness (j := j)
  have he := sub_nonneg.mpr hj
  rw [cut_balance] at he
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hc)
    (show (0 : ℝ) < (25 / 49 : ℝ)^j by positivity)
  have hp : 0 < moment j mass / scale j := by linarith
  rw [lt_div_iff₀ (by unfold scale; positivity), zero_mul] at hp
  exact hp

theorem cut_limit (c : ℝ) : Tendsto (cut c) atTop (𝓝 (-(6 / 5))) := by
  have hx := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 25 / 36)
    (by norm_num)
  have hy := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 25 / 49)
    (by norm_num)
  have hl := ((hx.const_mul (13 / 3 : ℝ)).const_add (-(6 / 5) : ℝ)).sub (hy.const_mul c)
  rw [mul_zero, mul_zero, add_zero, sub_zero] at hl
  exact hl

/-- A vanishing correction suffices. Obtaining these crossings is open. -/
theorem hard_side (hd : Tendsto thirdRatio atTop (𝓝 (90 / 7))) {c : ℝ}
    (hc : c < 90 / 7) :
    (∀ B : ℕ, ∃ j > B, cut c j ≤ ratio j) ↔ {n | Twin n}.Infinite := by
  constructor
  · intro h
    have he : ∀ᶠ j in atTop, c < thirdRatio j := hd.eventually (Ioi_mem_nhds hc)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨j, hj, hx⟩ := h (max B N)
    obtain ⟨p, hp, ht⟩ := cut_locate (hN j (by omega)) hx
    have := (mem_Ioc.mp hp).1
    exact ⟨p, ht, by omega⟩
  · intro h B
    have hu : ∀ᶠ j in atTop, linearRatio j < 2 :=
      (linear_limit (second_limit hd)).eventually (Iio_mem_nhds (by norm_num))
    have ht := infinite_limit h (C := 2) (hu.mono fun _ hx => hx.le)
    have he : ∀ᶠ j in atTop, cut c j < 0 :=
      (cut_limit c).eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    by_contra! hf
    have hle : upperLimit ≤ ((0 : ℝ) : EReal) := by
      rw [upperLimit, limsup_eq_iInf_iSup_of_nat]
      refine iInf_le_of_le (max (B+1) N) (iSup_le fun j => iSup_le fun hj => ?_)
      exact EReal.coe_le_coe_iff.mpr ((hf j (by omega)).trans (hN j (by omega))).le
    exact (not_le_of_gt (EReal.coe_lt_top 0)) (ht ▸ hle)

end RiemannResearch.Analysis.TwinMellinMargin
