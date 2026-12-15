/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMomentHaar
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.RunResidualWindow
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ShiftedXiKernel
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.RH.BurnolRadialJensen
import RiemannResearch.RH.BurnolZeroProductConvergence
import RiemannResearch.RH.BurnolNymanHardyRange
import RiemannResearch.RH.BurnolJensenHeight
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.LegalTailMeanCapacityMellin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# From finite prime moment blocks to normalized legal tail capacity

The center s tests the circle of squared Cayley radius 1 - 1/s. This choice
identifies disk membership with the exact single-zero Pareto Mellin obstruction.
The stage supremum is evaluated by the project's proof of Burnol's projection
formula (Theorem 1.2, https://arxiv.org/abs/math/9910055).

One successful center bounds the total negative log capacity by an absolutely
convergent real prime reading. The comparison uses both reflected copies of
each right zero in the full xi sum and permits zeros on the test circle.
The unbounded family of successful centers remains open.
-/

noncomputable section
open Set Metric Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.Analysis RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.ActualZeroOrdinate

open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur

def testRadius (s : ℕ) := Real.sqrt ((s : ℝ) ^ 2 - s)

def cayleyRadius (s : ℕ) := Real.sqrt (1 - 1 / (s : ℝ))

private theorem radius_bounds {s : ℕ} (hs : 3 ≤ s) :
    0 < testRadius s ∧ testRadius s < (s : ℝ) - 1 / 2 ∧
    0 < cayleyRadius s ∧ cayleyRadius s < 1 := by
  have h : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp : 0 < (s : ℝ) := by linarith
  have ha : 0 < (s : ℝ) ^ 2 - s := by nlinarith
  have hb : 0 < 1 - 1 / (s : ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  unfold testRadius cayleyRadius
  refine ⟨Real.sqrt_pos.mpr ha, ?_, Real.sqrt_pos.mpr hb, ?_⟩
  · exact (Real.sqrt_lt ha.le (by linarith)).mpr (by nlinarith)
  · exact (Real.sqrt_lt hb.le zero_le_one).mpr (by linarith [one_div_pos.mpr hp])

/-- The squared radius is chosen to test the exact single zero loss,
including its denominator, with equality on the boundary. -/
theorem disk_iff_loss {s : ℕ} (hs : 3 ≤ s) {z : ℂ} (hz : IsNontrivialZero z) :
    dist z (s : ℂ) < testRadius s ↔ 1 / (s : ℝ) < (2 * z.re - 1) / ‖z‖ ^ 2 := by
  have h : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp : 0 < (s : ℝ) := by linarith
  have hn : z ≠ 0 := by intro he; have := hz.2.1; simp [he] at this
  rw [← sq_lt_sq₀ dist_nonneg (radius_bounds hs).1.le,
    testRadius, Real.sq_sqrt (by nlinarith : 0 ≤ (s : ℝ) ^ 2 - s),
    div_lt_div_iff₀ hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)),
    dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
  constructor <;> intro hx <;> linarith only [hx]

theorem blocks_iff_factors {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) :
    Blocks s (testRadius s) d ↔ ∀ ρ : RightZero, cayleyRadius s ≤ factor ρ := by
  obtain ⟨hR, hRs, hr, _⟩ := radius_bounds hs
  have hp : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have he (ρ : RightZero) : dist (ρ:ℂ) (s : ℂ) < testRadius s ↔
      factor ρ < cayleyRadius s := by
    rw [disk_iff_loss hs ρ.property.1, Complex.sq_norm, ← one_sub_factorSq (rightZero_ne_zero ρ),
      ← sq_lt_sq₀ (factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)).le hr.le,
      factor_sq, cayleyRadius, Real.sq_sqrt (by
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (s : ℝ))).mpr hp.le))]
    constructor <;> intro h <;> linarith
  rw [blocks_iff hs hd hR hRs]
  constructor
  · intro h ρ
    exact le_of_not_gt fun hx => (h ρ ρ.property.1).not_gt ((he ρ).mpr hx)
  · intro h z hz
    by_contra! hin
    have hpos := (one_div_pos.mpr (by linarith : 0 < (s : ℝ))).trans ((disk_iff_loss hs hz).mp hin)
    have hhalf : 1 / 2 < z.re := by
      have hh := pos_of_mul_pos_left (show 0 < (2 * z.re - 1) * (‖z‖ ^ 2)⁻¹ by
        rwa [← div_eq_mul_inv]) (by positivity)
      linarith
    exact (h ⟨z, hz, hhalf⟩).not_gt ((he ⟨z, hz, hhalf⟩).mp hin)

theorem blocks_iff_jensen {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) :
    Blocks s (testRadius s) d ↔ jensenMean (cayleyRadius s) = 0 := by
  obtain ⟨_, _, hr, hr'⟩ := radius_bounds hs
  rw [blocks_iff_factors hs hd]
  constructor
  · intro h
    rw [jensenMean_eq_tsum_radialCharge hr hr']
    have hz (ρ : RightZero) : radialCharge (cayleyRadius s) ρ = 0 := by
      have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
      have hle := Real.log_nonpos (div_pos hr hp).le ((div_le_one hp).mpr (h ρ))
      rw [radialCharge, max_eq_left hle, mul_zero]
    simp [hz]
  · intro h ρ
    simpa using radius_div_le_factor_of_jensenMean_le hr hr' zero_lt_one
      (by rw [h, Real.log_one]) ρ

/-- Failure at one center gives the strict normalized Mellin ceiling
at the supremum of all legal stages. -/
theorem capacity_gap_of_failure {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d)
    (h : ¬ Blocks s (testRadius s) d) :
    (⨆ K, normalizedLegalTailMeanCapacity K) < 1 - 1 / (s : ℝ) := by
  obtain ⟨hR, hRs, _⟩ := radius_bounds hs
  rw [blocks_iff hs hd hR hRs] at h
  push Not at h
  obtain ⟨z, hz, hin⟩ := h
  have hx := (disk_iff_loss hs hz).mp hin
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz0 : z ≠ 0 := by intro h0; have := hz.2.1; simp [h0] at this
  have hpos := (one_div_pos.mpr hp).trans hx
  have hh := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz0))).mp hpos
  have hz1 : z ≠ 1 := by intro h1; have := hz.2.2; simp [h1] at this
  exact (ciSup_le (fun K => legalTailMeanCapacity_zero_gap K z (by linarith) hz1 hz.1)).trans_lt
    (sub_lt_sub_left hx 1)

/-- A cofinal set of successful centers kills the full logarithmic loss.
No bound on the gaps between the centers or their strides is assumed. -/
theorem saturation_iff_blocks :
    (⨆ K, normalizedLegalTailMeanCapacity K) = 1 ↔
      ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ d : ℕ, 0 < d ∧ Blocks s (testRadius s) d := by
  constructor
  · intro h M
    let s := M + 3
    refine ⟨s, by omega, by omega, 1, by decide, ?_⟩
    by_contra hb
    have hg := capacity_gap_of_failure (s := s) (by omega) (by decide : 0 < 1) hb
    rw [h] at hg
    linarith only [hg, show 0 ≤ 1 / (s : ℝ) by positivity]
  · intro h
    have hempty : IsEmpty RightZero := by
      constructor
      intro ρ
      have hp := sub_pos.mpr (factorSq_lt_one ρ.property.2)
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - factorSq ρ))
      obtain ⟨s, hs, hs3, d, hd, hb⟩ := h M
      have hle := (blocks_iff_factors hs3 hd).mp hb ρ
      have hlt : 1 / (s : ℝ) < 1 - factorSq ρ := by
        have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_iff₀ hsp, mul_comm]
        exact (div_lt_iff₀ hp).mp (hM.trans_le (Nat.cast_le.mpr hs))
      have hr := (radius_bounds hs3).2.2.1.le
      have hsq := (sq_le_sq₀ hr (hr.trans hle)).mpr hle
      have hsp : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      rw [factor_sq, cayleyRadius, Real.sq_sqrt (sub_nonneg.mpr
        ((div_le_one (by linarith : 0 < (s : ℝ))).mpr hsp))] at hsq
      linarith
    rw [Volterra.NymanRange.capacity_eq_product, productSq_eq_exp_neg_two_logarithmicZeroSum]
    simp [logarithmicZeroSum]

/-- The capacity criterion in terms of the centered samples of actual ordinates. -/
theorem saturation_iff_haar :
    (⨆ K, normalizedLegalTailMeanCapacity K) = 1 ↔
      ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ d : ℕ, 0 < d ∧ HaarBlocks s (testRadius s) d := by
  simp only [haar_blocks_iff, saturation_iff_blocks]

/-- An unconditional range using the verified shifted height certificate. -/
theorem blocks_through_481 {s d : ℕ} (hs : 3 ≤ s) (hu : s ≤ 481) (hd : 0 < d) :
    Blocks s (testRadius s) d := by
  rw [blocks_iff_jensen hs hd]
  obtain ⟨_, _, hr, hr'⟩ := radius_bounds hs
  apply jensenMean_zero_of_height (H := 21927 / 1000) (by norm_num) hr.le hr'
  · have ht : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hp : 1 / (481 : ℝ) ≤ 1 / (s : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hu)
    rw [cayleyRadius, Real.sq_sqrt (sub_nonneg.mpr
      ((div_le_one (by linarith : 0 < (s : ℝ))).mpr ht))]
    linarith
  · intro ρ
    by_contra! hh
    have hc := (PrimeRuns.simple_critical_through_21927_div_1000
      ⟨(ρ : ℂ), ρ.property.1⟩ hh).2
    exact (ne_of_gt ρ.property.2) hc

open ActualZeroHorizontalEnergy RealXiPrimeCountBudget ShiftedXiKernel XiPrimeDividedDifferences

/-- A lower bound using both members of the reflected kernel. -/
private theorem kernel_floor {q : ℝ} (hq : 1 / 2 ≤ q) (z : ActualZero) :
    1 / ((q + 1 / 2) ^ 2 + (z : ℂ).im ^ 2) ≤
      kernel q (((z : ℂ).re - 1 / 2) ^ 2) ((z : ℂ).im ^ 2) := by
  let d := (z : ℂ).re - 1 / 2
  let g := (z : ℂ).im
  have hd : -1 / 2 < d := by unfold d; linarith [z.property.2.1]
  have hd' : d < 1 / 2 := by unfold d; linarith [z.property.2.2]
  have hm : 0 < q - d := by linarith
  have hp : 0 < q + d := by linarith
  have hf {a : ℝ} (ha : 0 < a) (hu : a ≤ q + 1 / 2) :
      a / ((q + 1 / 2) ^ 2 + g ^ 2) ≤ a / (a ^ 2 + g ^ 2) :=
    div_le_div_of_nonneg_left ha.le (by positivity)
      (by linarith only [pow_le_pow_left₀ ha.le hu 2])
  apply le_of_mul_le_mul_left _ (show 0 < 2 * q by linarith)
  change _ ≤ 2 * q * kernel q (d ^ 2) (g ^ 2)
  rw [← kernel_pair q d g hm hp]
  refine le_trans ?_ (add_le_add (hf hm (by linarith)) (hf hp (by linarith)))
  rw [← add_div]
  dsimp [g]
  exact le_of_eq (by ring)

private def asZero : RightZero ↪ ActualZero where
  toFun ρ := ⟨ρ.1, ρ.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)

private theorem kernel_budget {q : ℝ} (hq : 1 / 2 ≤ q) (F : Finset RightZero) :
    2 * ∑ ρ ∈ F, weightedKernel q (asZero ρ) ≤ primeReading q := by
  classical
  let P := F.map asZero
  let Q := P.map oneSubEquiv.toEmbedding
  have hr (z : ActualZero) (hz : z ∈ P) : 1 / 2 < (z : ℂ).re := by
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp hz
    exact ρ.property.2
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun z hp hm => by
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hm
    have him := congrArg (fun v : ActualZero => (v : ℂ).re) he
    change (1 - (w : ℂ)).re = (z : ℂ).re at him
    rw [Complex.sub_re, Complex.one_re] at him
    linarith [hr z hp, hr w hw]
  have hn (z : ActualZero) : 0 ≤ weightedKernel q z :=
    mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (kernel_floor hq z))
  have ht := (weightedKernel_summable hq).sum_le_tsum (P ∪ Q) (fun z _ => hn z)
  have hsymm (z : ActualZero) : weightedKernel q (oneSubEquiv z) = weightedKernel q z := by
    rw [weightedKernel, weightedKernel, oneSub_mult, oneSub_coe]
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_sq, Complex.sub_re, Complex.one_re]
    rw [show (1 - (z : ℂ).re - 1 / 2) ^ 2 = ((z : ℂ).re - 1 / 2) ^ 2 by ring]
  have heq : (∑ z ∈ Q, weightedKernel q z) = ∑ z ∈ P, weightedKernel q z :=
    (Finset.sum_map P oneSubEquiv.toEmbedding (weightedKernel q)).trans
      (Finset.sum_congr rfl (fun z _ => hsymm z))
  rw [Finset.sum_union hdis, heq, ← two_mul, weightedKernel_tsum hq] at ht
  rw [← xiReading_eq_primeReading hq, ← Finset.sum_map F asZero (weightedKernel q)]
  exact ht

private theorem log_factor_height (ρ : RightZero) :
    2 * Real.log (1 / factor ρ) * (ρ : ℂ).im ^ 2 ≤ 1 := by
  have hf := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have ha := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 / factor ρ) ^ 2)
  rw [Real.log_pow, div_pow, one_pow, factor_sq, Nat.cast_ofNat] at ha
  have hm : 0 < Complex.normSq (1 - (ρ : ℂ)) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (rightZero_ne_one ρ).symm)
  have hle : 1 / factorSq ρ - 1 ≤ 1 / Complex.normSq (1 - (ρ : ℂ)) := by
    rw [factorSq, one_div_div, div_sub_one hm.ne', div_le_div_iff_of_pos_right hm]
    rw [normSq_one_sub]
    linarith [ρ.property.1.2.2]
  refine (mul_le_mul_of_nonneg_right (ha.trans hle) (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_one hm, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_mul_neg]
  nlinarith [sq_nonneg (1 - (ρ : ℂ)).re]

private theorem log_radius_cost {s : ℕ} (hs : 3 ≤ s) :
    2 * Real.log (1 / cayleyRadius s) * ((s : ℝ) - 1) ≤ 1 := by
  have hr := (radius_bounds hs).2.2.1
  have hp : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have ha := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 / cayleyRadius s) ^ 2)
  rw [Real.log_pow, div_pow, one_pow, cayleyRadius,
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by linarith : 0 < (s : ℝ))).mpr hp.le)),
    Nat.cast_ofNat] at ha
  apply le_trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp.le))
  have hsp : (s : ℝ) ≠ 0 := by linarith
  have hsm : (s : ℝ) - 1 ≠ 0 := by linarith
  exact le_of_eq (by field_simp; ring)

def node (s : ℕ) : ℝ := Real.sqrt ((s : ℝ) - 1) - 1 / 2

private theorem node_ok {s : ℕ} (hs : 3 ≤ s) : 1 / 2 ≤ node s := by
  have hp : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have he : 1 ≤ Real.sqrt ((s : ℝ) - 1) :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  unfold node
  linarith

def cappedCharge (s : ℕ) (ρ : RightZero) : ℝ :=
  (zeroMult ρ : ℝ) * min (Real.log (1 / factor ρ)) (Real.log (1 / cayleyRadius s))

private theorem capped_le {s : ℕ} (hs : 3 ≤ s) (ρ : RightZero) :
    cappedCharge s ρ ≤ weightedKernel (node s) (asZero ρ) := by
  have hp : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  let l := min (Real.log (1 / factor ρ)) (Real.log (1 / cayleyRadius s))
  have ha := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show l ≤ Real.log (1 / factor ρ) from min_le_left _ _)
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)).trans (log_factor_height ρ)
  have hb := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show l ≤ Real.log (1 / cayleyRadius s) from min_le_right _ _)
      (by norm_num : (0 : ℝ) ≤ 2)) (show 0 ≤ (s : ℝ) - 1 by linarith)).trans (log_radius_cost hs)
  unfold cappedCharge weightedKernel
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (kernel_floor (node_ok hs) (asZero ρ)))
    (Nat.cast_nonneg _)
  rw [node, sub_add_cancel, Real.sq_sqrt (by linarith : 0 ≤ (s : ℝ) - 1)]
  change l ≤ 1 / ((s : ℝ) - 1 + (ρ : ℂ).im ^ 2)
  rw [le_div_iff₀ (by linarith [sq_nonneg (ρ : ℂ).im] : 0 < (s : ℝ) - 1 + (ρ : ℂ).im ^ 2)]
  linarith only [ha, hb]

theorem capped_bound {s : ℕ} (hs : 3 ≤ s) :
    2 * (∑' ρ : RightZero, cappedCharge s ρ) ≤ primeReading (node s) := by
  have hh (F : Finset RightZero) : 2 * ∑ ρ ∈ F, cappedCharge s ρ ≤ primeReading (node s) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ρ _ => capped_le hs ρ))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (kernel_budget (node_ok hs) F)
  by_cases h : Summable (cappedCharge s)
  · have ht : Tendsto (fun F : Finset RightZero => ∑ ρ ∈ F, cappedCharge s ρ) atTop
        (𝓝 (∑' ρ : RightZero, cappedCharge s ρ)) := h.hasSum
    exact le_of_tendsto (ht.const_mul (2 : ℝ)) (Eventually.of_forall hh)
  · rw [tsum_eq_zero_of_not_summable h]
    simpa using hh ∅

/-- Exact log loss split at the radius belonging to a single prime test. -/
theorem log_capacity_split {s : ℕ} (hs : 3 ≤ s) :
    - Real.log (⨆ K, normalizedLegalTailMeanCapacity K) =
      2 * jensenMean (cayleyRadius s) + 2 * (∑' ρ : RightZero, cappedCharge s ρ) := by
  obtain ⟨_, _, hr, hr'⟩ := radius_bounds hs
  rw [Volterra.NymanRange.capacity_eq_product, productSq_eq_exp_neg_two_logarithmicZeroSum,
    Real.log_exp]
  have h : logarithmicZeroSum - jensenMean (cayleyRadius s) =
      ∑' ρ : RightZero, cappedCharge s ρ := logarithmicZeroSum_sub_jensenMean hr hr'
  linarith

/-- One successful center bounds the entire capacity loss by a single
absolutely convergent real prime reading. -/
theorem capacity_lower_of_blocks {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d)
    (hb : Blocks s (testRadius s) d) :
    Real.exp (-primeReading (node s)) ≤ ⨆ K, normalizedLegalTailMeanCapacity K := by
  have hp : 0 < ⨆ K, normalizedLegalTailMeanCapacity K := by
    rw [Volterra.NymanRange.capacity_eq_product]
    exact productSq_pos
  rw [← Real.le_log_iff_exp_le hp]
  have he := log_capacity_split hs
  rw [(blocks_iff_jensen hs hd).mp hb] at he
  linarith only [he, capped_bound hs]

private theorem weighted_nonneg {q : ℝ} (hq : 1 / 2 ≤ q) (z : ActualZero) :
    0 ≤ weightedKernel q z :=
  mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (kernel_floor hq z))

private theorem weighted_vanish (z : ActualZero) :
    Tendsto (fun q => weightedKernel q z) atTop (𝓝 0) := by
  let g := (z : ℂ).im
  let d := (z : ℂ).re - 1 / 2
  let A (q : ℝ) := g ^ 2 + q ^ 2 - d ^ 2
  have hA : Tendsto A atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + d ^ 2), eventually_ge_atTop (1 : ℝ)] with q hb hq
    unfold A
    nlinarith [sq_nonneg g]
  have hv : Tendsto (fun q => (zeroMult (z : ℂ) : ℝ) * (A q)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hA).const_mul (zeroMult (z : ℂ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with q hq
    exact weighted_nonneg hq z
  · filter_upwards [hA.eventually (eventually_gt_atTop 0)] with q hq
    unfold weightedKernel
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change A q / (A q ^ 2 + 4 * g ^ 2 * d ^ 2) ≤ (A q)⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) hq, one_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)

/-- The single real prime reading tends to zero independently of the
capacity hypothesis. The majorant is the summable kernel at a fixed shift. -/
theorem reading_vanish : Tendsto primeReading atTop (𝓝 0) := by
  have he : primeReading =ᶠ[atTop] (fun q => ∑' z : ActualZero, weightedKernel q z) := by
    filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with q hq
    rw [← xiReading_eq_primeReading hq, xiReading, weightedKernel_tsum hq]
  apply (tendsto_congr' he).mpr
  have h : Tendsto (fun q => ∑' z : ActualZero, weightedKernel q z)
      atTop (𝓝 (∑' _ : ActualZero, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (weightedKernel_summable (q := 1 / 2) le_rfl)
    · exact weighted_vanish
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq z
      rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg (by linarith) z)]
      exact sub_nonneg.mp (pairCharge_nonneg le_rfl (by linarith : 1 ≤ q - 1 / 2) z)
  simpa using h

#print axioms blocks_iff_jensen

#print axioms saturation_iff_blocks

#print axioms saturation_iff_haar

#print axioms capacity_gap_of_failure

#print axioms blocks_through_481

#print axioms log_capacity_split

#print axioms capacity_lower_of_blocks

#print axioms reading_vanish

end RiemannResearch.RH.Burnol.PrimeMomentCapacity
