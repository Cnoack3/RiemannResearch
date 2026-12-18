/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact least eventual stride under RH

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#threshold
and #squares. It suffices to keep all perfect squares in the difference
between the full and the prime-only coefficient. A lower bound replaces
the asymptotic expansion. Equality of the competing geometric bases is
excluded by parity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ArithmeticFunction
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.FactorialPrimeMomentTail
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
open RiemannResearch.Analysis.ActualZeroReciprocalConstant

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

private theorem stride_square_term (s k n : ℕ) :
    term s k (n^2) = (2:ℝ)^k * term (2*s) k n := by
  rw [term, term, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_pow, pow_mul]
  ring

/-- The prime-only head misses every perfect square, including squares of
higher prime powers. This lower bound holds for any finite cutoff. -/
theorem prime_square_lower {s : ℕ} (hs : 3 ≤ s) (k X : ℕ) :
    (2:ℝ)^k * (1/(((2*s : ℕ):ℝ)-1)^(k+1) - fullCoefficient (2*s) k) ≤
      pureCoefficient s k X - fullCoefficient s k := by
  let P := (Finset.range (X+1)).filter Nat.Prime
  have hu : (∑ p ∈ P, term s k p) + 2^k * ∑' n : ℕ, term (2*s) k n ≤
      ∑' n : ℕ, term s k n := by
    have ht := ((term_summable (s := 2*s) (by omega) k).hasSum.tendsto_sum_nat.const_mul
      ((2:ℝ)^k)).const_add (∑ p ∈ P, term s k p)
    apply le_of_tendsto ht
    refine Eventually.of_forall fun N => ?_
    let S := (Finset.range N).image (fun n : ℕ => n^2)
    have hd : Disjoint P S := by
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hp'
      exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2) (Finset.mem_filter.mp hp).2
    have hS : ∑ u ∈ S, term s k u = 2^k * ∑ n ∈ Finset.range N, term (2*s) k n := by
      unfold S
      rw [Finset.sum_image, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun n _ => stride_square_term s k n
      · exact fun _ _ _ _ h => (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h
    have hh := (term_summable hs k).sum_le_tsum (P ∪ S) (fun n _ => term_nonneg s k n)
    rw [Finset.sum_union hd, hS] at hh
    exact hh
  unfold pureCoefficient fullCoefficient
  unfold P at hu
  linarith only [hu]

private theorem stride_poles_empty (hRH : RiemannHypothesis) {s : ℕ} {R : ℝ}
    (hR : R ^ 2 ≤ ((s:ℝ)-1/2)^2 + 1) : poles s R = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz',hd⟩ := (mem_poles _ _ _).mp hz
  have hi : 20 < z.im ^ 2 := twenty_lt_ordinate_sq ⟨z,hz'⟩
  have h := (pow_le_pow_left₀ dist_nonneg hd 2).trans hR
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero,
    RH_implies_on_line hRH hz'] at h
  linarith only [h, hi]

/-- At the radius of the square pole the full coefficient is negligible.
The extra unit in squared radius uses the certified height exclusion. -/
theorem full_small_at_square_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ (s:ℝ)-1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, |fullCoefficient s k| * b^(k+1) < ε := by
  let R := Real.sqrt (((s:ℝ)-1/2)^2+1)
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hR : 0 < R := by unfold R; positivity
  have heq : R^2 = ((s:ℝ)-1/2)^2+1 := Real.sq_sqrt (by positivity)
  have hRs : R < (s:ℝ) := by nlinarith
  have hbr : b < R := hb'.trans_lt (by nlinarith)
  have hq := div_pos hb hR
  obtain ⟨C,hC⟩ := bound hR hRs
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le
    ((div_lt_one hR).mpr hbr)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hx := expansion hs R k
  rw [stride_poles_empty hRH heq.le, Finset.sum_empty, add_zero] at hx
  have hc := hC k
  rw [← hx, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hR] at hc
  calc
    _ = |fullCoefficient s k| * R^(k+1) * (b/R)^(k+1) := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hR.ne']
    _ ≤ C * (b/R)^(k+1) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ < ε := hN (k+1) (by omega)

/-- Any fixed constant below one half works. In particular the finite
prime reading is eventually strictly smaller than one at each center. -/
theorem deficit_square_lower_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s)
    {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ k : ℕ in atTop, c < deficit s ((s:ℝ)-1/2) k := by
  let b := (s:ℝ)-1/2
  let ε := (1/2-c)/2
  have he : 0 < ε := by unfold ε; linarith
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < b := by unfold b; linarith
  have heq : ((2*s : ℕ):ℝ)-1 = 2*b := by unfold b; push_cast; ring
  have hh := full_small_at_square_RH hRH (show 3 ≤ 2*s by omega)
    (mul_pos (by norm_num : (0:ℝ)<2) hb) (by linarith only [heq]) he
  filter_upwards [hh, full_small_at_square_RH hRH hs hb le_rfl he] with k hk hk'
  have hu := mul_le_mul_of_nonneg_right (prime_square_lower hs k (ratioCutoff s k))
    (pow_nonneg hb.le (k+1))
  rw [heq, mul_pow, pow_succ (2:ℝ)] at hu
  have hhalf : (2:ℝ)^k * (1 / (2^k * 2 * b^(k+1))) * b^(k+1) = 1/2 := by
    field_simp
  rw [mul_sub, sub_mul, hhalf] at hu
  have ha := (mul_le_mul_of_nonneg_right (le_abs_self (fullCoefficient (2*s) k))
    (pow_nonneg (by positivity : 0 ≤ 2*b) (k+1))).trans_lt hk
  rw [mul_pow, pow_succ (2:ℝ)] at ha
  have hl := (mul_le_mul_of_nonneg_right (neg_le_abs (fullCoefficient s k))
    (pow_nonneg hb.le (k+1))).trans_lt hk'
  change c < pureCoefficient s k (ratioCutoff s k) * b^(k+1)
  unfold ε at ha hl
  linarith only [ha, hl, hu, hc]

/-- At integer centers the quotient of the two competing scales is
never exactly one. After clearing denominators one side would be odd
and the other even. -/
theorem stride_square_ne {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h) :
    (((s:ℝ)-1/2)/((s:ℝ)-1))^h ≠ (s:ℝ) := by
  let a := 2 * (s-1)
  have ha : 0 < a := by unfold a; omega
  have hc : (a:ℝ) = 2 * ((s:ℝ)-1) := by
    unfold a
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, Nat.cast_ofNat]
  have hd : 0 < (s:ℝ) - 1 := by
    have : (3:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have he : ((s:ℝ)-1/2)/((s:ℝ)-1) = ((a+1:ℕ):ℝ)/(a:ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, hc]
    field_simp
    ring
  intro hpow
  rw [he, div_pow, div_eq_iff (by positivity : (a:ℝ)^h ≠ 0)] at hpow
  have heq : (a+1)^h = s*a^h := by exact_mod_cast hpow
  have hdv : 2 ∣ (a+1)^h := by
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ a from ⟨s-1,rfl⟩) hh.ne') _
  have := Nat.prime_two.dvd_of_dvd_pow hdv
  unfold a at this
  omega

/-- On the side above the threshold all sufficiently late multiples
satisfy even the absolute bound. Use a radius strictly below the cap. -/
theorem stride_square_upper_RH (hRH : RiemannHypothesis) {s h : ℕ}
    (hs : 3 ≤ s) (hh : 0 < h) {ε : ℝ}
    (hε : (((s : ℝ) - 1) / ((s : ℝ) - 1 / 2)) ^ h < ε) :
    ∀ᶠ r : ℕ in atTop, |1 - strideMass s (h*r)| ≤ ε^r := by
  let b := (s:ℝ)-1/2
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < b := by unfold b; linarith
  have hd : 0 < (s:ℝ)-1 := by linarith
  have hε0 : 0 < ε := (pow_pos (div_pos hd hb) h).trans hε
  have hf : ContinuousAt (fun x : ℝ => (((s:ℝ)-1)/x)^h) b :=
    (continuousAt_const.div continuousAt_id hb.ne').pow h
  have hl : ∀ᶠ R : ℝ in 𝓝[<] b, (((s:ℝ)-1)/R)^h < ε :=
    (hf.tendsto.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ R : ℝ in 𝓝[<] b, 0 < R :=
    (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ R : ℝ in 𝓝[<] b, R < b := self_mem_nhdsWithin
  obtain ⟨R,hR,hu,hlt⟩ := (hp.and (hm.and hl)).exists
  have hsq : R^2 ≤ ((s:ℝ)-1/2)^2 + 1 :=
    (pow_le_pow_left₀ hR.le hu.le 2).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C,hC⟩ := error_bound hs hR hu
  let q := ((s:ℝ)-1)/R
  have hq : 0 < q := div_pos hd hR
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (pow_nonneg hq.le h) hε0.le) ((div_lt_one hε0).mpr hlt)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with r hr ha
  change C * (q^h/ε)^r < 1 at ha
  rw [div_pow, ← pow_mul, ← mul_div_assoc, div_lt_iff₀ (pow_pos hε0 r), one_mul] at ha
  have hi := strideMass_identity hs hR (h*r-1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hh hr), deficit_identity hs, stride_poles_empty hRH hsq,
    Finset.sum_empty, add_zero] at hi
  rw [hi, abs_mul, abs_of_pos (pow_pos hq _)]
  exact (mul_le_mul_of_nonneg_right (hC _) (pow_nonneg hq.le _)).trans ha.le

/-- Every sufficiently late multiple fails the one-sided test below the
threshold. Here the coefficient of the square term only needs a positive
lower bound. -/
theorem stride_square_failure_RH (hRH : RiemannHypothesis) {s h : ℕ}
    (hs : 3 ≤ s) (hh : 0 < h) {ε : ℝ} (he : 0 ≤ ε)
    (hε : ε < (((s : ℝ) - 1) / ((s : ℝ) - 1 / 2)) ^ h) :
    ∀ᶠ r : ℕ in atTop, ε^r < 1 - strideMass s (h*r) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < (s:ℝ)-1/2 := by linarith
  let q := ((s:ℝ)-1)/((s:ℝ)-1/2)
  have hq : 0 < q := div_pos (by linarith) hb
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he (pow_nonneg hq.le h))
    ((div_lt_one (pow_pos hq h)).mpr hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (deficit_square_lower_RH hRH hs
    (by norm_num : (1:ℝ)/4 < 1/2))
  filter_upwards [eventually_gt_atTop N, ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with r hr ha
  have hl : N < h*r := hr.trans_le (Nat.le_mul_of_pos_left r hh)
  have hi := strideMass_identity hs hb (h*r-1)
  rw [Nat.sub_add_cancel (show 1 ≤ h*r by omega)] at hi
  rw [hi]
  change (ε / q^h)^r < 1/4 at ha
  rw [div_pow, ← pow_mul, div_lt_iff₀ (pow_pos hq _)] at ha
  exact ha.trans (mul_lt_mul_of_pos_right (hN (h*r-1) (by omega)) (pow_pos hq _))

/-- Sharp test for each positive integer stride, using the actual finite
prime readings. No prime-square asymptotic is assumed. -/
theorem eventual_stride_iff_RH (hRH : RiemannHypothesis) {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h) :
    (∀ᶠ r : ℕ in atTop, 1 - strideMass s (h*r) ≤ (1/(s:ℝ))^r) ↔
      (s:ℝ) < (((s:ℝ)-1/2)/((s:ℝ)-1))^h := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hp : 0 < (((s:ℝ)-1/2)/((s:ℝ)-1))^h :=
    pow_pos (div_pos (by linarith) (by linarith)) _
  constructor
  · intro hu
    by_contra! hn
    have hl := hn.lt_of_ne (stride_square_ne hs hh)
    have he := one_div_lt_one_div_of_lt hp hl
    rw [one_div (_ ^ h), ← inv_pow, inv_div] at he
    obtain ⟨r,h₁,h₂⟩ := (hu.and (stride_square_failure_RH hRH hs hh (by positivity) he)).exists
    exact h₂.not_ge h₁
  · intro hh'
    have he := one_div_lt_one_div_of_lt hs0 hh'
    rw [one_div (_ ^ h), ← inv_pow, inv_div] at he
    filter_upwards [stride_square_upper_RH hRH hs hh he] with r hr
    exact (le_abs_self _).trans hr

/-- The least eventual stride is one more than the floor of the real
threshold. The positivity requirement excludes the unused zeroth order. -/
theorem least_eventual_stride_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    IsLeast {h : ℕ | 0 < h ∧
      ∀ᶠ r : ℕ in atTop, 1 - strideMass s (h*r) ≤ (1/(s:ℝ))^r}
      (⌊Real.log s / Real.log (((s:ℝ)-1/2)/((s:ℝ)-1))⌋₊ + 1) := by
  let a := ((s:ℝ)-1/2)/((s:ℝ)-1)
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have ha : 1 < a := (one_lt_div (by linarith : 0 < (s:ℝ)-1)).mpr (by linarith)
  have ha0 := zero_lt_one.trans ha
  have hiff (h : ℕ) (hh : 0 < h) :
      (∀ᶠ r : ℕ in atTop, 1 - strideMass s (h*r) ≤ (1/(s:ℝ))^r) ↔
        ⌊Real.log s / Real.log a⌋₊ < h := by
    rw [eventual_stride_iff_RH hRH hs hh, Nat.floor_lt' hh.ne',
      div_lt_iff₀ (Real.log_pos ha), ← Real.log_pow, Real.log_lt_log_iff hs0 (pow_pos ha0 h)]
  refine ⟨⟨Nat.succ_pos _, (hiff _ (Nat.succ_pos _)).mpr (Nat.lt_succ_self _)⟩, ?_⟩
  rintro h ⟨hh,hu⟩
  exact (hiff h hh).mp hu

#print axioms least_eventual_stride_RH

/-- The candidate stride in `least_eventual_stride_RH`. -/
def squareStride (s : ℕ) : ℕ :=
  ⌊Real.log s / Real.log (((s:ℝ)-1/2)/((s:ℝ)-1))⌋₊ + 1

/-- Explicit error bounds for the asymptotic formula at finite s. -/
theorem squareStride_bounds {s : ℕ} (hs : 3 ≤ s) :
    (2 * ((s:ℝ)-1)) * Real.log s < squareStride s ∧
    (squareStride s : ℝ) ≤ (2*(s:ℝ)-1) * Real.log s + 1 := by
  let a := ((s:ℝ)-1/2)/((s:ℝ)-1)
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < (s:ℝ)-1 := by linarith
  have hu : 0 < (s:ℝ)-1/2 := by linarith
  have ha : 1 < a := (one_lt_div hd).mpr (by linarith)
  have hp := Real.log_pos ha
  have hl := Real.log_nonneg (show (1:ℝ) ≤ s by linarith)
  have hb : 2 * ((s:ℝ)-1) * Real.log a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans ha))
      (mul_nonneg (by norm_num) hd.le)).trans_eq ?_
    unfold a
    field_simp
    <;> ring
  have hc : 1 ≤ (2*(s:ℝ)-1) * Real.log a := by
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans ha))
    rw [Real.log_inv] at he
    have hx : (2*(s:ℝ)-1) * (1 - a⁻¹) = 1 := by
      unfold a
      rw [inv_div, show 2*(s:ℝ)-1 = 2*((s:ℝ)-1/2) by ring, mul_sub, mul_one,
        mul_assoc 2, mul_div_cancel₀ _ hu.ne']
      ring
    exact hx.ge.trans (mul_le_mul_of_nonneg_left (by linarith only [he]) (by linarith))
  unfold squareStride
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one (Real.log s / Real.log a))
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb hl]
  · refine add_le_add (le_trans (Nat.floor_le (div_nonneg hl hp.le)) ?_) le_rfl
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hc hl]

theorem squareStride_rate :
    Tendsto (fun s : ℕ => (squareStride s : ℝ) / (2 * s * Real.log s)) atTop (𝓝 1) := by
  have hb : Tendsto (fun s : ℕ => 1 - (1:ℝ)/s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun s : ℕ => (1:ℝ)/s) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
    have h : (3:ℝ) ≤ s := by exact_mod_cast hs
    have hp := Real.log_pos (show (1:ℝ) < s by linarith)
    have hs0 : (0:ℝ) < s := by linarith
    rw [le_div_iff₀ (by positivity : 0 < 2 * (s:ℝ) * Real.log s)]
    refine le_trans ?_ (squareStride_bounds hs).1.le
    exact le_of_eq (by field_simp)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with s hs
    have h : (4:ℝ) ≤ s := by exact_mod_cast hs
    have hl : 1 < Real.log s := by
      rw [Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < s)]
      linarith [Real.exp_one_lt_d9]
    have hp : (0:ℝ) < s := by linarith
    have hlog : 0 < Real.log s := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 2 * (s:ℝ) * Real.log s)]
    linarith only [(squareStride_bounds (s := s) (by omega)).2, hl]

#print axioms squareStride_rate


end RiemannResearch.RH.Burnol.PrimeAiryGrid
