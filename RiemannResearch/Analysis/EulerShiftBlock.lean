/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EulerCorrectedZeta
import RiemannResearch.Analysis.PowerSumCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A uniform corrected Euler sum beyond the height

For the approximation being proved compare E. C. Titchmarsh, *The Theory
of the Riemann Zeta-Function*, §4.11, (4.11.1). The argument here uses
an average over one translation of the whole block. Differentiation
shifts the exponent by one. Above the height the shift gives a contraction,
which we iterate back from an absolutely estimated sum. The passage to
analytic zeta uses the existing Euler estimate only at the remote endpoint.
-/
noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.EulerCorrectedZeta

def shiftBlock (N K : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range K, ((((N + j : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s)

private theorem shift_term_deriv {n : ℕ} (hn : 0 < n) (s : ℂ)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ => (((n : ℝ) + x : ℝ) : ℂ) ^ (-s))
      (-s * ((((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)))) u := by
  have hx : 0 < (n : ℝ) + u := by positivity
  have h := (hasDerivAt_id' (((n : ℝ) + u : ℝ) : ℂ)).cpow_const (c := -s)
    (Complex.ofReal_mem_slitPlane.mpr hx)
  simpa [Function.comp_def, show -(s + 1) = -s-1 by ring] using
    h.comp_ofReal.scomp u ((hasDerivAt_id' u).const_add (n : ℝ))

theorem shiftBlock_deriv {N : ℕ} (hN : 0 < N) (K : ℕ) (s : ℂ)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (shiftBlock N K s) (-s * shiftBlock N K (s + 1) u) u := by
  unfold shiftBlock
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun j _ => shift_term_deriv (by omega : 0 < N + j) s hu)

private theorem shiftBlock_continuous {N : ℕ} (hN : 0 < N) (K : ℕ) (s : ℂ) :
    ContinuousOn (shiftBlock N K s) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun u hu => (shiftBlock_deriv hN K s hu.1).continuousAt.continuousWithinAt

/-- Averaging the translation gives precisely the integral over the full block. -/
theorem shiftBlock_average {N : ℕ} (hN : 0 < N) (K : ℕ) {s : ℂ} (hs : s ≠ 1) :
    (∫ u in (0 : ℝ)..1, shiftBlock N K s u) =
      (((N + K : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
  induction K with
  | zero => simp [shiftBlock]
  | succ K ih =>
    let n := N + K
    have hn : 0 < n := by unfold n; omega
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let f := fun u : ℝ => (((n : ℝ) + u : ℝ) : ℂ) ^ (-s)
    have hterm : IntervalIntegrable f volume (0 : ℝ) 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact fun u hu => (shift_term_deriv hn s hu.1).continuousAt.continuousWithinAt
    have he : shiftBlock N (K + 1) s = fun u => shiftBlock N K s u + f u := by
      funext u
      simp [shiftBlock, Finset.sum_range_succ, f, n]
    have hi : (∫ u in (0 : ℝ)..1, f u) =
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
      change (∫ u in (0 : ℝ)..1, (fun x : ℝ => (x : ℂ) ^ (-s)) ((n : ℝ) + u)) = _
      rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => (x : ℂ) ^ (-s)) (n : ℝ),add_zero]
      have hne : -s ≠ -1 := fun h => hs (neg_injective h)
      rw [integral_cpow (Or.inr ⟨hne,notMem_uIcc_of_lt hn' (by positivity)⟩)]
      push_cast
      rw [show -s + 1 = 1 - s by ring]
    rw [he,intervalIntegral.integral_add (shiftBlock_continuous hN K s).intervalIntegrable hterm,
      ih,hi]
    unfold n
    rw [← Nat.add_assoc]
    ring

private theorem shiftBlock_center {N : ℕ} (hN : 0 < N) (K : ℕ) {s : ℂ}
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ v ∈ Icc (0 : ℝ) 1, ‖shiftBlock N K (s + 1) v‖ ≤ A)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖shiftBlock N K s u - ∫ v in (0 : ℝ)..1, shiftBlock N K s v‖ ≤ ‖s‖ * A := by
  let f := shiftBlock N K s
  have hi : IntervalIntegrable f volume (0 : ℝ) 1 :=
    (shiftBlock_continuous hN K s).intervalIntegrable
  have hder (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (-s * shiftBlock N K (s + 1) v) (Icc (0 : ℝ) 1) v :=
    (shiftBlock_deriv hN K s hv.1).hasDerivWithinAt
  have hb (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      ‖-s * shiftBlock N K (s + 1) v‖ ≤ ‖s‖ * A := by
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left (h v hv) (norm_nonneg _)
  have hosc (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : ‖f u - f v‖ ≤ ‖s‖ * A := by
    have hL := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hb hv hu
    apply hL.trans
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have he : (∫ v in (0 : ℝ)..1, f u - f v) = f u - ∫ v in (0 : ℝ)..1, f v := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const]
    simp
  change ‖f u - ∫ v in (0 : ℝ)..1, f v‖ ≤ _
  rw [← he]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun v => f u - f v) (C := ‖s‖ * A)
    (fun v hv => hosc v (by rw [uIoc_of_le zero_le_one] at hv; exact ⟨hv.1.le,hv.2⟩))

private theorem shiftBlock_far {N : ℕ} (hN : 0 < N) (K : ℕ) {s : ℂ} (ha : 1 < s.re)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖shiftBlock N K s u‖ ≤ 2 * (N : ℝ) ^ (-s.re) + (N : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn
  let f := fun j : ℕ => ((N : ℝ) + j + 1) ^ (-s.re)
  have hs : Summable f := by
    have h := (summable_nat_add_iff (N + 1)).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))
    convert! h using 1
    funext j
    dsimp only [f]
    push_cast
    rw [show (N : ℝ) + j + 1 = j + ((N : ℝ) + 1) by ring]
  have ht := PowerSumCutoff.tail_bounds hn (show 0 < s.re - 1 by linarith)
  rw [Nat.floor_natCast,show -1 - (s.re - 1) = -s.re by ring,
    show -(s.re-1) = 1 - s.re by ring] at ht
  let g := fun j : ℕ => ((N : ℝ) + j) ^ (-s.re)
  apply (norm_sum_le _ _).trans
  trans ∑ j ∈ Finset.range K, g j
  · apply Finset.sum_le_sum
    intro j _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity :
      0 < ((N + j : ℕ) : ℝ) + u),neg_re,Nat.cast_add]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right hu) (by linarith)
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_succ K)) (fun i _ _ => by unfold g; positivity)).trans
  rw [Finset.sum_range_succ']
  have hh : ∑ j ∈ Finset.range K, g (j + 1) ≤ ∑' j, f j := by
    apply le_trans _ (hs.sum_le_tsum (Finset.range K) (fun j _ => by unfold f; positivity))
    simp [f,g,add_assoc]
  have h0 : g 0 = (N : ℝ) ^ (-s.re) := by simp [g]
  rw [h0]
  unfold f at hh
  linarith only [hh,(abs_le.mp ht).2]

private theorem shiftBlock_avg_bound {T : ℝ} (ht : 2 ≤ T) {N : ℕ} (hN : 0 < N)
    (K : ℕ) {s : ℂ} (hs : 1 ≤ s.re) (him : T / 2 ≤ s.im) :
    ‖∫ u in (0 : ℝ)..1, shiftBlock N K s u‖ ≤ 4 * (N : ℝ) ^ (1 - s.re) / T := by
  have ht0 : 0 < T := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm : (N : ℝ) ≤ (↑(N + K) : ℝ) := Nat.cast_le.mpr (by omega)
  have hp : T / 2 ≤ ‖1 - s‖ := by
    have h := Complex.abs_im_le_norm (1-s)
    rw [sub_im,one_im,zero_sub,abs_neg] at h
    exact him.trans ((le_abs_self _).trans h)
  have hs1 : s ≠ 1 := by
    intro h
    rw [h,one_im] at him
    linarith
  have hr (m : ℕ) (hm : 0 < m) :
      ‖(m : ℂ) ^ (1 - s)‖ = (m : ℝ) ^ (1 - s.re) := by
    simpa only [Complex.ofReal_natCast,sub_re,one_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hm) (1 - s)
  rw [shiftBlock_average hN K hs1,norm_div]
  have hq := norm_sub_le (((N + K : ℕ) : ℂ) ^ (1 - s)) ((N : ℂ) ^ (1 - s))
  rw [hr _ (by omega),hr N hN] at hq
  have hpow := Real.rpow_le_rpow_of_nonpos hn hm (by linarith : 1 - s.re ≤ 0)
  have hle := div_le_div_of_nonneg_left (norm_nonneg
    ((((N + K : ℕ) : ℂ) ^ (1 - s)) - (N : ℂ) ^ (1 - s))) (by positivity) hp
  apply hle.trans
  rw [div_le_div_iff₀ (by positivity) ht0]
  linarith only [mul_le_mul_of_nonneg_right (hq.trans (add_le_add hpow le_rfl)) ht0.le]

/-- The first derivative in the shift is controlled by a shorter bound
one abscissa to the right. The implicit constant is absolute. -/
theorem shiftBlock_bound {T : ℝ} (ht : 2 ≤ T) {N : ℕ} (hN : 8 * T ≤ (N : ℝ))
    (K : ℕ) {s : ℂ} (hs : 1 ≤ s.re) (hi : T / 2 ≤ s.im) (hi' : s.im ≤ T)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖shiftBlock N K s u‖ ≤ 8 * (N : ℝ) ^ (1 - s.re) / T := by
  have ht0 : 0 < T := by linarith
  have hn0 : 0 < (N : ℝ) := by linarith
  have hn : 0 < N := Nat.cast_pos.mp hn0
  have aux (j : ℕ) : ∀ z : ℂ, 1 ≤ z.re → T / 2 ≤ z.im → z.im ≤ T → T + 1 ≤ z.re + j →
      ∀ v ∈ Icc (0 : ℝ) 1, ‖shiftBlock N K z v‖ ≤ 8 * (N : ℝ) ^ (1 - z.re) / T := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro z ha hb hc hj v hv
      have hnZ : 0 ≤ (N : ℝ) ^ (-z.re) := by positivity
      have he : (N : ℝ) ^ (1 - z.re) = (N : ℝ) * (N : ℝ) ^ (-z.re) := by
        rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
      by_cases hfar : T + 1 ≤ z.re
      · apply (shiftBlock_far hn K (by linarith : 1 < z.re) hv.1).trans
        have h₁ := div_le_div_of_nonneg_left
          (show 0 ≤ (N : ℝ) ^ (1 - z.re) by positivity) ht0
          (by linarith only [hfar] : T ≤ z.re - 1)
        apply (add_le_add le_rfl h₁).trans
        rw [he,le_div_iff₀ ht0,add_mul,div_mul_cancel₀ _ ht0.ne']
        linarith only [mul_le_mul_of_nonneg_right hN hnZ, mul_nonneg ht0.le hnZ]
      have hj0 : 0 < j := by
        by_contra! h
        have : j = 0 := by omega
        rw [this,Nat.cast_zero] at hj
        linarith
      have hz : ‖z‖ ≤ 3 * T := by
        have h := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_nonneg (by linarith : 0 ≤ z.re),abs_of_nonneg (by linarith : 0 ≤ z.im)] at h
        linarith
      have hnext := ih (j - 1) (by omega) (z + 1)
        (by simp; linarith) (by simpa using hb) (by simpa using hc)
        (by rw [add_re,one_re,Nat.cast_sub hj0,Nat.cast_one]; linarith)
      rw [add_re,one_re,show 1 - (z.re + 1) = -z.re by ring] at hnext
      have hm := shiftBlock_center hn K (s := z) (by positivity) hnext hv
      have hC := (norm_le_norm_sub_add (shiftBlock N K z v)
        (∫ u in (0 : ℝ)..1, shiftBlock N K z u)).trans
        (add_le_add (hm.trans (mul_le_mul_of_nonneg_right hz (by positivity)))
          (shiftBlock_avg_bound ht hn K ha hb))
      apply hC.trans
      rw [he, ← mul_div_assoc, ← add_div,div_le_div_iff_of_pos_right ht0]
      linarith only [mul_le_mul_of_nonneg_right hN hnZ,mul_nonneg ht0.le hnZ]
  exact aux ⌈T⌉₊ s hs hi hi' (by linarith only [hs,Nat.le_ceil T]) u hu


/-- The correction exactly removes the average of a translated block. -/
theorem zetaApprox_sub_eq_shift {N : ℕ} (hN : 0 < N) (K : ℕ) {s : ℂ} (hs : s ≠ 1) :
    zetaApprox (N + K) s - zetaApprox N s =
      shiftBlock N K s 1 - ∫ u in (0 : ℝ)..1, shiftBlock N K s u := by
  rw [shiftBlock_average hN K hs]
  have he : (∑ j ∈ Finset.range K, 1 / (((N + 1 + j : ℕ) : ℂ) ^ s)) =
      shiftBlock N K s 1 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.cpow_neg, one_div]
    push_cast
    ring_nf
  unfold zetaApprox
  rw [show N + K + 1 = N + 1 + K by omega, Finset.sum_range_add, he]
  ring

/-- Uniform corrected Euler estimate at all integer cutoffs above eight
times the top height. There is no factor of height in the error. -/
theorem value_error_above_height {T : ℝ} (ht : 2 ≤ T) {N : ℕ} (hN : 8 * T ≤ (N : ℝ))
    {s : ℂ} (ha : 1 / 2 ≤ s.re) (hb : s.re ≤ 1) (hi : T / 2 ≤ s.im) (hi' : s.im ≤ T) :
    ‖riemannZeta s - zetaApprox N s‖ ≤ 16 * (N : ℝ) ^ (-s.re) := by
  have ht0 : 0 < T := by linarith
  have hn : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N : ℝ))
  have hs : s ≠ 1 := by
    intro h
    rw [h, one_im] at hi
    linarith
  have hz : ‖s‖ ≤ 2 * T := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re), abs_of_nonneg (by linarith : 0 ≤ s.im)] at h
    linarith
  have hblock (K : ℕ) :
      ‖zetaApprox (N + K) s - zetaApprox N s‖ ≤ 16 * (N : ℝ) ^ (-s.re) := by
    have hnext := fun (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) =>
      shiftBlock_bound ht hN K (s := s + 1) (by simp; linarith)
        (by simpa using hi) (by simpa using hi') hv
    simp only [add_re, one_re, show 1 - (s.re + 1) = -s.re by ring] at hnext
    rw [zetaApprox_sub_eq_shift hn K hs]
    apply (shiftBlock_center hn K (s := s) (by positivity) hnext
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).trans
    apply (mul_le_mul_of_nonneg_right hz (by positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ ht0]
    exact le_of_eq (by ring)
  have hadd : Tendsto (fun K : ℕ => N + K) atTop atTop := by
    simpa only [add_comm N] using tendsto_add_atTop_nat N
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
    (tendsto_natCast_atTop_atTop.comp hadd)).const_mul (1 + 2 * ‖s‖)
  rw [mul_zero] at hlim
  apply ge_of_tendsto (show Tendsto
    (fun K : ℕ => (1 + 2 * ‖s‖) * ((N + K : ℕ) : ℝ) ^ (-s.re) + 16 * (N : ℝ) ^ (-s.re))
    atTop (𝓝 (16 * (N : ℝ) ^ (-s.re))) by simpa using hlim.add_const (16 * (N : ℝ) ^ (-s.re)))
  exact Eventually.of_forall fun K =>
    (norm_sub_le_norm_sub_add_norm_sub (riemannZeta s) (zetaApprox (N + K) s)
      (zetaApprox N s)).trans (add_le_add (value_error (by omega) ha hs) (hblock K))

end RiemannResearch.Analysis.EulerCorrectedZeta
