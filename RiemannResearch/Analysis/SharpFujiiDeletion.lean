/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HorizontalExponentialDetector
import RiemannResearch.Analysis.MontgomeryPolynomialRankTail
import RiemannResearch.Analysis.DyadicOrdinateFourthMoment
import Mathlib.Analysis.MeanInequalities

/-!
# Sharp deletion cost from one translated count moment

For F ordered off-diagonal ties touching D marked labels, the cubic
inequality is 27 h (F+D)² ≤ 32 D ∫ W³. The constants are attained in
the local occupancy inequality when two of three labels are marked.
The general result allows real orders p+2 ≥ 2 and uses the actual
translated count, with no intervening estimate on a lattice of bins.

The final dyadic premise at order three is the input of Arias de Reyna
and Rodgers, arXiv:2311.13441, Theorem 34 (Fujii) and Corollary 35,
p. 27. This analytic estimate remains an explicit hypothesis.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance
open OrdinateWindowVariance MicroscopicRankCover ZeroDPPCorrelation PrimeCountingWindow

/-- A supporting inequality for a real order p+2. At u = W and
V = 2W/(p+2), equality holds for F = 2VW - V² - V. -/
theorem marked_power_support {p u W V F : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hw : 0 ≤ W) (hv : 0 ≤ V) (hf : F + V ≤ 2 * V * W - V ^ 2) :
    ((p+2)^2 * u^p) * (F + V) ≤ (2*p*(p+2)*u*u^p) * V + 4 * W^(p+2) := by
  let y := ((p+2)*W - p*u) / 2
  have hs : 0 < p + 2 := by positivity
  have hu' := Real.rpow_nonneg hu p
  have hbase := mul_le_mul_of_nonneg_left hf (sq_nonneg (p+2))
  rcases le_total 0 y with hy | hy
  · have hweights : p/(p+2) + 2/(p+2) = 1 := by
      rw [← add_div,div_self hs.ne']
    have ham := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hp hs.le)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.le) hu hy hweights
    have hsum : p/(p+2)*u + 2/(p+2)*y = W := by
      dsimp only [y]
      field_simp
      ring
    rw [hsum] at ham
    have hgm := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hy _)) ham hs.le
    rw [Real.mul_rpow (Real.rpow_nonneg hu _) (Real.rpow_nonneg hy _),
      ← Real.rpow_mul hu, ← Real.rpow_mul hy, div_mul_cancel₀ _ hs.ne',
      div_mul_cancel₀ _ hs.ne', Real.rpow_two] at hgm
    have hq : (p+2)^2 * (F+V) - 2*p*(p+2)*u*V ≤ 4 * y^2 := by
      dsimp only [y]
      linarith only [hbase,sq_nonneg ((p+2)*V - ((p+2)*W - p*u))]
    linarith only [mul_le_mul_of_nonneg_right hq hu',hgm]
  · have hz : (p+2)^2 * (F+V) - 2*p*(p+2)*u*V ≤ 0 := by
      dsimp only [y] at hy
      linarith only [hbase,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le hv) hy,
        sq_nonneg ((p+2)*V)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hz hu',Real.rpow_nonneg hw (p+2)]

/-- The coefficient is sharp even for three labels at one height, two
of which are marked. The six ordered distinct-label pairs all survive. -/
theorem cubic_coefficient_floor {c : ℝ}
    (h : ∀ W V : ℕ, V ≤ W →
      (2 * (V:ℝ) * W - (V:ℝ)^2)^2 ≤ c * V * (W:ℝ)^3) : 32 / 27 ≤ c := by
  have h3 := h 3 2 (by decide)
  norm_num at h3
  linarith only [h3]

/-- All real powers ≥ 2. The free parameter can be chosen after seeing
the marks, total number of pairs, and translated count moment. -/
theorem Masked.power_support {T h p u : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hdiag : ∀ i, f i i = 0)
    (hh : 0 ≤ h) (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T)
    (hp : 0 ≤ p) (hu : 0 ≤ u) :
    ((p+2)^2 * u^p) * (h * (((∑ i, ∑ j, f i j : ℕ) : ℝ) + D.card)) ≤
      (2*p*(p+2)*u*u^p) * ((D.card : ℝ) * h) +
      4 * ∫ t : ℝ, (actualWindowCount T h t) ^ (p+2) := by
  classical
  let x := copyOrdinate T
  let P := fun i => windowPulse T h (x i)
  let Q := fun i j t => (f i j : ℝ) * (P i t * P j t)
  let W := actualWindowCount T h
  let V := windowCount D x T h
  let A := (p+2)^2 * u^p
  let B := 2*p*(p+2)*u*u^p
  have hi (i j : Copies T) : Integrable (Q i j) :=
    (windowPulse_mul_integrable T h (x i) (x j)).const_mul (f i j : ℝ)
  have hs : Integrable (fun t => ∑ i, ∑ j, Q i j t) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hv : Integrable V := windowCount_integrable _ _ _ _
  have hw : Integrable (fun t => W t ^ (p+2)) :=
    actual_window_rpow_add_two_integrable T h hp
  have hpt (t : ℝ) : A * ((∑ i, ∑ j, Q i j t) + V t) ≤ B * V t + 4 * W t ^ (p+2) := by
    have hv0 : 0 ≤ V t := by
      refine Finset.sum_nonneg fun i _ => ?_
      change 0 ≤ P i t
      unfold P windowPulse OrdinateWindowVariance.pulse Set.indicator
      split_ifs <;> norm_num
    apply marked_power_support hp hu (actual_window_nonneg T h t) hv0
    let R := fun i => if i ∈ D then P i t else 0
    have hs : (∑ i, R i) = V t := by
      dsimp only [R]
      rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ D) = D by ext; simp]
      rfl
    have hpt' (i j : Copies T) :
        Q i j t + R i * R j + (if i = j then R i else 0) ≤ R i * P j t + P i t * R j := by
      by_cases hij : i = j
      · subst j
        simp only [Q,hdiag,Nat.cast_zero,zero_mul,zero_add,if_true]
        unfold R P windowPulse OrdinateWindowVariance.pulse Set.indicator
        split_ifs <;> norm_num
      rw [if_neg hij,add_zero]
      by_cases hz : f i j = 0
      · simp only [Q,hz,Nat.cast_zero,zero_mul,zero_add]
        unfold R P windowPulse OrdinateWindowVariance.pulse Set.indicator
        split_ifs <;> norm_num
      obtain ⟨ho,_,hd⟩ := hf i j hz
      simp only [Q,ho,Nat.cast_one,one_mul]
      rcases hd with hiD | hjD
      · rw [show R i = P i t from if_pos hiD]
      · rw [show R j = P j t from if_pos hjD,add_comm]
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt' i j
    have hs' : (∑ i, P i t) = W t := rfl
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      ← Finset.mul_sum,← Finset.sum_mul,hs,hs'] at ht
    linarith only [ht]
  have hb := integral_mono ((hs.add hv).const_mul A) ((hv.const_mul B).add (hw.const_mul 4)) hpt
  change (∫ t : ℝ, A * ((∑ i, ∑ j, Q i j t) + V t)) ≤
    ∫ t : ℝ, B * V t + 4 * W t ^ (p+2) at hb
  rw [integral_const_mul,integral_add hs hv,integral_add (hv.const_mul B) (hw.const_mul 4),
    integral_const_mul,integral_const_mul,
    show (∫ t, V t) = (D.card : ℝ) * h from
      integral_windowCount_of_supported D x T h hh (fun i _ => hx i),
    show (∫ t, ∑ i, ∑ j, Q i j t) = h * ((∑ i, ∑ j, f i j : ℕ) : ℝ)
      from hf.integral hh hx] at hb
  rw [mul_add h,mul_comm h (D.card:ℝ)]
  exact hb

private theorem Masked.zero_card {T : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hd : D.card = 0) :
    ((∑ i, ∑ j, f i j : ℕ) : ℝ) = 0 := by
  have hz (i j : Copies T) : f i j = 0 := by
    by_contra hn
    have h := (hf i j hn).2.2
    simp [Finset.card_eq_zero.mp hd] at h
  simp [hz]

/-- At order three, optimizing the free parameter gives the exact
coefficient 32/27 and retains the cost of the deleted diagonal. -/
theorem Masked.cubic {T h : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hdiag : ∀ i, f i i = 0)
    (hh : 0 ≤ h) (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T) :
    27 * h * (((∑ i, ∑ j, f i j : ℕ) : ℝ) + D.card)^2 ≤
      32 * (D.card : ℝ) * ∫ t : ℝ, (actualWindowCount T h t)^3 := by
  by_cases hd : D.card = 0
  · simp [hf.zero_card hd,hd]
  let d := (D.card : ℝ)
  let y := ((∑ i, ∑ j, f i j : ℕ) : ℝ) + d
  let m := ∫ t : ℝ, (actualWindowCount T h t)^3
  have hd0 : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hy : 0 ≤ y := by unfold y; positivity
  let u := 3*y/(4*d)
  have hu : 0 ≤ u := by unfold u; positivity
  have hb := hf.power_support hdiag hh hx zero_le_one hu
  rw [Real.rpow_one,show (1:ℝ)+2 = (3:ℕ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  have hb' : 9 * u * (h*y) ≤ 6 * u * u * (d*h) + 4 * m := by
    dsimp only [m,d,y]
    norm_num at hb
    simpa only [Nat.cast_sum] using hb
  change 27 * h * y^2 ≤ 32 * d * m
  calc
    _ = 8*d * (9*u * (h*y) - 6*u*u * (d*h)) := by
      dsimp only [u]
      field_simp
      ring
    _ ≤ 8*d * (4*m) := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hb') (by positivity)
    _ = _ := by ring

/-- Exact coefficient if the translated moment is at most M times
the integrated count. Here p is the excess above order two. -/
def deletionCoefficient (p M : ℝ) : ℝ :=
  2*(p+1)/(p+2) * (2*M/(p+2))^((p+1)⁻¹)

/-- For any real order p+2, the cost of a marked fraction δ is at
most deletionCoefficient(p,M) δ^(1−1/(p+1)) − δ. -/
theorem Masked.sharp_rate {T h p M N : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hdiag : ∀ i, f i i = 0)
    (hh : 0 < h) (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T)
    (hp : 0 ≤ p) (hm : 0 < M) (hn : 0 < N)
    (hW : (∫ t : ℝ, (actualWindowCount T h t) ^ (p+2)) ≤ M*N*h) :
    (((∑ i, ∑ j, f i j : ℕ) : ℝ) + D.card) / N ≤
      deletionCoefficient p M * ((D.card:ℝ) / N)^(1 - (p+1)⁻¹) := by
  by_cases hd : D.card = 0
  · rw [hf.zero_card hd,hd,Nat.cast_zero,zero_add,zero_div]
    unfold deletionCoefficient
    positivity
  let d := (D.card : ℝ)
  let δ := d / N
  let a := 2*M/(p+2)
  let u := (a/δ)^((p+1)⁻¹)
  have hd0 : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hδ : 0 < δ := div_pos hd0 hn
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos ha hδ) _
  have hp1 : 0 < p+1 := by positivity
  have hp2 : 0 < p+2 := by positivity
  have hpow : u^p * u = a/δ := by
    rw [← Real.rpow_add_one hu.ne']
    exact Real.rpow_inv_rpow (div_pos ha hδ).le hp1.ne'
  have hopt : (p+2)*(u^p*u)*d = 2*M*N := by
    rw [hpow]
    unfold a δ
    field_simp
  have hopt' : (p+2)*(u^p*u)*d*h = 2*M*N*h := congrArg (fun z => z*h) hopt
  have hb := hf.power_support hdiag hh.le hx hp hu.le
  let y := ((∑ i, ∑ j, f i j : ℕ) : ℝ) + d
  have hy : (p+2) * y ≤ 2*(p+1)*u*d := by
    apply le_of_mul_le_mul_left _ (show 0 < (p+2)*u^p*h by positivity)
    change ((p+2)^2 * u^p) * (h * y) ≤
      (2*p*(p+2)*u*u^p) * (d * h) + 4 * ∫ t : ℝ, (actualWindowCount T h t) ^ (p+2) at hb
    linarith only [hb,hW,hopt']
  change y / N ≤ deletionCoefficient p M * δ^(1 - (p+1)⁻¹)
  calc
    _ ≤ 2*(p+1)/(p+2) * (u*δ) := by
      rw [div_le_iff₀ hn,show 2*(p+1)/(p+2) * (u*δ) * N = 2*(p+1)*u*d/(p+2) by
        unfold δ
        field_simp]
      exact (le_div_iff₀ hp2).mpr (by linarith only [hy])
    _ = _ := by
      dsimp only [deletionCoefficient,u]
      rw [Real.div_rpow ha.le hδ.le,Real.rpow_sub hδ,Real.rpow_one]
      unfold a
      ring

/-- A single dyadic count moment suffices. The physical width is
2πr/log T. The parameters s and ε can approach r and zero respectively,
so the effective translated moment approaches C/r. -/
theorem eventually_masked_sharp {p : ℕ} {r s C ε : ℝ} (hs : 0 < s) (hsr : s < r)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hd : DyadicOrdinateCountMoment p (2 * Real.pi * r) C) :
    ∀ᶠ T : ℝ in atTop, ∀ (D : Finset (Copies T)) (f : Copies T → Copies T → ℕ),
      Masked T D f → (∀ i, f i i = 0) →
      (((∑ i, ∑ j, f i j : ℕ) : ℝ) + D.card) / (Ncount 0 T : ℝ) ≤
        deletionCoefficient p ((C+ε)/s) * ((D.card:ℝ) / (Ncount 0 T : ℝ)) ^ exponent p := by
  have hr := hs.trans hsr
  have hc : s / (2*Real.pi*r) < 1/(2*Real.pi) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hsr Real.pi_pos]
  filter_upwards [eventually_normalized_windowMoment_le_of_dyadic p hr.le hC hε hd,
    eventually_supported_width r,eventually_count_ge_log_of_lt hc,
    eventually_gt_atTop (1 : ℝ),eventually_count_pos] with T hM hsup hN ht hn
  intro D f hf hdiag
  let h := r / (Real.log T / (2 * Real.pi))
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hh : 0 < h := by unfold h; positivity
  have hx (i : Copies T) : h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T :=
    ⟨(hsup r hr.le le_rfl).2 i,(mem_cutoff.mp i.1.2).2.2⟩
  have hscale : s*T ≤ (Ncount 0 T : ℝ) * h := by
    calc
      s*T = (s/(2*Real.pi*r)*T*Real.log T) * h := by
        unfold h
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hN hh.le
  have hm : 0 < (C+ε)/s := by positivity
  have hW : (∫ t : ℝ, (actualWindowCount T h t) ^ ((p:ℝ)+2)) ≤
      (C+ε)/s * (Ncount 0 T : ℝ) * h := by
    rw [show (p:ℝ)+2 = ((p+2:ℕ):ℝ) by simp]
    simp only [Real.rpow_natCast]
    apply ((div_le_iff₀ ht0).mp hM).trans
    rw [mul_assoc ((C+ε)/s)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hscale hm.le)
    exact le_of_eq (by field_simp)
  simpa only [exponent,Nat.cast_add,Nat.cast_one] using
    hf.sharp_rate hdiag hh hx (Nat.cast_nonneg p) hm (Nat.cast_pos.mpr hn) hW

/-- The same direct bound for arbitrary height-dependent omitted sets.
This retains the diagonal rebate even if a marked root is multiple. -/
theorem eventually_omitted_sharp {p : ℕ} {r s C ε : ℝ} (hs : 0 < s) (hsr : s < r)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hd : DyadicOrdinateCountMoment p (2 * Real.pi * r) C) :
    ∀ᶠ T : ℝ in atTop, ∀ E : Set ℂ,
      ((omittedCollisions T E : ℝ) + (omittedLabels T E).card) / (Ncount 0 T : ℝ) ≤
        deletionCoefficient p ((C+ε)/s) *
          (((omittedLabels T E).card:ℝ) / (Ncount 0 T : ℝ)) ^ exponent p := by
  filter_upwards [eventually_masked_sharp hs hsr hC hε hd] with T h
  intro E
  rw [← sum_omittedPairIndicator]
  refine h (omittedLabels T E) (fun i j => omittedPairIndicator E i.1.1 j.1.1) ?_ ?_
  · intro i j hij
    dsimp only [omittedPairIndicator] at hij ⊢
    split_ifs with hpair
    · exact ⟨rfl,hpair.2.1,by simpa [omittedLabels] using hpair.1⟩
    · exact (hij (if_neg hpair)).elim
  · intro i
    simp [omittedPairIndicator]

#print axioms marked_power_support
#print axioms cubic_coefficient_floor
#print axioms Masked.cubic
#print axioms Masked.sharp_rate
#print axioms eventually_masked_sharp
#print axioms eventually_omitted_sharp

end RiemannResearch.Analysis.CriticalSignDetector
