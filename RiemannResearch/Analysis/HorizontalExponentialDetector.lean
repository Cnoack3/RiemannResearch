/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FujiiPowerDetector
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.ZeroDPPRankVacancy
import RiemannResearch.Analysis.ZeroDPPWindowLattice
import RiemannResearch.Analysis.StopLossBandMoments
import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential localization of horizontal collisions

The fixed-width exponential count tail is an explicit analytic input.
See Simonič, Trudgian and Turnage-Butterbaugh, arXiv:2010.10675, §5,
Lemma 8, for the related dyadic argument increment estimate. The proof
below uses neither independence of marks nor simplicity. It retains
the density exponent, with a linear factor in the logarithmic deficit.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance
open OrdinateWindowVariance ZeroDPPCorrelation ZeroDPPRankVacancy MicroscopicCountTail
open PrimeCountingWindow

/-- Every ordered horizontal pair contributes exactly its width.
No pair of different heights can have positive weight. -/
theorem Masked.integral {T h : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hh : 0 ≤ h)
    (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T) :
    (∫ t : ℝ, ∑ i, ∑ j, (f i j : ℝ) *
      (windowPulse T h (copyOrdinate T i) t * windowPulse T h (copyOrdinate T j) t)) =
        h * ((∑ i, ∑ j, f i j : ℕ) : ℝ) := by
  have hi (i j : Copies T) := (windowPulse_mul_integrable T h (copyOrdinate T i)
    (copyOrdinate T j)).const_mul (f i j : ℝ)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : f i j = 0
  · simp [hz]
  obtain ⟨ho,he,_⟩ := hf i j hz
  simp only [ho,Nat.cast_one,one_mul,mul_one,he,windowPulse,
    OrdinateWindowVariance.pulse_mul,max_self,
    min_self,OrdinateWindowVariance.integral_pulse,min_eq_right (hx j).2,
    max_eq_right (sub_nonneg.mpr (hx j).1),
    sub_sub_cancel, max_eq_left hh]

private theorem two_sum_range (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 * (k:ℝ) = (n:ℝ) * ((n:ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Integer convexity saves the full exponential rate and both diagonal terms. -/
theorem marked_occupancy_levels (J W V N : ℕ) (hN : W ≤ N) :
    2 * (V:ℝ) * W - (V:ℝ)^2 - V ≤ 2 * (J:ℝ) * V +
      ∑ k ∈ Finset.range N, if ((J+k:ℕ):ℝ) < W then 2 * (k:ℝ) else 0 := by
  have hv : 0 ≤ (V:ℝ) := by positivity
  rcases le_total W J with hw | hw
  · have hh : (W:ℝ) ≤ J := by exact_mod_cast hw
    have hz : 0 ≤ ∑ k ∈ Finset.range N,
        if ((J+k:ℕ):ℝ) < W then 2 * (k:ℝ) else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    linarith only [hz,hv,sq_nonneg (V:ℝ),mul_le_mul_of_nonneg_left hh hv]
  have he : (Finset.range N).filter (fun k => ((J+k:ℕ):ℝ) < W) = Finset.range (W-J) := by
    ext k
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.cast_lt]
    omega
  rw [← Finset.sum_filter,he,two_sum_range,Nat.cast_sub hw]
  have hx : 0 ≤ ((W:ℝ)-J-V) * ((W:ℝ)-J-V-1) := by
    rcases le_or_gt W (J+V) with h|h
    · have hm : (W:ℝ) ≤ (J:ℝ)+V := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hm]) (by linarith only [hm])
    · have hm : (J:ℝ) + V + 1 ≤ (W:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      exact mul_nonneg (by linarith only [hm]) (by linarith only [hm])
  linarith only [hx]

/-- A finite telescoping calculation avoids an infinite sum or any loss of exponent. -/
theorem weighted_exp_levels {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (J N : ℕ) :
    ∑ k ∈ Finset.range N, 2 * (k:ℝ) * (B * Real.exp (-c * ((J+k:ℕ):ℝ))) ≤
      (2 * B / (1 - Real.exp (-c))^2) * Real.exp (-c * ((J:ℝ)+1)) := by
  let q := Real.exp (-c)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    unfold q
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hc)
  let F := fun k : ℕ => 2 * B * (q + (1-q)*(k:ℝ)) * Real.exp (-c * ((J+k:ℕ):ℝ))
  have hh (k : ℕ) : Real.exp (-c * ((J:ℝ)+k+1)) = q * Real.exp (-c * ((J:ℝ)+k)) := by
    unfold q
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : (∑ k ∈ Finset.range N, 2 * (k:ℝ) * (B * Real.exp (-c * ((J+k:ℕ):ℝ)))) *
      (1-q)^2 = F 0 - F N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih]
      have hstep : F n.succ = 2 * B * (q + (1-q)*((n:ℝ)+1)) *
          (q * Real.exp (-c * ((J+n:ℕ):ℝ))) := by
        change 2 * B * (q + (1-q)*((n.succ:ℕ):ℝ)) * Real.exp (-c * ((J + n.succ:ℕ):ℝ)) = _
        simp only [Nat.cast_add,Nat.cast_succ]
        rw [← add_assoc (J:ℝ) (n:ℝ) 1,hh]
      rw [hstep]
      unfold F
      ring
  have ht : 0 ≤ F N := by
    have h1q := sub_pos.mpr hq1
    unfold F
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (sub_pos.mpr hq1) 2),hs]
  apply (sub_le_self _ ht).trans_eq
  have h0 := hh 0
  simp only [Nat.cast_zero,add_zero] at h0
  simp only [F,Nat.cast_zero,mul_zero,add_zero,h0]
  ring

/-- This version keeps the level measures explicit for any fixed width. -/
theorem Masked.cut_levels {T h : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hdiag : ∀ i, f i i = 0)
    (hh : 0 ≤ h) (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T)
    (J : ℕ) :
    h * ((∑ i, ∑ j, f i j : ℕ) : ℝ) ≤ 2 * (J : ℝ) * ((D.card : ℝ) * h) +
      ∑ k ∈ Finset.range (Fintype.card (Copies T)), 2 * (k:ℝ) *
        volume.real {t : ℝ | ((J+k:ℕ):ℝ) < actualWindowCount T h t} := by
  classical
  let x := copyOrdinate T
  let P := fun i => windowPulse T h (x i)
  let Q := fun i j t => (f i j : ℝ) * (P i t * P j t)
  let W := actualWindowCount T h
  let V := windowCount D x T h
  let N := Fintype.card (Copies T)
  let S := fun k : ℕ => {t : ℝ | ((J+k:ℕ):ℝ) < W t}
  let E := fun k : ℕ => (S k).indicator (fun _ : ℝ => 2 * (k:ℝ))
  have hmeas (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_lt measurable_const (actual_count_measurable T h)
  have hfin (k : ℕ) : volume (S k) ≠ ⊤ := by
    have hsub : S k ⊆ Ioc 0 T := by
      intro t ht
      by_contra hn
      have he : W t * OrdinateWindowVariance.pulse 0 T t = W t :=
        windowCount_mul_support Finset.univ x T h t
      simp [OrdinateWindowVariance.pulse,Set.indicator_of_notMem hn] at he
      change ((J+k:ℕ):ℝ) < W t at ht
      linarith only [ht,he,Nat.cast_nonneg (α := ℝ) (J+k)]
    exact ne_of_lt ((measure_mono hsub).trans_lt (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top))
  have hi (i j : Copies T) : Integrable (Q i j) :=
    (windowPulse_mul_integrable T h (x i) (x j)).const_mul (f i j : ℝ)
  have hv : Integrable V := windowCount_integrable _ _ _ _
  have he (k : ℕ) : Integrable (E k) :=
    (integrable_indicator_iff (hmeas k)).2 (integrableOn_const (hfin k))
  have hpt (t : ℝ) : (∑ i, ∑ j, Q i j t) ≤ 2 * (J:ℝ) * V t +
      ∑ k ∈ Finset.range N, E k t := by
    let A := fun i => if i ∈ D then P i t else 0
    have hs : (∑ i, A i) = V t := by
      dsimp only [A]
      rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ D) = D by ext; simp]
      rfl
    have hpt' (i j : Copies T) :
        Q i j t + A i * A j + (if i = j then A i else 0) ≤ A i * P j t + P i t * A j := by
      by_cases hij : i = j
      · subst j
        simp only [Q,hdiag,Nat.cast_zero,zero_mul,zero_add,if_true]
        unfold A P windowPulse OrdinateWindowVariance.pulse Set.indicator
        split_ifs <;> norm_num
      rw [if_neg hij,add_zero]
      by_cases hz : f i j = 0
      · simp only [Q,hz,Nat.cast_zero,zero_mul,zero_add]
        unfold A P windowPulse OrdinateWindowVariance.pulse Set.indicator
        split_ifs <;> norm_num
      obtain ⟨ho,_,hd⟩ := hf i j hz
      simp only [Q,ho,Nat.cast_one,one_mul]
      rcases hd with hiD | hjD
      · rw [show A i = P i t from if_pos hiD]
      · rw [show A j = P j t from if_pos hjD,add_comm]
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt' i j
    have hs' : (∑ i, P i t) = W t := rfl
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      ← Finset.mul_sum,← Finset.sum_mul,hs,hs'] at ht
    let v := (D.filter fun i => t ∈ Ioc (max 0 (x i-h)) (min T (x i))).card
    have hvc : V t = (v:ℝ) := by
      simp [V,v,windowCount,windowPulse,OrdinateWindowVariance.pulse,Set.indicator,Finset.sum_boole]
    have hwc : W t = (translatedWindowCard T h t : ℝ) := actualWindowCount_eq_card T h t
    have hn : translatedWindowCard T h t ≤ N := by
      unfold translatedWindowCard N
      exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    have hlev := marked_occupancy_levels J _ v N hn
    rw [← hvc,← hwc] at hlev
    have heq (k : ℕ) : E k t = if ((J+k:ℕ):ℝ) < W t then 2 * (k:ℝ) else 0 := by
      by_cases hkt : ((J+k:ℕ):ℝ) < W t
      · rw [if_pos hkt]
        exact Set.indicator_of_mem (show t ∈ S k from hkt) _
      · rw [if_neg hkt]
        exact Set.indicator_of_notMem (show t ∉ S k from hkt) _
    simp only [heq]
    linarith only [ht,hlev]
  have hsum := integrable_finsetSum (Finset.range N) (fun k _ => he k)
  have hbound := integral_mono
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
    ((hv.const_mul (2 * (J : ℝ))).add hsum) hpt
  change (∫ t, ∑ i, ∑ j, Q i j t) ≤
    ∫ t, 2 * (J:ℝ) * V t + ∑ k ∈ Finset.range N, E k t at hbound
  rw [integral_add (hv.const_mul _) hsum,integral_const_mul,
    show (∫ t, V t) = (D.card : ℝ) * h from
      integral_windowCount_of_supported D x T h hh (fun i _ => hx i),
    integral_finsetSum _ (fun k _ => he k)] at hbound
  rw [← hf.integral hh hx]
  apply hbound.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [E]
  rw [integral_indicator_const _ (hmeas k),smul_eq_mul,mul_comm]

/-- A fixed width at a fixed height. No implicit constants and no loss
in the exponent when passing from count tails to off-diagonal masks. -/
theorem Masked.exp_cut {T h B c : ℝ} {D : Finset (Copies T)}
    {f : Copies T → Copies T → ℕ} (hf : Masked T D f) (hdiag : ∀ i, f i i = 0)
    (hh : 0 ≤ h) (hx : ∀ i : Copies T, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T)
    (ht : 0 < T) (hB : 0 ≤ B) (hc : 0 < c)
    (htail : ∀ k : ℕ, volume.real {t : ℝ | (k:ℝ) < actualWindowCount T h t} / T ≤
      B * Real.exp (-c * (k:ℝ))) (J : ℕ) :
    h * ((∑ i, ∑ j, f i j : ℕ) : ℝ) ≤ 2 * (J : ℝ) * ((D.card : ℝ) * h) +
      (2*B/(1 - Real.exp (-c))^2) * Real.exp (-c * ((J:ℝ)+1)) * T := by
  apply (hf.cut_levels hdiag hh hx J).trans
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weighted_exp_levels hB hc J (Fintype.card (Copies T))) ht.le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc (2 * (k : ℝ))]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp (htail (J+k))) (by positivity)

/-- Uniform in the marked subset, the off-diagonal mask, and the integer cutoff. -/
theorem masked_exp_cut (hE : ExpTranslatedCountTail 1) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ (D : Finset (Copies T))
      (f : Copies T → Copies T → ℕ), Masked T D f → (∀ i, f i i = 0) → ∀ J : ℕ,
      ((∑ i, ∑ j, f i j : ℕ) : ℝ) / (Ncount 0 T : ℝ) ≤
        2 * (J : ℝ) * ((D.card : ℝ) / (Ncount 0 T : ℝ)) +
          2 * A * Real.exp (-c * ((J : ℝ) + 1)) := by
  obtain ⟨B,c,hB,hc,hq⟩ := hE
  let A := 2 * B / (1 - Real.exp (-c))^2
  have hA : 0 ≤ A := div_nonneg (by positivity) (sq_nonneg _)
  refine ⟨A,c,hA,hc,?_⟩
  have hcπ : 1 / (4 * Real.pi) < 1 / (2 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith only [Real.pi_pos])
  filter_upwards [hq, eventually_supported_width 1, eventually_count_ge_log_of_lt hcπ,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T htail hsup hn ht hN
  intro D f hf hdiag J
  let h := 1 / (Real.log T / (2 * Real.pi))
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hh : 0 < h := by unfold h; positivity
  have hN' : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hx (i : Copies T) : h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T :=
    ⟨(hsup 1 zero_le_one le_rfl).2 i,(mem_cutoff.mp i.1.2).2.2⟩
  have hm : T ≤ 2 * (Ncount 0 T : ℝ) * h := by
    calc
      T = 2 * (1 / (4 * Real.pi) * T * Real.log T) * h := by
        unfold h
        field_simp [Real.pi_ne_zero]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) hh.le
  have hb := hf.exp_cut hdiag hh.le hx ht0 hB hc htail J
  have hv := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ A * Real.exp (-c * ((J:ℝ)+1)) by positivity)
  change _ ≤ _ + A * Real.exp (-c * ((J:ℝ)+1)) * T at hb
  rw [div_le_iff₀ hN', add_mul, mul_assoc (2 * (J : ℝ)), div_mul_cancel₀ _ hN'.ne']
  apply le_of_mul_le_mul_left _ hh
  linarith only [hb,hv]

/-- The exact integer stopping rule for the upper bound. The forward
difference changes sign when the displayed exponential drops below δ. -/
def cutCost (A c δ : ℝ) (J : ℕ) : ℝ :=
  2 * (J : ℝ) * δ + 2 * A * Real.exp (-c * ((J : ℝ) + 1))

theorem cutCost_step (A c δ : ℝ) (J : ℕ) :
    cutCost A c δ (J+1) - cutCost A c δ J =
      2 * (δ - A * (1 - Real.exp (-c)) * Real.exp (-c * ((J : ℝ) + 1))) := by
  unfold cutCost
  rw [Nat.cast_add, Nat.cast_one,
    show -c * ((J : ℝ) + 1 + 1) = -c + -c * ((J : ℝ) + 1) by ring, Real.exp_add]
  ring

theorem cutCost_min {A c δ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) {J : ℕ}
    (hstop : A * (1 - Real.exp (-c)) * Real.exp (-c * ((J : ℝ) + 1)) ≤ δ)
    (hfirst : ∀ j : ℕ, j < J →
      δ ≤ A * (1 - Real.exp (-c)) * Real.exp (-c * ((j : ℝ) + 1))) (K : ℕ) :
    cutCost A c δ J ≤ cutCost A c δ K := by
  rcases le_total J K with h | h
  · induction K, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply ih.trans
      rw [← sub_nonneg, cutCost_step]
      apply mul_nonneg (by norm_num)
      apply sub_nonneg.mpr
      refine le_trans ?_ hstop
      have he : Real.exp (-c) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hc.le)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (sub_nonneg.mpr he))
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (add_le_add (by exact_mod_cast hk) le_rfl)
        (neg_nonpos.mpr hc.le)
  · have hreverse (n : ℕ) (hn : K ≤ n) : n ≤ J → cutCost A c δ n ≤ cutCost A c δ K := by
      induction n, hn using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ n _ ih =>
        intro hn
        apply le_trans _ (ih (by omega))
        rw [← sub_nonpos, cutCost_step]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (sub_nonpos.mpr (hfirst n (by omega)))
    exact hreverse J h le_rfl

/-- The floor of x/c already suffices. The off-diagonal correction
makes the exponential argument J+1, eliminating a rounding surcharge. -/
theorem masked_exp_rate (hE : ExpTranslatedCountTail 1) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ (D : Finset (Copies T))
      (f : Copies T → Copies T → ℕ), Masked T D f → (∀ i, f i i = 0) →
      ∀ B x : ℝ, 0 ≤ B → 0 ≤ x →
        (D.card : ℝ) / (Ncount 0 T : ℝ) ≤ B * Real.exp (-x) →
        ((∑ i, ∑ j, f i j : ℕ) : ℝ) / (Ncount 0 T : ℝ) ≤
          2 * (B * (x / c) + A) * Real.exp (-x) := by
  obtain ⟨A,c,hA,hc,hh⟩ := masked_exp_cut hE
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [hh] with T h
  intro D f hf hdiag B x hB hx hm
  let J := ⌊x / c⌋₊
  have hlo : (J : ℝ) ≤ x / c := Nat.floor_le (div_nonneg hx hc.le)
  have hhi : x / c < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : Real.exp (-c * ((J : ℝ) + 1)) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by linarith only [(div_lt_iff₀ hc).mp hhi])
  apply (h D f hf hdiag J).trans
  apply (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 2))
      hm (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * A))).trans_eq
  ring

/-- Uniform over all moving exclusions, including marks chosen from the data. -/
theorem omitted_exp_rate (hE : ExpTranslatedCountTail 1) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ E : Set ℂ,
      ∀ B x : ℝ, 0 ≤ B → 0 ≤ x →
      ((omittedLabels T E).card : ℝ) / (Ncount 0 T : ℝ) ≤ B * Real.exp (-x) →
      (omittedCollisions T E : ℝ) / (Ncount 0 T : ℝ) ≤
        2 * (B * (x / c) + A) * Real.exp (-x) := by
  obtain ⟨A,c,hA,hc,hh⟩ := masked_exp_rate hE
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [hh] with T h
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

/-- No loss of a fixed fraction of the Selberg exponent. The same bound
holds for every strip displacement d, including zero. -/
theorem selberg_exp_rate {a : ℝ} (ha : 0 ≤ a) (hD : UniformSelbergDensity a)
    (hE : ExpTranslatedCountTail 1) :
    ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc (0 : ℝ) (1/2),
      let x := a * Real.log T * d
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        2 * (B * (x / c) + A) * Real.exp (-x) := by
  obtain ⟨A,c,hA,hc,hh⟩ := omitted_exp_rate hE
  obtain ⟨B,hB,hd⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  refine ⟨A,B,c,hA,hB,hc,?_⟩
  filter_upwards [hh,hd,eventually_gt_atTop (1 : ℝ)] with T h ht ht1
  intro d hmem
  refine h _ _ _ hB (mul_nonneg (mul_nonneg ha (Real.log_pos ht1).le) hmem.1) ?_
  rw [← outside_label_count]
  simpa only [neg_mul] using ht d hmem

/-- Only the window tail is assumed here. The count at the narrower
Ingham density edge is already available uniformly in the surplus g. -/
theorem ingham_exp_rate (hE : ExpTranslatedCountTail 1) :
    ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      (omittedCollisions T (outsideStrip (inghamDensityBandEdge T g - 1/2)) : ℝ) /
        (Ncount 0 T : ℝ) ≤ 2 * (B * (g / c) + A) * Real.exp (-g) := by
  obtain ⟨A,c,hA,hc,hh⟩ := omitted_exp_rate hE
  obtain ⟨C,hC,hb⟩ := ingham_movingBand_count_bound
  refine ⟨A,32 * Real.pi * C,c,hA,by positivity,hc,?_⟩
  filter_upwards [hh,hb,eventually_count_ge_log,eventually_count_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hw hn hN hL
  intro g hg
  refine h _ _ _ (by positivity) hg ?_
  have hl := zero_lt_one.trans_le hL
  have he : 1/2 ≤ inghamDensityBandEdge T g := by
    unfold inghamDensityBandEdge
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (mul_nonneg (by norm_num) hg)) hl.le)
  have hs : 3 * Real.log (Real.log T) + (g - Real.log (Real.log T)) =
      (4/3) * Real.log T * (inghamDensityBandEdge T g - 1/2) := by
    unfold inghamDensityBandEdge
    field_simp
    ring
  have hu := hw _ _ he hs.le
  rw [neg_sub, sub_eq_add_neg (Real.log (Real.log T)) g, Real.exp_add, Real.exp_log hl] at hu
  rw [← outside_label_count, div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ))]
  have hf := strictTail_le_twice_inclusive T _ (sub_nonneg.mpr he)
  rw [show 1/2 + (inghamDensityBandEdge T g - 1/2) = inghamDensityBandEdge T g by ring] at hf
  refine hf.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  calc
    _ = (32*Real.pi*C*Real.exp (-g)) * ((1/(16*Real.pi))*T*Real.log T) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

#print axioms marked_occupancy_levels
#print axioms weighted_exp_levels
#print axioms Masked.exp_cut
#print axioms cutCost_min
#print axioms masked_exp_rate
#print axioms selberg_exp_rate
#print axioms ingham_exp_rate

end RiemannResearch.Analysis.CriticalSignDetector
