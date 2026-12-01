import RiemannResearch.Analysis.MicroscopicRankCover
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting long-rank pairs inside a translated microscopic window

In a window containing K consecutive chronological labels, exactly
(K-J).choose 2 label pairs have index separation greater than J. This is the
pointwise majorant for the prefix pair-covering integral, including ties.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ZeroDPPCorrelation ZeroDPPCollisionLoss ZeroDPPVacancyDensity

/-- Ordered increasing labels at index separation strictly greater than J. -/
theorem range_rank_pair_count (K J : ℕ) :
    (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
      if i+J<j then (1 : ℕ) else 0) = (K-J).choose 2 := by
  classical
  induction K with
  | zero => simp
  | succ K ih =>
    have hrow : (∑ j ∈ Finset.range K, if K+J<j then (1:ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (by have := Finset.mem_range.mp hj; omega)]
    have hfilter : (Finset.range K).filter (fun i => i+J<K) = Finset.range (K-J) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hcol : (∑ i ∈ Finset.range K, if i+J<K then (1:ℕ) else 0) = K-J := by
      simp only [Finset.sum_boole, hfilter, Finset.card_range] <;> rfl
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hrow, hcol, ih,
      if_neg (show ¬ K+J<K by omega), add_zero, zero_add]
    by_cases hj : J ≤ K
    · rw [show K+1-J = (K-J)+1 by omega, Nat.choose_succ_succ' (K-J) 1,
        Nat.choose_one_right, Nat.add_comm]
    · rw [show K+1-J=0 by omega, show K-J=0 by omega]
      simp

/-- A nonempty finite order-convex set of chronological labels is an
interval. Translating the interval preserves every index separation. -/
theorem convex_rank_pair_count (s : Finset ℕ) (J : ℕ)
    (conv : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℕ, i≤k → k≤j → k∈s) :
    (∑ i ∈ s, ∑ j ∈ s, if i+J<j then (1:ℕ) else 0) = (s.card-J).choose 2 := by
  classical
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have hI : s = Finset.Ico a (b+1) := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hk, Nat.lt_succ_of_le (Finset.le_max' _ _ hk)⟩
      · intro hk
        obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
        exact conv a (Finset.min'_mem _ hs) b (Finset.max'_mem _ hs) k hl (Nat.le_of_lt_succ hr)
    rw [hI, Nat.card_Ico]
    simp_rw [Finset.sum_Ico_eq_sum_range]
    have eqv (i j : ℕ) : a+i+J<a+j ↔ i+J<j := by omega
    simp_rw [eqv]
    exact range_rank_pair_count _ J
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

def windowLabels (n : ℕ) (x : ℕ → ℝ) (T H t : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun k => t ∈ Ioc (max 0 (x k-H)) (min T (x k)))

lemma windowLabels_card (n : ℕ) (x : ℕ → ℝ) (T H t : ℝ) :
    windowCount (Finset.range n) x T H t = ((windowLabels n x T H t).card : ℝ) := by
  simp [windowLabels, windowCount, windowPulse, pulse, Set.indicator, Finset.sum_boole]

private theorem windowLabels_convex (n : ℕ) {x : ℕ → ℝ} (hm : Monotone x)
    (T H t : ℝ) :
    ∀ i ∈ windowLabels n x T H t, ∀ j ∈ windowLabels n x T H t,
      ∀ k : ℕ, i≤k → k≤j → k∈windowLabels n x T H t := by
  intro i hi j hj k hik hkj
  obtain ⟨_,hiw⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hjw⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_lt (Finset.mem_range.mp hj')), ?_⟩
  simp only [Set.mem_Ioc, max_lt_iff, le_min_iff] at hiw hjw ⊢
  exact ⟨⟨hiw.1.1, lt_of_le_of_lt (sub_le_sub_right (hm hkj) H) hjw.1.2⟩,
         ⟨hiw.2.1, hiw.2.2.trans (hm hik)⟩⟩

/-- The translated-window pair cover with the exact pointwise rank majorant. -/
theorem rankTailCount_binomial_cover {n J : ℕ} {x : ℕ → ℝ} {T h : ℝ}
    (hmono : Monotone x) (hx : ∀ i < n, 2*h ≤ x i ∧ x i ≤ T)
    {g : ℝ → ℝ} (hg : Integrable g)
    (hdom : ∀ t, (((windowLabels n x T (2*h) t).card - J).choose 2 : ℝ) ≤ g t) :
    h * rankTailCount n J x h ≤ ∫ t : ℝ, g t := by
  classical
  let term (i j : ℕ) (t : ℝ) := if i + J < j ∧ x j - x i ≤ h then
    windowPulse T (2*h) (x i) t * windowPulse T (2*h) (x j) t else 0
  have hterm (i j : ℕ) : Integrable (term i j) := by
    by_cases hc : i + J < j ∧ x j - x i ≤ h
    · simpa only [term, if_pos hc] using windowPulse_mul_integrable T (2*h) (x i) (x j)
    · simp only [term, if_neg hc]
      simp
  have hmass (i j : ℕ) (hi : i < n) (hj : j < n) :
      h * (if i + J < j ∧ x j - x i ≤ h then (1 : ℝ) else 0) ≤ ∫ t, term i j t := by
    by_cases hc : i + J < j ∧ x j - x i ≤ h
    · simp only [term, if_pos hc, mul_one]
      simp_rw [windowPulse, pulse_mul]
      rw [integral_pulse, min_eq_right (hx i hi).2, min_eq_right (hx j hj).2,
        max_eq_right (sub_nonneg.mpr (hx i hi).1), max_eq_right (sub_nonneg.mpr (hx j hj).1),
        overlap_triangle, abs_of_nonpos (sub_nonpos.mpr (hmono (by omega)))]
      exact (show h ≤ 2*h - -(x i - x j) by linarith [hc.2]).trans (le_max_left _ _)
    · simp only [term, if_neg hc, mul_zero, integral_zero, le_rfl]
  have hpoint (t : ℝ) : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, term i j t) ≤
      (((windowLabels n x T (2*h) t).card - J).choose 2 : ℝ) := by
    let s := windowLabels n x T (2*h) t
    have hcount := convex_rank_pair_count s J (windowLabels_convex n hmono T (2*h) t)
    have hreal : (∑ i ∈ s, ∑ j ∈ s, if i+J<j then (1:ℝ) else 0) =
        ((s.card-J).choose 2 : ℝ) := by exact_mod_cast hcount
    change _ ≤ ((s.card-J).choose 2 : ℝ)
    rw [← hreal]
    simp only [s, windowLabels, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hiw : t ∈ Ioc (max 0 (x i-2*h)) (min T (x i))
    · rw [if_pos hiw]
      apply Finset.sum_le_sum
      intro j hj
      by_cases hjw : t ∈ Ioc (max 0 (x j-2*h)) (min T (x j))
      · by_cases hr : i+J<j
        · by_cases hf : x j - x i ≤ h
          · have hf' : x j ≤ h+x i := by linarith only [hf]
            simp [term, hr, hf, hf', windowPulse, pulse, Set.indicator_of_mem hiw,
              Set.indicator_of_mem hjw, hjw]
          · have hf' : ¬ x j ≤ h+x i := by
              intro he
              exact hf (by linarith only [he])
            simp [term, hr, hf, hf', hjw]
        · simp [term, hr, hjw]
      · simp [term, windowPulse, pulse, Set.indicator_of_notMem hjw, hjw]
    · rw [if_neg hiw]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hc : i+J<j ∧ x j - x i ≤ h
      · simp only [term,if_pos hc,windowPulse,pulse,Set.indicator_of_notMem hiw,zero_mul]
      · simp only [term,if_neg hc]
  calc
    h * rankTailCount n J x h ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ t, term i j t := by
      simp only [rankTailCount, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hmass i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ = ∫ t, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, term i j t := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
    _ ≤ ∫ t : ℝ, g t := integral_mono
      (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j)))
      hg (fun t => (hpoint t).trans (hdom t))

theorem eventually_actual_binomial_cover {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℝ in atTop, ∀ (J : ℕ) (g : ℝ → ℝ), Integrable g →
      (∀ t, ((translatedWindowCard T (2*q / (Real.log T / (2*Real.pi))) t - J).choose 2 : ℝ) ≤ g t) →
      actualRankTail T q J ≤ (∫ t, g t) / (T*q) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_supported_width (2*q)] with T hT hfloor
  intro J g hg hdom
  let L := Real.log T / (2*Real.pi)
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have ht : 0 < T := zero_lt_one.trans hT
  have hw : 2*(q/L) = 2*q/L := by ring
  have hsup (i : ℕ) (hi : i < Ncount 0 T) :
      2*(q/L) ≤ cutoffOrdinate T i ∧ cutoffOrdinate T i ≤ T := by
    obtain ⟨c,hc⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem hi)
    rw [hw, ← hc]
    exact ⟨(hfloor (2*q) (by positivity) le_rfl).2 c, (mem_cutoff.mp c.1.2).2.2⟩
  have hh := rankTailCount_binomial_cover (J := J) (cutoffOrdinate_monotone T) hsup hg
    (fun t => by
      have he := actualWindowCount_eq_card T (2*q/L) t
      have he' : ((windowLabels (Ncount 0 T) (cutoffOrdinate T) T (2*(q/L)) t).card : ℝ) =
          (translatedWindowCard T (2*q/L) t : ℝ) := by
        rw [← windowLabels_card, sorted_window_eq_actual, hw]
        exact he
      have hn : (windowLabels (Ncount 0 T) (cutoffOrdinate T) T (2*(q/L)) t).card =
          translatedWindowCard T (2*q/L) t := by exact_mod_cast he'
      rw [hn]
      exact hdom t)
  have hden : normalizer T = T*L := by dsimp [normalizer,L]; ring
  unfold actualRankTail
  rw [hden]
  change rankTailCount (Ncount 0 T) J (cutoffOrdinate T) (q/L) / (T*L) ≤ (∫ t, g t)/(T*q)
  rw [div_le_div_iff₀ (mul_pos ht hL) (mul_pos ht hq)]
  have hh' := (div_le_iff₀ hL).mp (show
      (q * rankTailCount (Ncount 0 T) J (cutoffOrdinate T) (q/L)) / L ≤ ∫ t, g t by
    convert hh using 1
    ring)
  nlinarith only [mul_le_mul_of_nonneg_left hh' ht.le]


private lemma twice_cast_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    nlinarith only [ih]

private lemma rankBinomial_le_half_square {K J : ℕ} (h : J ≤ K) :
    ((K-J).choose 2 : ℝ) ≤ ((K : ℝ)-(J : ℝ))^2 / 2 := by
  have he := twice_cast_choose_two (K-J)
  rw [Nat.cast_sub h] at he
  have hk : (J : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
  nlinarith only [he, hk]

/-- Weighted AM–GM on the rank threshold and the excess over it. The two
scaled inputs coincide when the total count is the threshold times (p+2)/p. -/
private lemma half_square_le_sharp_rpow {k j p : ℝ} (hp : 0 < p) (hj : 0 < j)
    (hjk : j ≤ k) :
    (k-j)^2 / 2 ≤ (2*p^p / (p+2)^(p+2)) * k^(p+2) / j^p := by
  have hs : 0 < p+2 := by linarith
  have ha : 0 ≤ j/p := (div_pos hj hp).le
  have hb : 0 ≤ (k-j)/2 := div_nonneg (sub_nonneg.mpr hjk) (by norm_num)
  have hweights : p/(p+2) + 2/(p+2) = 1 := by
    field_simp [hs.ne']
  have hmean := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg hp.le hs.le) (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.le)
    ha hb hweights
  have hsum : p/(p+2)*(j/p) + 2/(p+2)*((k-j)/2) = k/(p+2) := by
    field_simp [hp.ne', hs.ne']
    ring
  rw [hsum] at hmean
  have h := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hmean hs.le
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, div_mul_cancel₀ _ hs.ne',
    div_mul_cancel₀ _ hs.ne', Real.rpow_two, Real.div_rpow hj.le hp.le,
    Real.div_rpow (hj.le.trans hjk) hs.le] at h
  have hpp := Real.rpow_pos_of_pos hp p
  have hjp := Real.rpow_pos_of_pos hj p
  calc
    (k-j)^2 / 2 =
        (2 * p^p / j^p) * ((j^p / p^p) * ((k-j)/2)^2) := by
      field_simp [hpp.ne',hjp.ne']
    _ ≤ (2 * p^p / j^p) * (k^(p+2) / (p+2)^(p+2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Sharp power bound for the exact long-rank pair count, for any real
exponent p > 0. The subtraction on the left is truncated in ℕ. -/
theorem rankBinomial_le_rpow (K J : ℕ) {p : ℝ} (hp : 0 < p) (hJ : 0 < J) :
    ((K-J).choose 2 : ℝ) ≤
      (2*p^p / (p+2)^(p+2)) * (K : ℝ)^(p+2) / (J : ℝ)^p := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  by_cases hk : J ≤ K
  · exact (rankBinomial_le_half_square hk).trans
      (half_square_le_sharp_rpow hp hj (by exact_mod_cast hk))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk)]
    simp only [Nat.choose_zero_succ, Nat.cast_zero]
    positivity

private lemma half_square_le_fourth {k j : ℝ} (hj : 0 < j) (hjk : j ≤ k) :
    (k-j)^2 / 2 ≤ k^4 / (32*j^2) := by
  have hlin : 4*j*(k-j) ≤ k^2 := by nlinarith only [sq_nonneg (k-2*j)]
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hjk)) hlin 2
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hpow]

/-- A real center can be used at every integer cutoff strictly above it. -/
theorem rankBinomial_le_centered_fourth (K J : ℕ) {m : ℝ} (hJ : m < (J : ℝ)) :
    ((K-J).choose 2 : ℝ) ≤ |(K : ℝ)-m|^4 / (32*((J : ℝ)-m)^2) := by
  by_cases hk : J ≤ K
  · have hjk : (J : ℝ) ≤ K := by exact_mod_cast hk
    rw [abs_of_nonneg (sub_nonneg.mpr (hJ.le.trans hjk))]
    have h := half_square_le_fourth (sub_pos.mpr hJ) (sub_le_sub_right hjk m)
    rw [show (K:ℝ)-m-((J:ℝ)-m) = (K:ℝ)-J by ring] at h
    exact (rankBinomial_le_half_square hk).trans h
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk)]
    simp only [Nat.choose_zero_succ, Nat.cast_zero]
    positivity

/-- The fourth-moment coefficient for uncentered counts is 1/32. -/
theorem rankBinomial_le_fourth (K J : ℕ) (hJ : 0 < J) :
    ((K-J).choose 2 : ℝ) ≤ (K : ℝ)^4 / (32*(J : ℝ)^2) := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  simpa only [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using
    (rankBinomial_le_centered_fourth K J hj)

/-- Cutoffs J with K = 2J force the coefficient 1/32 in any bound of this
form that is uniform over all integer counts and cutoffs. -/
theorem rankBinomial_fourth_coefficient_optimal {c : ℝ}
    (h : ∀ K J : ℕ, 0 < J →
      ((K-J).choose 2 : ℝ) ≤ c * (K : ℝ)^4 / (J : ℝ)^2) : 1/32 ≤ c := by
  by_contra! hc
  have hd : 0 < 1-32*c := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (1/(1-32*c))
  have hjpos : (0:ℝ) < j := (div_pos (by norm_num) hd).trans hj
  have hjnat : 0 < j := by exact_mod_cast hjpos
  have hchosen := h (j+j) j hjnat
  rw [show j+j-j=j by omega, Nat.cast_add] at hchosen
  have hsmall : (j.choose 2 : ℝ) ≤ 16*c*(j:ℝ)^2 := by
    calc
      _ ≤ _ := hchosen
      _ = _ := by
        field_simp [hjpos.ne']
        ring
  have hlarge := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hj) hjpos
  nlinarith only [hlarge, hsmall, twice_cast_choose_two j]

end RiemannResearch.Analysis.MicroscopicRankCover
