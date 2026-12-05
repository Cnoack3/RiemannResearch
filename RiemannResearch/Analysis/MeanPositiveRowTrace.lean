import RiemannResearch.Analysis.PositiveFractionPrimeRows
import RiemannResearch.Analysis.ReflectedRowTraceBounds
import Mathlib.Order.Interval.Finset.Fin

/-!
# Fixed-prefix displacement from the mean positive row trace

In each row first sum the signed central cosine-cosh averages over all
positive-height occurrences through H, with multiplicity. Then take the
positive part of the resulting row trace and average over the n rows.
Simultaneous phase alignment on an entire interval of rows yields a
constant-factor lower bound at the full horizontal displacement exponent.
The constants and onset depend on H, which is held fixed throughout.

For each nonempty prefix the mean itself is of order Q_n^d, where Q_n is
the largest included prime and d the maximum absolute displacement.
Adding 1 before taking the logarithm gives a single growth statement
covering empty prefixes as well. Bounding this mean on a cofinal sequence
of array sizes is equivalent to criticality of the entire fixed prefix.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Positive part after summing the signed trace in each row, followed
by the mean under the uniform distribution on all rows. At n = 0 the
value is zero by the convention for division in the reals. -/
def meanPositiveRowTrace (H : ℝ) (n : ℕ) : ℝ :=
  (∑ j : Fin n, max (reflectedPrimeRowTrace H n j) 0) / (n : ℝ)

theorem meanPositiveRowTrace_nonneg (H : ℝ) (n : ℕ) : 0 ≤ meanPositiveRowTrace H n :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (Nat.cast_nonneg n)

theorem meanPositiveRowTrace_upper (H : ℝ) (n : ℕ) :
    meanPositiveRowTrace H n ≤ (Ncount 0 H : ℝ) * Real.exp (fixedPrefixDisplacement H * lastLog n) := by
  let B := (Ncount 0 H : ℝ) * Real.exp (fixedPrefixDisplacement H * lastLog n)
  have hB : 0 ≤ B := by unfold B; positivity
  change _ ≤ B
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hz : meanPositiveRowTrace H n = 0 := by rw [hn]; simp [meanPositiveRowTrace]
    exact hz.le.trans hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hn').mpr
  calc
    (∑ j : Fin n, max (reflectedPrimeRowTrace H n j) 0) ≤ ∑ _j : Fin n, B :=
      Finset.sum_le_sum (fun j _ => max_le ((le_abs_self _).trans (reflectedPrimeRowTrace_upper H j)) hB)
    _ = B * (n : ℝ) := by simp [nsmul_eq_mul,mul_comm]

theorem primeRowInterval_card_lower {n : ℕ} (l u : Fin n) :
    (u.val : ℝ) - (l.val : ℝ) ≤ ((Finset.Icc l u).card : ℝ) := by
  have h : u.val ≤ (Finset.Icc l u).card + l.val := by
    rw [Fin.card_Icc]
    omega
  have h' : (u.val : ℝ) ≤ ((Finset.Icc l u).card : ℝ) + (l.val : ℝ) := by exact_mod_cast h
  linarith only [h']

/-- The mean is bounded below by the contribution of the whole aligned
interval. This estimate uses the signed row trace as a unit before taking
its positive part. -/
theorem meanPositiveRowTrace_lower_of_interval {H δ C : ℝ} {n : ℕ}
    (hi : AlignedPrimeRowInterval H δ C n) {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    δ * (Real.exp (|ρ.re - 1/2| * (lastLog n - C)) / 4) ≤ meanPositiveRowTrace H n := by
  classical
  obtain ⟨l,u,hw,hr⟩ := hi
  have hn : 0 < n := Nat.zero_lt_of_lt l.isLt
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let I := Finset.Icc l u
  let A := Real.exp (|ρ.re - 1/2| * (lastLog n - C)) / 4
  let f := fun j : Fin n => max (reflectedPrimeRowTrace H n j) 0
  have hA : 0 ≤ A := by unfold A; positivity
  have hI : δ * (n:ℝ) ≤ (I.card : ℝ) := hw.trans (primeRowInterval_card_lower l u)
  have hlow : ∀ j ∈ I, A ≤ f j := by
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact (reflectedPrimeRowTrace_lower_of_aligned j (hr j hl hu) hρ).trans (le_max_left _ _)
  change δ * A ≤ (∑ j : Fin n, f j) / (n : ℝ)
  apply (le_div_iff₀ hn').mpr
  calc
    (δ * A) * (n:ℝ) = (δ * (n:ℝ)) * A := by ring
    _ ≤ (I.card:ℝ) * A := mul_le_mul_of_nonneg_right hI hA
    _ = ∑ _j ∈ I, A := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ I, f j := Finset.sum_le_sum hlow
    _ ≤ ∑ j : Fin n, f j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)

theorem eventually_meanPositiveRowTrace_lower_of_mem {H : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (|ρ.re - 1/2| * lastLog n) ≤ meanPositiveRowTrace H n := by
  obtain ⟨δ,hd,C,hr⟩ := positiveIntervalAlignedPrimeRows H
  let d := |ρ.re - 1/2|
  refine ⟨δ * (Real.exp (-(d*C)) / 4),by positivity,?_⟩
  filter_upwards [hr] with n h
  calc
    _ = δ * (Real.exp (d * (lastLog n - C)) / 4) := by
      change (δ * (Real.exp (-(d*C))/4)) * Real.exp (d * lastLog n) = _
      rw [show d * (lastLog n-C) = -(d*C) + d * lastLog n by ring,Real.exp_add]
      ring
    _ ≤ _ := meanPositiveRowTrace_lower_of_interval h hρ

theorem eventually_meanPositiveRowTrace_lower {H : ℝ} (h : (ActualZeroOrdinate.cutoff H).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (fixedPrefixDisplacement H * lastLog n) ≤ meanPositiveRowTrace H n := by
  have hw : ∃ ρ ∈ ActualZeroOrdinate.cutoff H, |ρ.re - 1/2| = fixedPrefixDisplacement H := by
    rcases eq_or_lt_of_le (fixedPrefixDisplacement_nonneg H) with hd | hd
    · obtain ⟨ρ,hρ⟩ := h
      refine ⟨ρ,hρ,le_antisymm (displacement_le_fixedPrefixDisplacement hρ) ?_⟩
      rw [← hd]
      exact abs_nonneg _
    · exact exists_max_fixedPrefixDisplacement hd
  obtain ⟨ρ,hρ,he⟩ := hw
  rw [← he]
  exact eventually_meanPositiveRowTrace_lower_of_mem hρ

theorem meanPositiveRowTrace_log_growth_of_nonempty {H : ℝ}
    (h : (ActualZeroOrdinate.cutoff H).Nonempty) :
    Tendsto (fun n : ℕ => Real.log (meanPositiveRowTrace H n) / lastLog n)
      atTop (𝓝 (fixedPrefixDisplacement H)) := by
  obtain ⟨c,hc,hl⟩ := eventually_meanPositiveRowTrace_lower h
  apply log_growth_of_positive_exponential_bounds hc (show (0:ℝ) < (Ncount 0 H:ℝ)+1 by positivity)
  filter_upwards [hl] with n hn
  exact ⟨hn,(meanPositiveRowTrace_upper H n).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩

/-- Adding one inside the logarithm handles an empty prefix uniformly. -/
theorem meanPositiveRowTrace_log_growth (H : ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + meanPositiveRowTrace H n) / lastLog n)
      atTop (𝓝 (fixedPrefixDisplacement H)) := by
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (fixedPrefixDisplacement H * lastLog n) ≤ 1 + meanPositiveRowTrace H n := by
    rcases eq_or_lt_of_le (fixedPrefixDisplacement_nonneg H) with hd | hd
    · refine ⟨1,one_pos,?_⟩
      filter_upwards with n
      rw [← hd,zero_mul,Real.exp_zero,one_mul]
      linarith only [meanPositiveRowTrace_nonneg H n]
    · obtain ⟨ρ,hρ,_⟩ := exists_max_fixedPrefixDisplacement hd
      obtain ⟨c,hc,hl⟩ := eventually_meanPositiveRowTrace_lower (H := H) ⟨ρ,hρ⟩
      refine ⟨c,hc,?_⟩
      filter_upwards [hl] with n hn
      linarith only [hn]
  obtain ⟨c,hc,hl⟩ := hlow
  apply log_growth_of_positive_exponential_bounds hc (show (0:ℝ) < (Ncount 0 H:ℝ)+1 by positivity)
  filter_upwards [hl] with n hn
  refine ⟨hn,?_⟩
  have hy := Real.one_le_exp (mul_nonneg (fixedPrefixDisplacement_nonneg H) (lastLog_pos n).le)
  rw [add_mul,one_mul]
  linarith only [meanPositiveRowTrace_upper H n,hy]

theorem meanPositiveRowTrace_zero_growth_iff_critical (H : ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + meanPositiveRowTrace H n) / lastLog n) atTop (𝓝 0) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  rw [← fixedPrefixDisplacement_eq_zero_iff_critical H]
  have h := meanPositiveRowTrace_log_growth H
  exact ⟨tendsto_nhds_unique h,fun he => by rwa [he] at h⟩

theorem eventually_meanPositiveRowTrace_exceeds_of_offline {H : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) (hoff : ρ.re ≠ 1/2) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < meanPositiveRowTrace H n := by
  let d := |ρ.re - 1/2|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hoff)
  obtain ⟨c,hc,hl⟩ := eventually_meanPositiveRowTrace_lower_of_mem hρ
  filter_upwards [hl,lastLog_tendsto_atTop.eventually_gt_atTop ((B/c)/d)] with n hlo hL
  have h₁ : B/c < d * lastLog n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hL
  have h₂ : B/c < Real.exp (d * lastLog n) := by
    linarith only [h₁,Real.add_one_le_exp (d * lastLog n)]
  have h₃ : B < c * Real.exp (d * lastLog n) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp h₂
  exact h₃.trans_le hlo

/-- For a fixed prefix, boundedness of the mean positive row trace on
any cofinal set of array sizes is equivalent to criticality. -/
theorem fixedMeanPositiveRowTraceBound_iff_critical (H : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ meanPositiveRowTrace H n ≤ B) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  constructor
  · rintro ⟨B,hB⟩ ρ hρ
    by_contra hoff
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_meanPositiveRowTrace_exceeds_of_offline hρ hoff B)
    obtain ⟨n,hn,hu⟩ := hB N
    exact (not_lt.mpr hu) (hN n hn)
  · intro hc
    refine ⟨(Ncount 0 H:ℝ),fun N => ⟨N,le_rfl,?_⟩⟩
    have h := meanPositiveRowTrace_upper H N
    rwa [(fixedPrefixDisplacement_eq_zero_iff_critical H).mpr hc,zero_mul,Real.exp_zero,mul_one] at h

theorem cofinalMeanPositiveRowTraceBound_iff_RH :
    (∀ H : ℝ, ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ meanPositiveRowTrace H n ≤ B) ↔
      RiemannHypothesis := by
  simp_rw [fixedMeanPositiveRowTraceBound_iff_critical]
  exact MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.meanPositiveRowTrace_log_growth_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms meanPositiveRowTrace_log_growth_of_nonempty
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.meanPositiveRowTrace_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms meanPositiveRowTrace_log_growth
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.fixedMeanPositiveRowTraceBound_iff_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedMeanPositiveRowTraceBound_iff_critical
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalMeanPositiveRowTraceBound_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalMeanPositiveRowTraceBound_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
