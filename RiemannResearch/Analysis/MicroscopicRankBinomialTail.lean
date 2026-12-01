import RiemannResearch.Analysis.MicroscopicRankBinomialCover
import RiemannResearch.Analysis.MicroscopicCountTail

/-! # The rank tail preserves the count-tail exponent

The exact shifted binomial counts successive exceedance levels with weights
one, two, three, and so on. The offset J enters the exponential bound once,
leaving the same exponent c as in the count-tail premise.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ZeroDPPCorrelation ZeroDPPCollisionLoss ZeroDPPVacancyDensity
open MicroscopicCountTail

private theorem sum_succ_choose (m : ℕ) :
    (∑ r ∈ Finset.range m, (r+1)) = (m+1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right]
    change (m+1).choose 2 + (m+1) = (m+1) + (m+1).choose 2
    exact Nat.add_comm _ _

theorem binomial_rank_layers (N k J : ℕ) (hk : k ≤ N) :
    (∑ r ∈ Finset.range N, if J+r+1<k then r+1 else 0) = (k-J).choose 2 := by
  classical
  have hs : (Finset.range N).filter (fun r => J+r+1<k) = Finset.range (k-J-1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hs, sum_succ_choose]
  by_cases h : J<k
  · rw [show k-J-1+1 = k-J by omega]
  · rw [show k-J=0 by omega]
    simp

private theorem level_measure_ne_top (T h : ℝ) (J : ℕ) :
    volume {t : ℝ | (J:ℝ) < actualWindowCount T h t} ≠ ⊤ := by
  let K := actualWindowCount T h
  let S := {t : ℝ | (J:ℝ) < K t}
  have hsub : S ⊆ Ioc 0 T := by
    intro t ht
    by_contra hnot
    have hs := windowCount_mul_support (Finset.univ : Finset (Copies T))
      (fun i => i.1.1.im) T h t
    change K t * pulse 0 T t = K t at hs
    simp [pulse, Set.indicator_of_notMem hnot] at hs
    change (J : ℝ) < K t at ht
    linarith [Nat.cast_nonneg (α := ℝ) J]
  exact ne_of_lt ((measure_mono hsub).trans_lt (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top))


/-- Uniform count exceedances with the named constants yield the identical
decay exponent for chronological pair ranks, including repeated ordinates. -/
theorem eventually_rankTail_same_exponent {q A c : ℝ} (hq : 0<q)
    (hA : 0≤A) (hc : 0<c)
    (hTail : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      volume.real {t : ℝ | (n:ℝ) < actualWindowCount T
        (2*q / (Real.log T / (2*Real.pi))) t} / T ≤ A*Real.exp (-c*(n:ℝ))) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ,
      actualRankTail T q J ≤ B*Real.exp (-c*(J:ℝ)) := by
  classical
  let f : ℕ → ℝ := fun r => ((r:ℝ)+1)*Real.exp (-c*((r:ℝ)+1))
  have hf : Summable f := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 1 hc)
    simpa only [f, Nat.cast_add, Nat.cast_one, pow_one] using h
  have hf0 (r : ℕ) : 0≤f r := by dsimp [f]; positivity
  refine ⟨A*(∑' r, f r)/q, div_nonneg (mul_nonneg hA (tsum_nonneg hf0)) hq.le, ?_⟩
  filter_upwards [hTail,eventually_actual_binomial_cover hq,eventually_gt_atTop (0:ℝ)]
    with T hbT hcover hT
  intro J
  let h := 2*q/(Real.log T/(2*Real.pi))
  let N := Fintype.card (Copies T)
  let S := fun n : ℕ => {t : ℝ | (n:ℝ) < actualWindowCount T h t}
  let W := fun r : ℕ => (S (J+r+1)).indicator (fun _ : ℝ => (r:ℝ)+1)
  have hm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const (actual_count_measurable T h)
  have hi (r : ℕ) : Integrable (W r) :=
    (integrable_indicator_iff (hm (J+r+1))).2
      (integrableOn_const (level_measure_ne_top T h (J+r+1)))
  have hsum := hcover J (fun t => ∑ r ∈ Finset.range N, W r t)
      (integrable_finsetSum _ (fun r _ => hi r)) (fun t => by
    have hk : translatedWindowCard T h t ≤ N :=
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    have hlev := binomial_rank_layers N (translatedWindowCard T h t) J hk
    have hv : (∑ r ∈ Finset.range N,
        if J+r+1 < translatedWindowCard T h t then ((r:ℝ)+1) else 0) =
        ((translatedWindowCard T h t-J).choose 2 : ℝ) := by exact_mod_cast hlev
    have hs (r : ℕ) : t ∈ S (J+r+1) ↔ J+r+1 < translatedWindowCard T h t := by
      change ((J+r+1:ℕ):ℝ) < actualWindowCount T h t ↔ _
      rw [actualWindowCount_eq_card]
      exact_mod_cast (Iff.rfl : J+r+1 < translatedWindowCard T h t ↔ _)
    change ((translatedWindowCard T h t-J).choose 2 : ℝ) ≤ _
    simpa only [W, Set.indicator, hs] using hv.symm.le)
  rw [integral_finsetSum _ (fun r _ => hi r)] at hsum
  let E := Real.exp (-c*(J:ℝ))
  have hE : 0≤A*E := mul_nonneg hA (Real.exp_pos _).le
  have hbound : (∑ r ∈ Finset.range N, ∫ t : ℝ, W r t)/T ≤
      (A*E)*(∑' r, f r) := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ r ∈ Finset.range N, (A*E)*f r := by
        apply Finset.sum_le_sum
        intro r _
        dsimp only [W]
        rw [integral_indicator_const _ (hm (J+r+1)), smul_eq_mul, mul_comm, mul_div_assoc]
        have hx := mul_le_mul_of_nonneg_left (hbT (J+r+1)) (by positivity : 0≤(r:ℝ)+1)
        apply hx.trans_eq
        simp only [Nat.cast_add,Nat.cast_one]
        have hsplit : -c*((J:ℝ)+(r:ℝ)+1) = -c*(J:ℝ) + -c*((r:ℝ)+1) := by ring
        rw [hsplit,Real.exp_add]
        dsimp [E,f]
        ring
      _ = (A*E)*(∑ r ∈ Finset.range N, f r) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun r _ => hf0 r)) hE
  calc
    actualRankTail T q J ≤ _ := hsum
    _ = ((∑ r ∈ Finset.range N, ∫ t : ℝ, W r t)/T)/q := (div_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hbound hq.le
    _ = _ := by dsimp [E]; ring

end RiemannResearch.Analysis.MicroscopicRankCover
