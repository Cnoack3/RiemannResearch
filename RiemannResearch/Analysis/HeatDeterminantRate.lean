import RiemannResearch.Analysis.ShortHeatDeterminant
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.HeatDefectSlope
import RiemannResearch.Analysis.TwoScalePrimeSign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prime-only schedule and the exact growth of Gaussian determinant defects

Source: ShortDeterminantHorizon.md, quantitative corollary. We take the
Gaussian schedule j = k², H = k⁴. A subexponential error suffices even
for the exact growth limit. Only the power range tested is used.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate PrimePhasePassage.SharedArray

/-- The number of determinants to test, independent of the zeros. -/
def logHorizon (c : ℝ) (k : ℕ) : ℕ := ⌊c * (k:ℝ) * Real.log (2*(k:ℝ))⌋₊

theorem logHorizon_bounds {c : ℝ} (hc : 32 / Real.pi < c) :
    ∀ᶠ k : ℕ in atTop, 32 * heatCount k ≤ logHorizon c k ∧ 2 * logHorizon c k ≤ k^2 := by
  have hT : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ha : 1 / (2 * Real.pi) < c / 64 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ Real.pi_pos).mp hc]
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.comp hT)).const_mul (4*c)
  simp only [Function.comp_def, mul_zero, pow_one] at hlim
  filter_upwards [hT.eventually (eventually_count_le_log_of_lt ha),
    hT.eventually_ge_atTop 1,hlim.eventually_lt_const zero_lt_one] with k hn hk he
  have hp : 0 < 2*(k:ℝ) := by linarith
  constructor
  · apply Nat.le_floor
    unfold heatCount
    push_cast
    linarith only [hn]
  · rw [Real.exp_neg, Real.exp_log hp, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hp] at he
    have hc' : 0 < c := lt_trans (by positivity) hc
    have hl : 0 ≤ Real.log (2*(k:ℝ)) := Real.log_nonneg hk
    have hf : (logHorizon c k : ℝ) ≤ c * (k:ℝ) * Real.log (2*(k:ℝ)) :=
      Nat.floor_le (by positivity)
    have h : 2 * (logHorizon c k : ℝ) ≤ (k:ℝ)^2 := by
      linarith only [hf,mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast h

theorem logHorizon_eleven : 32 / Real.pi < 11 := by
  rw [div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_three]

/-- No bounded absolute error or square correction is required for a rate. -/
def RateComparison (P : ℕ → ℕ → ℝ) (M : ℕ → ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ 2*M k →
    |P k r - 2 * trace k r| ≤ heatScale b k r

theorem UnitComparison.rate {P : ℕ → ℕ → ℝ} (hs : UnitComparison P)
    {M : ℕ → ℕ} (hM : ∀ᶠ k in atTop, 2*M k ≤ k^2) : RateComparison P M := by
  intro b hb
  filter_upwards [hs,hM] with k h hn r hr hR
  exact (h r hr (hR.trans hn)).trans (heatScale_one_le hb.le k r)

/-- A fixed constant can be absorbed uniformly in every positive power. -/
theorem eventually_absorb_scale {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → C * heatScale a k m ≤ heatScale b k m := by
  have hk : Tendsto (fun k : ℕ => (k:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(hk.const_mul_atTop (sub_pos.mpr hab)).eventually_ge_atTop C] with k h m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [heatScale, heatScale, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hu : 0 ≤ (b-a)*(k:ℝ)^4 := mul_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left hm' hu]

/-- Any constant multiple of the proposed allowance works for exclusion.
Only the subexponential comparison is used, even at slope zero. -/
theorem strip_of_rate_bound {P : ℕ → ℕ → ℝ} {M : ℕ → ℕ}
    (hM : ∀ᶠ k in atTop, 32 * heatCount k ≤ M k) (hs : RateComparison P M)
    {b : ℝ} (hb : 0 ≤ b) (C : ℝ)
    (h : ∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ M k →
      P k m ^ 2 - P k (2*m) ≤ C * heatScale b k (2*m)) :
    maximalDisplacement ≤ b := by
  by_contra! hd
  obtain ⟨a,hba,ha⟩ := exists_between hd
  refine ha.not_ge (strip_of_count_bound (P := P) (hb.trans hba.le) ?_)
  refine (h.and_eventually (hM.and ((hs a (hb.trans_lt hba)).and
    (eventually_absorb_scale hba (4*C))))).mono ?_
  rintro k ⟨hg,hk,he,hu⟩
  constructor
  · exact fun r hr hR => he r hr (by have := hR.lt; omega)
  · intro m hm hN
    linarith only [hg m hm (by omega),hu (2*m) (by omega)]

/-- Include zero so that the statistic is defined even for empty blocks. -/
def determinantGrowth (P : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (k : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc 1 (M k)).image fun m =>
    Real.log (1 + max 0 (P k m ^ 2 - P k (2*m))) / (((2*m:ℕ):ℝ) * (k:ℝ)^4))).max'
    ⟨0,Finset.mem_insert_self _ _⟩

theorem determinantGrowth_nonneg (P : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (k : ℕ) :
    0 ≤ determinantGrowth P M k :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem determinantGrowth_le_iff (P : ℕ → ℕ → ℝ) (M : ℕ → ℕ)
    {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) :
    determinantGrowth P M k ≤ b ↔ ∀ m : ℕ, 0 < m → m ≤ M k →
      1 + (P k m ^ 2 - P k (2*m)) ≤ heatScale b k (2*m) := by
  constructor
  · intro h m hm hM
    have hp : 0 < ((2*m:ℕ):ℝ) * (k:ℝ)^4 := by positivity
    have hl : Real.log (1 + max 0 (P k m ^ 2 - P k (2*m))) / (((2*m:ℕ):ℝ) * (k:ℝ)^4)
        ≤ determinantGrowth P M k := by
      apply Finset.le_max'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hM⟩,rfl⟩)
    have he := Real.exp_le_exp.mpr ((div_le_iff₀ hp).mp (hl.trans h))
    rw [Real.exp_log (by positivity)] at he
    exact (add_le_add le_rfl (le_max_right _ _)).trans he
  · intro h
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm,hM⟩ := Finset.mem_Icc.mp hm
    have hm' : 0 < m := hm
    apply (div_le_iff₀ (by positivity : 0 < ((2*m:ℕ):ℝ) * (k:ℝ)^4)).mpr
    have he : 1 + max 0 (P k m ^ 2 - P k (2*m)) ≤ heatScale b k (2*m) := by
      rw [add_max,add_zero]
      exact max_le (heatScale_one_le hb _ _) (h m hm' hM)
    have hl := Real.log_le_log (by positivity) he
    rwa [heatScale, Real.log_exp] at hl

/-- The limit recovers the closed strip width, even if no zero attains it. -/
theorem determinantGrowth_tendsto {P : ℕ → ℕ → ℝ} {M : ℕ → ℕ}
    (hM : ∀ᶠ k in atTop, 32 * heatCount k ≤ M k) (hs : RateComparison P M) :
    Tendsto (determinantGrowth P M) atTop (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb₀ : 0 ≤ b
    · by_contra hn
      have hf : ∃ᶠ k in atTop, determinantGrowth P M k ≤ b := by
        simpa only [Filter.Frequently,not_le] using hn
      apply hb.not_ge
      apply strip_of_rate_bound hM hs hb₀ 1
      refine (hf.and_eventually (eventually_gt_atTop (0:ℕ))).mono ?_
      rintro k ⟨hu,hk⟩ m hm hN
      linarith only [(determinantGrowth_le_iff P M hk hb₀).mp hu m hm hN]
    · exact Eventually.of_forall fun k =>
        (lt_of_not_ge hb₀).trans_le (determinantGrowth_nonneg P M k)
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    obtain ⟨c,hc,hca⟩ := exists_between ha
    have hc₀ := maximalDisplacement_nonneg.trans_lt hc
    filter_upwards [hs c hc₀,trace_scale_upper,eventually_absorb_scale hca 4,
      eventually_gt_atTop (0:ℕ)] with k he ht hu hk
    refine lt_of_le_of_lt ((determinantGrowth_le_iff P M hk (hc₀.le.trans hca.le)).mpr ?_) hab
    have hval (r : ℕ) (hr : 0 < r) (hR : r ≤ 2*M k) :
        |P k r| ≤ 5/4 * heatScale c k r := by
      obtain ⟨e₁,e₂⟩ := abs_le.mp (he r hr hR)
      obtain ⟨t₁,t₂⟩ := abs_le.mp (ht r hr)
      rw [abs_le]
      constructor <;> linarith only [e₁,e₂,t₁,t₂,heatScale_mono hc.le k r]
    intro m hm hN
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hval m hm (by omega))
    have hv := (abs_le.mp (hval (2*m) (by omega) (by omega))).1
    refine le_trans ?_ (hu (2*m) (by omega))
    have hg := heatScale_one_le hc₀.le k (2*m)
    rw [heatScale_double] at hv hg ⊢
    linarith only [hv,hg,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem cofinal_log_prime_bound_iff {c : ℝ} (hc : 32 / Real.pi < c)
    (hs : RateComparison primeReading (logHorizon c)) :
    (∀ b : ℝ, 0 < b → ∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ logHorizon c k →
      primeReading k m ^ 2 - primeReading k (2*m) ≤ heatScale b k (2*m)) ↔
        RiemannHypothesis := by
  have hM := (logHorizon_bounds hc).mono (fun _ h => h.1)
  rw [← maximalDisplacement_eq_zero_iff_RH]
  constructor
  · intro h
    refine le_antisymm ?_ maximalDisplacement_nonneg
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    exact hb'.not_ge (strip_of_rate_bound hM hs hb.le 1 (by simpa only [one_mul] using h b hb))
  · intro hd b hb
    have ht := determinantGrowth_tendsto hM hs
    rw [hd] at ht
    apply Filter.Eventually.frequently
    filter_upwards [ht.eventually_lt_const hb,eventually_gt_atTop (0:ℕ)] with k he hk m hm hN
    linarith only [(determinantGrowth_le_iff _ _ hk hb.le).mp he.le m hm hN]

/-- This arithmetic hypothesis has neither zero data nor a comparison
in its statement. It is sufficient, and remains open. -/
def LogPrimeSign (c : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ logHorizon c k →
    gaussianPrimeSum k m ^ 2 + gaussianPrimeSum k (2*m) ≤
      2 * gaussianMain k m * gaussianPrimeSum k m

theorem rh_of_log_prime_sign {c : ℝ} (hc : 32 / Real.pi < c)
    (hs : RateComparison primeReading (logHorizon c)) (hg : LogPrimeSign c) :
    RiemannHypothesis := by
  apply (cofinal_log_prime_bound_iff hc hs).mp
  intro b _
  refine hg.mono ?_
  intro k h m hm hM
  have hz := (prime_sign_iff k m).mpr (h m hm hM)
  exact (sub_nonpos.mpr hz).trans (Real.exp_pos _).le

theorem trace_determinantGrowth_tendsto {c : ℝ} (hc : 32 / Real.pi < c) :
    Tendsto (determinantGrowth (fun k m => 2 * trace k m + 1/2) (logHorizon c))
      atTop (𝓝 maximalDisplacement) := by
  apply determinantGrowth_tendsto ((logHorizon_bounds hc).mono fun _ h => h.1)
  intro b hb
  refine Eventually.of_forall fun k r _ _ => ?_
  rw [add_sub_cancel_left,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_trans (by norm_num) (heatScale_one_le hb.le k r)

/-- The exact k² block of the paper, with the weaker unit comparison. -/
theorem block_determinantGrowth_tendsto {P : ℕ → ℕ → ℝ} (hs : UnitComparison P) :
    Tendsto (determinantGrowth P (fun k => k^2 / 2)) atTop (𝓝 maximalDisplacement) := by
  apply determinantGrowth_tendsto _ (hs.rate (Eventually.of_forall fun _ => by omega))
  filter_upwards [linear_count] with k hk
  unfold heatCount
  omega

/-- Centering is used to recover the exact arithmetic sign under RH.
Only the log-sized block is compared, with no condition on other readings. -/
theorem log_prime_sign_iff_of_centered {c : ℝ} (hc : 32 / Real.pi < c)
    (hs : ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ 2 * logHorizon c k →
      |primeReading k r - 2 * trace k r - 1 / 2| ≤ 1 / 16) :
    LogPrimeSign c ↔ RiemannHypothesis := by
  constructor
  · apply rh_of_log_prime_sign hc
    intro b hb
    filter_upwards [hs] with k h r hr hR
    obtain ⟨a,d⟩ := abs_le.mp (h r hr hR)
    refine le_trans ?_ (heatScale_one_le hb.le k r)
    exact abs_le.mpr (by constructor <;> linarith only [a,d])
  · intro hRH
    let Q := fun k r => if r ≤ 2 * logHorizon c k then primeReading k r else 2 * trace k r + 1/2
    have hQ : SquareComparison Q := by
      filter_upwards [hs] with k h r hr _
      dsimp only [Q]
      split
      · exact h r hr (by assumption)
      · rw [add_sub_cancel_left,sub_self,abs_zero]
        norm_num
    apply Filter.Eventually.frequently
    filter_upwards [eventually_twoScaleSign_of_RH hQ hRH,logHorizon_bounds hc,
      eventually_gt_atTop (0:ℕ)] with k h hn hk m hm hM
    apply (prime_sign_iff k m).mp
    have hk' : k^2 ≤ k^4 := Nat.pow_le_pow_right hk (by decide : (2:ℕ) ≤ 4)
    have hv := h m hm (by have := hn.2; omega)
    simpa only [Q,if_pos (show m ≤ 2 * logHorizon c k by omega),
      if_pos (show 2*m ≤ 2 * logHorizon c k by omega)] using hv

#print axioms trace_determinantGrowth_tendsto
#print axioms cofinal_log_prime_bound_iff
#print axioms rh_of_log_prime_sign

end RiemannResearch.Analysis.GaussianPrimePowerTest
