import RiemannResearch.Analysis.HardyZContourSign
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.OccupiedWindowJointSigns
import RiemannResearch.Analysis.OccupiedWindowPalm
import RiemannResearch.Analysis.SineParityFredholm
import RiemannResearch.Analysis.SineOccupationPalm
import RiemannResearch.Analysis.FixedRankContour

/-!
# A signed finite-depth comparison for occupied windows

Positive error means the actual signs detect less than the reference.
The two discretization remainders have opposite signs. Only the sine
remainder enters the sufficient one-sided lower estimate.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour
open SineParity PrimeCountingWindow ActualZeroCollisionCertificate

open Zeta23.XiPrime (hardyZ)
open ActualZeroDiscrepancy

def hardyJoint (d : ℝ) (A : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ A, (hardyZ t / |hardyZ t|) *
    (hardyZ (t + (↑(j+1 : ℕ) : ℝ)*d) / |hardyZ (t + (↑(j+1 : ℕ) : ℝ)*d)|)

/-- Two boundary strips suffice, even if their endpoints are zeros.
After multiplying by L/D this costs at most 4q/D per character. -/
theorem hardyJoint_edges {T d : ℝ} (ht : 1 < T) (hd : 0 < d)
    {n : ℕ} {A : Finset ℕ} (ha : A ⊆ Finset.range (2 ^ n)) :
    let H := 2^n*d
    let R := (∫ t, 1 - jointSign T d A t) -
      ∫ t in Set.Ioc T (2*T-H), 1 - hardyJoint d A t
    0 ≤ R ∧ R ≤ 4*H := by
  classical
  let H := (2:ℝ)^n*d
  let B := Set.Ioc T (2*T-H)
  let f (t : ℝ) := 1 - jointSign T d A t
  have hT := (zero_lt_one.trans ht).le
  have hH : 0 < H := by unfold H; positivity
  have hl (j) (hj : j ∈ A) : (↑(j+1 : ℕ) : ℝ)*d ≤ H := by
    unfold H
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact_mod_cast (show j+1 ≤ 2^n from Finset.mem_range.mp (ha hj))
  have he : (∫ t in B, 1 - hardyJoint d A t) = ∫ t in B, f t := by
    apply integral_congr_ae
    have hg : ∀ᵐ t : ℝ, ∀ j : ℕ, RvM.GoodHeight (t + (↑(j+1 : ℕ) : ℝ)*d) :=
      ae_all_iff.mpr fun _ => ae_goodHeight_shift _
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_Ioc),
      ae_restrict_of_ae ae_goodHeight, ae_restrict_of_ae hg] with t ht' htg hg'
    exact congrArg (fun x => 1 - x) (jointSign_hardyZ ht.le hd ht'.1.le htg A
      (fun j hj => ⟨by linarith [ht'.2,hl j hj],hg' j⟩)).symm
  have hi : Integrable f := integrable_jointSign_defect hT hd.le ha
  let g := fun a : ℝ => (Set.Ioc (a-H) a).indicator (fun _ => (2:ℝ))
  have hg (a : ℝ) : Integrable (g a) :=
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2:ℝ))
      (Set.Ioc (a-H) a)).integrable_indicator measurableSet_Ioc
  have hv (a : ℝ) : (∫ t, g a t) = 2*H := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hzero (t : ℝ) (hx : t ≤ T-H ∨ 2*T < t) : f t = 0 := by
    have heq (j) (hj : j ∈ A) : endpointSigns T t d (j+1) = endpointSigns T t d 0 := by
      have hp : 0 ≤ (↑(j+1 : ℕ) : ℝ)*d := by positivity
      simp only [endpointSigns, blockSign, Nat.cast_zero, zero_mul, add_zero]
      rcases hx with hx|hx
      · have e : t + (↑(j+1 : ℕ) : ℝ)*d ≤ T := by linarith [hl j hj]
        have e' : t ≤ T := by linarith
        rw [max_eq_left ((min_le_left _ (2*T)).trans e),
          max_eq_left ((min_le_left _ (2*T)).trans e')]
      · rw [min_eq_right (by linarith : 2*T ≤ t + (↑(j+1 : ℕ) : ℝ)*d), min_eq_right hx.le]
    have h1 : jointSign T d A t = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [heq j hj]
      have hb : endpointSigns T t d 0 = 1 ∨ endpointSigns T t d 0 = -1 := blockSign_cases _ _
      rcases hb with e|e <;> norm_num [e]
    simp [f,h1]
  change 0 ≤ (∫ t, f t) - (∫ t in B, 1 - hardyJoint d A t) ∧
    (∫ t, f t) - (∫ t in B, 1 - hardyJoint d A t) ≤ 4*H
  have hB : MeasurableSet B := measurableSet_Ioc
  rw [he, ← integral_indicator hB, ← integral_sub hi (hi.indicator hB)]
  constructor
  · apply integral_nonneg
    intro t
    change 0 ≤ f t - B.indicator f t
    rw [Set.indicator_apply]
    split
    · exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]; exact (jointSign_bound hT hd.le ha t).1
  · refine (integral_mono (hi.sub (hi.indicator hB)) ((hg T).add (hg (2*T))) ?_).trans_eq ?_
    · intro t
      have hu : f t ≤ 2 := by
        unfold f
        linarith [(abs_le.mp (jointSign_abs T d A t).le).1]
      simp only [Pi.sub_apply, Pi.add_apply, g, B, Set.indicator_apply, Set.mem_Ioc]
      split_ifs <;> first | linarith | (rw [hzero t (by grind)]; norm_num)
    · change (∫ t, g T t + g (2*T) t) = 4*H
      rw [integral_add (hg T) (hg (2*T)), hv, hv]
      ring

open MontgomeryPositiveGap

/-- An averaged disagreement estimate suffices, with no prescribed
witness lag. In applications A and B are both of order T, and H is a
fixed multiple of the mean spacing. See CRITICAL_SIGN_PARITY.md. -/
theorem all_lags_of_weighted_mean {T H A B : ℝ} (ht : 1 < T)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) (hh : 0 < H) (ha : 0 < A) (hb : 0 < B)
    (w : ℝ → ℝ → ℝ)
    (hi : ∀ v ∈ Set.Ioc 0 H, Integrable (fun t => w v t ^ 2))
    (hj : ∀ v ∈ Set.Ioc 0 H, Integrable (fun t => 2 * w v t * grid 0 T v t))
    (he : ∀ v ∈ Set.Ioc 0 H, (∫ t, w v t ^ 2) ≤ B)
    (hg : 0 < ∫ v in Set.Ioc 0 H, (∫ t, 2 * w v t * grid 0 T v t) - A) :
    let a := unfoldingScale T * (A^2 / (4*B)) / (Ncount T (2 * T) : ℝ)
    ∀ q : ℝ, 0 < q → q ≤ a/2 →
      a / (2 * (H * unfoldingScale T)) * q ≤ parityMass T q 0 := by
  have hex : ∃ v ∈ Set.Ioc 0 H, A ≤ ∫ t, 2 * w v t * grid 0 T v t := by
    by_contra! h
    apply hg.not_ge
    exact integral_nonpos_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact sub_nonpos.mpr (h v hv).le)
  obtain ⟨v,hv,hg'⟩ := hex
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have hu := weighted_pulse_lower (zero_lt_one.trans ht).le hv.1.le (w v)
    (hi v hv) (hj v hv) ha hb hg' (he v hv)
  let a := unfoldingScale T * (A^2 / (4*B)) / (Ncount T (2 * T) : ℝ)
  have hlow : a ≤ parityMass T (v * unfoldingScale T) 0 := by
    rw [parityMass, mul_div_cancel_right₀ _ hs.ne']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hs.le) hm.le
  dsimp only
  intro q hq hq'
  change q ≤ a/2 at hq'
  change a / (2 * (H * unfoldingScale T)) * q ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h₁ := parityMass_transfer ht hm hq (mul_nonneg hv.1.le hs.le)
    (mul_le_mul_of_nonneg_right hv.2 hs.le)
  linarith only [h₁, mul_le_mul_of_nonneg_left (show a/2 ≤
    parityMass T (v * unfoldingScale T) 0 - q by linarith) hq.le]

/-- Reference minus actual, averaged over all characters. -/
def signError (T q : ℝ) (n : ℕ) : ℝ :=
  (∑ A ∈ (Finset.range (2 ^ n)).powerset,
    (1 - determinant (oddSet (q / 2^n) A) (-2) -
      jointDefect T (meshStep T q n) A)) / 2^(2^n : ℕ)

theorem signError_eq {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (n : ℕ) :
    signError T q n = gridMass (2^n) (q / 2^n) - parityMass T q n := by
  rw [signError, Finset.sum_sub_distrib, sub_div, parityMass_joint ht hq, gridMass]

def meshBudget (q : ℝ) (n : ℕ) := (Real.pi^2 * q^4 / 36) / ((2:ℝ)^3)^n

theorem meshBudget_zero (q : ℝ) : Tendsto (meshBudget q) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2^3))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Finset ℝ} {q T : ℝ}

theorem grid_model_miss (hq : 0 < q) (h : SineLaw μ X q) (n : ℕ) :
    0 ≤ q - model 0 q - gridMass (2^n) (q / 2^n) ∧
    q - model 0 q - gridMass (2^n) (q / 2^n) ≤ meshBudget q n := by
  have he : ((↑(2^n : ℕ) : ℝ) * (q / 2^n)) = q := by
    push_cast
    field_simp
  have hs := grid_miss (m := 2^n) (d := q/2^n) (μ := μ) (X := X)
    (by positivity) (by rw [he]; exact h)
  dsimp only at hs
  rw [he, sine_occupation_eq_model hq] at hs
  refine ⟨hs.1, hs.2.trans_eq ?_⟩
  unfold meshBudget
  push_cast
  rw [← pow_mul (2 : ℝ) 3 n, mul_comm 3 n, pow_mul]
  field_simp

theorem sign_comparison_exact (ht : 1 < T) (hq : 0 < q) (n : ℕ) :
    q - model 0 q - occupiedMass T q =
      signError T q n + (q - model 0 q - gridMass (2^n) (q / 2^n)) -
      (occupiedMass T q - parityMass T q n) := by
  rw [signError_eq ht hq.le]
  ring

theorem sign_comparison (ht : 1 < T) (hq : 0 < q) (h : SineLaw μ X q) (n : ℕ) :
    signError T q n - 2^n * potential 1 T 1 (q / 2^n) ≤ q - model 0 q - occupiedMass T q ∧
    q - model 0 q - occupiedMass T q ≤ signError T q n + meshBudget q n := by
  rw [sign_comparison_exact ht hq n]
  obtain ⟨ha,hb⟩ := grid_model_miss hq h n
  obtain ⟨hc,hd⟩ := parity_sandwich ht hq.le n
  constructor <;> linarith

/-- A cofinal sequence of depths suffices. There is no absolute value
and no loss growing with the number of characters. -/
def SignUpper (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∀ᶠ T : ℝ in atTop, signError T q n ≤ ε

theorem occupiedLower_of_signUpper (hq : 0 < q) (h : SineLaw μ X q)
    (hu : SignUpper q) : OccupiedLower q := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((meshBudget_zero q).eventually_lt_const
    (show 0 < ε/2 by linarith))
  obtain ⟨n,hn,he⟩ := hu (ε/2) (by linarith) N
  filter_upwards [eventually_gt_atTop (1:ℝ), he] with T ht hT
  linarith only [hT, hN n hn, (sign_comparison ht hq h n).2]

theorem signUpper_of_occupied_family
    (hf : ∀ r : ℚ, 0 < r → OccupiedLower r) (r : ℚ) (hr : 0 < r)
    (h : SineLaw μ X r) : SignUpper r := by
  intro ε hε N
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : Tendsto (fun n : ℕ => (r : ℝ) / 2^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    · exact Eventually.of_forall fun n => show 0 < (r : ℝ) / 2^n by positivity
  have hm := (SinePalmGapBlockSieve.palmCoverageLoss_tendsto_zero.comp ht).const_mul (r : ℝ)
  rw [mul_zero] at hm
  obtain ⟨n,hn,hN⟩ := ((hm.eventually_lt_const (show 0 < ε / 3 by linarith)).and
    (eventually_ge_atTop N)).exists
  have hl : OccupiedLower ((r : ℝ) / 2^n) := by
    simpa using hf (r / 2^n) (by positivity)
  refine ⟨n,hN,?_⟩
  filter_upwards [hf r hr (ε/3) (by linarith),
    miss_of_lower hq n hl (ε := ε/3) (by linarith), eventually_gt_atTop (1:ℝ)] with T ha hb ht
  change (r : ℝ) * SinePalmGapBlockSieve.palmCoverageLoss ((r : ℝ) / 2^n) < ε/3 at hn
  rw [signError_eq ht hq.le]
  linarith only [ha,hb,hn,(grid_model_miss hq h n).1]

theorem occupied_iff_signUpper (h : ∀ r : ℚ, 0 < r →
    ∃ Y : Ω → Finset ℝ, SineLaw μ Y r) :
    (∀ r : ℚ, 0 < r → OccupiedLower r) ↔ (∀ r : ℚ, 0 < r → SignUpper r) := by
  constructor
  · intro hf r hr
    obtain ⟨_,hy⟩ := h r hr
    exact signUpper_of_occupied_family hf r hr hy
  · intro hu r hr
    obtain ⟨_,hy⟩ := h r hr
    exact occupiedLower_of_signUpper (by exact_mod_cast hr) hy (hu r hr)

theorem simpleCritical_of_signUpper (h : ∀ r : ℚ, 0 < r →
    ∃ Y : Ω → Finset ℝ, SineLaw μ Y r) (hu : ∀ r : ℚ, 0 < r → SignUpper r) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  simpleCritical_of_occupied ((occupied_iff_signUpper h).2 hu)

end RiemannResearch.Analysis.FixedRankContour
