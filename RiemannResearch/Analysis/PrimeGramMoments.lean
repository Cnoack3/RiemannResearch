import RiemannResearch.Analysis.PrimeGramCurvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite prime moments and shrinking physical gaps
The CDF input is the unconditional discrepancy in `PrimeOrdinatePhaseGram`.
A finite summation by parts retains the mass at the upper endpoint.
-/
noncomputable section
open Finset Set MeasureTheory Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature

def moment (T : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ rows T, weight T n * freq T n ^ k

def cdf (T v : ℝ) : ℝ :=
  ∑ n ∈ rows T, if freq T n ≤ v then weight T n else 0

theorem cdf_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 < T → ∀ v ∈ Icc (0:ℝ) 1,
      |cdf T v - v| ≤ B / Real.log T := by
  obtain ⟨B,hB,h⟩ := PrimeOrdinatePhaseGram.prime_frequency_cdf_rate
  refine ⟨B,hB,?_⟩
  intro T ht v hv
  have he := h ht v hv
  apply le_trans (le_of_eq ?_) he
  congr 2
  unfold cdf rows freq weight
  rw [Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : Real.log n / Real.log T ≤ v <;> simp [hn]

theorem cdf_one {T : ℝ} (ht : 1 < T) : cdf T 1 = moment T 0 := by
  unfold cdf moment
  exact Finset.sum_congr rfl fun n hn ↦ by simp [(row_frequency_bounds ht hn).2]

private theorem atom_tail {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, (Ici z).indicator f u) = ∫ u in z..1, f u := by
  have he : Icc (0:ℝ) 1 ∩ Ici z = Icc z 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hz.1.trans h.1,h.2⟩,h.1⟩⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hz.2]

theorem cdf_primitive {T : ℝ} (ht : 1 < T) (f d : ℝ → ℝ)
    (hd : Continuous d) (hf : ∀ u, HasDerivAt f (d u) u) :
    (∫ v in (0:ℝ)..1, cdf T v * d v) =
      ∑ n ∈ rows T, weight T n * (f 1 - f (freq T n)) := by
  classical
  let term := fun n (v : ℝ) ↦ (Ici (freq T n)).indicator (fun t ↦ weight T n * d t) v
  have hi (n : ℕ) : IntervalIntegrable (term n) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((continuous_const.mul hd).intervalIntegrable (0:ℝ) 1).1.indicator measurableSet_Ici
  calc
    _ = ∫ v in (0:ℝ)..1, ∑ n ∈ rows T, term n v := by
      apply intervalIntegral.integral_congr
      intro v _
      change cdf T v * d v = ∑ n ∈ rows T, term n v
      unfold cdf
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : freq T n ≤ v <;> simp [term, Set.indicator, h]
    _ = ∑ n ∈ rows T, ∫ v in (0:ℝ)..1, term n v :=
      intervalIntegral.integral_finsetSum fun n _ ↦ hi n
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [show (∫ v in (0:ℝ)..1, term n v) =
        ∫ v in freq T n..1, weight T n * d v from atom_tail (row_frequency_bounds ht hn) _,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hf v) (hd.intervalIntegrable _ _)]

theorem moment_succ_identity {T : ℝ} (ht : 1 < T) (k : ℕ) :
    moment T (k + 1) = moment T 0 -
      ∫ v in (0:ℝ)..1, cdf T v * ((k + 1:ℕ) * v ^ k) := by
  have hd (v : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1:ℕ):ℝ) * v ^ k) v := by
    simpa using hasDerivAt_pow (k + 1) v
  rw [cdf_primitive ht _ _ (by fun_prop) hd]
  simp only [moment, one_pow, pow_zero, mul_one, mul_sub, Finset.sum_sub_distrib,
    sub_sub_cancel]

theorem monotone_cdf {T : ℝ} (ht : 1 < T) : Monotone (cdf T) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro n _
  by_cases h : freq T n ≤ a
  · simp [h, h.trans hab]
  · by_cases h' : freq T n ≤ b <;> simp [h, h', row_weight_nonneg ht]

theorem moment_succ_error {T E : ℝ} (ht : 1 < T)
    (hb : ∀ v ∈ Icc (0:ℝ) 1, |cdf T v - v| ≤ E) (k : ℕ) :
    |moment T (k + 1) - 1 / ((k:ℝ) + 2)| ≤ 2 * E := by
  let d := fun v : ℝ ↦ ((k + 1:ℕ):ℝ) * v ^ k
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hid : IntervalIntegrable (fun v : ℝ ↦ v * d v) volume 0 1 :=
    (continuous_id.mul hd).intervalIntegrable _ _
  have hF : IntervalIntegrable (fun v ↦ cdf T v * d v) volume 0 1 :=
    ((monotone_cdf ht).intervalIntegrable (μ := volume) (a := 0) (b := 1)).mul_continuousOn hd.continuousOn
  have hD : IntervalIntegrable (fun v ↦ (cdf T v - v) * d v) volume 0 1 := by
    simpa only [sub_mul] using hF.sub hid
  have hu : (∫ v in (0:ℝ)..1, d v) = 1 := by
    unfold d
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp [show (k:ℝ) + 1 ≠ 0 by positivity]
  have hmu : (∫ v in (0:ℝ)..1, v * d v) = ((k:ℝ) + 1) / ((k:ℝ) + 2) := by
    have he (v : ℝ) : v * d v = ((k:ℝ) + 1) * v ^ (k + 1) := by
      simp only [d, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp
    <;> ring
  have hEpos : 0 ≤ E := (abs_nonneg _).trans (hb 1 ⟨zero_le_one, le_rfl⟩)
  have herr : |∫ v in (0:ℝ)..1, (cdf T v - v) * d v| ≤ E := by
    calc
      _ ≤ ∫ v in (0:ℝ)..1, |(cdf T v - v) * d v| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ v in (0:ℝ)..1, E * d v := by
        apply intervalIntegral.integral_mono_on zero_le_one hD.abs
          ((continuous_const.mul hd).intervalIntegrable _ _)
        intro v hv
        have h₀ : 0 ≤ d v := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1 _)
        rw [abs_mul, abs_of_nonneg h₀]
        exact mul_le_mul_of_nonneg_right (hb v hv) h₀
      _ = E := by rw [intervalIntegral.integral_const_mul, hu, mul_one]
  have hm := hb 1 ⟨zero_le_one, le_rfl⟩
  rw [cdf_one ht] at hm
  have hsplit : (∫ v in (0:ℝ)..1, (cdf T v - v) * d v) =
      (∫ v in (0:ℝ)..1, cdf T v * d v) - ((k:ℝ) + 1) / ((k:ℝ) + 2) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hF hid, hmu]
  have he : moment T (k + 1) - 1 / ((k:ℝ) + 2) =
      (moment T 0 - 1) - ∫ v in (0:ℝ)..1, (cdf T v - v) * d v := by
    rw [hsplit, moment_succ_identity ht]
    change moment T 0 - (∫ v in (0:ℝ)..1, cdf T v * d v) - _ = _
    field_simp [show (k:ℝ) + 2 ≠ 0 by positivity] <;> ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add hm herr).trans_eq (by ring))

theorem variance_moments (T : ℝ) :
    varianceMass (rows T) (weight T) (freq T) =
      moment T 0 * moment T 2 - (moment T 1) ^ 2 := by
  simp only [varianceMass_eq, moment, pow_zero, pow_one, mul_one]

theorem variance_discrepancy {T E : ℝ} (ht : 1 < T)
    (hb : ∀ v ∈ Icc (0:ℝ) 1, |cdf T v - v| ≤ E) (hE : E ≤ 1) :
    |varianceMass (rows T) (weight T) (freq T) - 1 / 12| ≤ 10 * E := by
  have h0 := hb 1 ⟨zero_le_one, le_rfl⟩
  rw [cdf_one ht] at h0
  have h1 : |moment T 1 - 1 / 2| ≤ 2 * E := by simpa using moment_succ_error ht hb 0
  have h2 : |moment T 2 - 1 / 3| ≤ 2 * E := by convert moment_succ_error ht hb 1 using 1 <;> norm_num
  have p1 : 0 ≤ moment T 1 := Finset.sum_nonneg fun n hn ↦
    mul_nonneg (row_weight_nonneg ht _) (pow_nonneg (row_frequency_bounds ht hn).1 _)
  have p2 : 0 ≤ moment T 2 := Finset.sum_nonneg fun n hn ↦
    mul_nonneg (row_weight_nonneg ht _) (pow_nonneg (row_frequency_bounds ht hn).1 _)
  have e0 : 0 ≤ E := (abs_nonneg _).trans h0
  have u2 : |moment T 2| ≤ 3 := by rw [abs_of_nonneg p2]; linarith [(abs_le.mp h2).2]
  have u1 : |moment T 1 + 1 / 2| ≤ 5 / 2 := by
    rw [abs_of_nonneg (by linarith)]
    have le0 : moment T 1 ≤ moment T 0 := by
      unfold moment
      apply Finset.sum_le_sum
      intro n hn
      simp only [pow_one,pow_zero,mul_one]
      exact mul_le_of_le_one_right (row_weight_nonneg ht _) (row_frequency_bounds ht hn).2
    linarith [(abs_le.mp h0).2]
  have he : varianceMass (rows T) (weight T) (freq T) - 1 / 12 =
      (moment T 0 - 1) * moment T 2 + (moment T 2 - 1 / 3) -
        (moment T 1 - 1 / 2) * (moment T 1 + 1 / 2) := by rw [variance_moments]; ring
  rw [he]
  calc
    _ ≤ (|(moment T 0 - 1) * moment T 2| + |moment T 2 - 1 / 3|) +
        |(moment T 1 - 1 / 2) * (moment T 1 + 1 / 2)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (E * 3 + 2 * E) + (2 * E) * (5 / 2) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul h0 u2 (abs_nonneg _) e0) h2)
        (mul_le_mul h1 u1 (abs_nonneg _) (by linarith))
    _ = _ := by ring

theorem all_moment_rates :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 < T → ∀ k : ℕ,
      |moment T k - 1 / ((k:ℝ) + 1)| ≤ 2 * B / Real.log T := by
  obtain ⟨B,hB,h⟩ := cdf_bound
  refine ⟨B,hB,?_⟩
  intro T ht k
  cases k with
  | zero =>
    have hm := h ht 1 ⟨zero_le_one, le_rfl⟩
    rw [cdf_one ht] at hm
    simp only [Nat.cast_zero,zero_add,div_one]
    exact hm.trans (div_le_div_of_nonneg_right (by linarith) (Real.log_pos ht).le)
  | succ k =>
    convert moment_succ_error ht (h ht) k using 1 <;> push_cast <;> ring

theorem pair_bound_of_cdf {T B : ℝ} (ht : 1 < T)
    (hcdf : ∀ v ∈ Icc (0:ℝ) 1, |cdf T v - v| ≤ B / Real.log T)
    (hL : B ≤ Real.log T) (g : ℝ) :
    |rawDet T g - Real.pi ^ 2 / 3 * g ^ 2| ≤
      40 * Real.pi ^ 2 * (B / Real.log T) * g ^ 2 + (4 / 3:ℝ) * Real.pi ^ 4 * g ^ 4 := by
  let E := B / Real.log T
  have he : E ≤ 1 := (div_le_one (Real.log_pos ht)).mpr hL
  have hV := variance_discrepancy ht (hcdf) he
  have hm := hcdf 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at hm
  have h0 : 0 ≤ moment T 0 := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (row_weight_nonneg ht n) (by simp)
  have hm2 : moment T 0 ≤ 2 := by linarith [(abs_le.mp hm).2]
  have hcap : varianceMass (rows T) (weight T) (freq T) ≤ 1 := by
    rw [variance_moments]
    have hx : moment T 2 ≤ moment T 1 := by
      unfold moment
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (row_weight_nonneg ht n)
      obtain ⟨ha,hb⟩ := row_frequency_bounds ht hn
      simp only [pow_one]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb)]
    nlinarith only [mul_le_mul_of_nonneg_left hx h0, sq_nonneg (2 * moment T 1 - moment T 0),
      mul_nonneg (sub_nonneg.mpr hm2) (show 0 ≤ 2 + moment T 0 by linarith)]
  have span : ∀ i ∈ rows T, ∀ j ∈ rows T, |freq T i - freq T j| ≤ 1 := by
    intro i hi j hj
    obtain ⟨h₁,h₂⟩ := row_frequency_bounds ht hi
    obtain ⟨h₃,h₄⟩ := row_frequency_bounds ht hj
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hR := finite_loss_bounds (fun n (_ : n ∈ rows T) ↦ row_weight_nonneg ht n) span g
  rw [rawDet_eq_cosPair, finite_pair_split]
  let v := varianceMass (rows T) (weight T) (freq T)
  let r := lossSum (rows T) (weight T) (freq T) g
  change |4 * Real.pi ^ 2 * g ^ 2 * v - r - Real.pi ^ 2 / 3 * g ^ 2| ≤ _
  rw [show 4 * Real.pi ^ 2 * g ^ 2 * v - r - Real.pi ^ 2 / 3 * g ^ 2 =
    4 * Real.pi ^ 2 * g ^ 2 * (v - 1 / 12) - r by ring]
  calc
    _ ≤ |4 * Real.pi ^ 2 * g ^ 2 * (v - 1 / 12)| + |r| := abs_sub _ _
    _ = (4 * Real.pi ^ 2 * g ^ 2) * |v - 1 / 12| + r := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * g ^ 2), abs_of_nonneg hR.1]
    _ ≤ 4 * Real.pi ^ 2 * g ^ 2 * (10 * E) + ((4 / 3:ℝ) * Real.pi ^ 4 * g ^ 4) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hV (by positivity))
        (hR.2.trans (mul_le_mul_of_nonneg_left hcap (by positivity)))
    _ = _ := by dsimp [E]; ring

theorem eventual_pair_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ,
      |rawDet T g - Real.pi ^ 2 / 3 * g ^ 2| ≤
        40 * Real.pi ^ 2 * (B / Real.log T) * g ^ 2 + (4 / 3:ℝ) * Real.pi ^ 4 * g ^ 4 := by
  obtain ⟨B,hB,hcdf⟩ := cdf_bound
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop B]
    with T ht hL
  exact pair_bound_of_cdf ht (hcdf ht) hL

theorem shrinking_gap_curvature {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hne : ∀ᶠ T in atTop, g T ≠ 0) :
    Tendsto (fun T ↦ rawDet T (g T) / (g T) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 3)) := by
  obtain ⟨B,_,h⟩ := eventual_pair_bound
  have hlim : Tendsto (fun T : ℝ ↦ 40 * Real.pi ^ 2 * (B / Real.log T) +
      (4 / 3:ℝ) * Real.pi ^ 4 * (g T) ^ 2) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_log_atTop.const_div_atTop B).const_mul (40 * Real.pi ^ 2)).add
      ((hg.pow 2).const_mul ((4 / 3:ℝ) * Real.pi ^ 4))
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ hlim
  filter_upwards [h,hne] with T hb hn
  have hq : 0 < (g T) ^ 2 := sq_pos_of_ne_zero hn
  rw [Real.norm_eq_abs, div_sub' hq.ne', abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  calc
    _ = |rawDet T (g T) - Real.pi^2/3*(g T)^2| := by congr 1 <;> ring
    _ ≤ _ := (hb (g T)).trans_eq (by ring)

end RiemannResearch.Analysis.PrimeGramCurvature
