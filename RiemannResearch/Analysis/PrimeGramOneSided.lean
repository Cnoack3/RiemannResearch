import RiemannResearch.Analysis.PrimeGramMoments

/-!
# Sharper curvature from one-sided frequency discrepancy

Center the first two moments at one half and keep the signed first moment of
the CDF discrepancy. Its test changes sign at exactly one half.
-/
noncomputable section
open MeasureTheory Set Finset
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeGramCurvature

theorem variance_one_sided_algebra {E k I J V : ℝ}
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hke : k ≤ E)
    (hi : 0 ≤ I) (hiE : I ≤ E) (hj : |J| ≤ E / 4) (hv : 0 ≤ V)
    (he : V - 1/12 = -k/3 + (1-k)*J + k*I - I^2) :
    -(7*E/12) ≤ V - 1/12 ∧ V - 1/12 ≤ E/4 := by
  have hE := hk.trans hke
  have hJ := abs_le.mp hj
  have hlo := mul_le_mul_of_nonneg_left hJ.1 (sub_nonneg.mpr hk1)
  have hhi := mul_le_mul_of_nonneg_left hJ.2 (sub_nonneg.mpr hk1)
  have hKI := mul_nonneg (sub_nonneg.mpr hiE) (show 0 ≤ E + I - k by linarith)
  have hKE := mul_nonneg hk hE
  constructor
  · by_cases h : E ≤ 1/3
    · have := mul_nonneg (sub_nonneg.mpr hke) (sub_nonneg.mpr h)
      nlinarith only [he, hlo, hKI, hKE, this]
    · linarith
  · nlinarith only [he, hhi, hKE, sq_nonneg (2*I-k),
      mul_nonneg hk (sub_nonneg.mpr hk1), hk]

private theorem linear_integral (a b : ℝ) :
    (∫ v in a..b, 2*v-1) = (b^2-b)-(a^2-a) := by
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun v : ℝ ↦ 2*v) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

private theorem abs_linear_integral : (∫ v in (0:ℝ)..1, |2*v-1|) = 1/2 := by
  have hi : Continuous (fun v : ℝ ↦ |2*v-1|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 (1/2:ℝ)) (hi.intervalIntegrable (1/2:ℝ) 1)]
  have h₁ : (∫ v in (0:ℝ)..1/2, |2*v-1|) = ∫ v in (0:ℝ)..1/2, -(2*v-1) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    exact abs_of_nonpos (by linarith [hv.2])
  have h₂ : (∫ v in (1/2:ℝ)..1, |2*v-1|) = ∫ v in (1/2:ℝ)..1, 2*v-1 := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    exact abs_of_nonneg (by linarith [hv.1])
  rw [h₁,h₂,intervalIntegral.integral_neg,linear_integral,linear_integral]
  norm_num

private theorem centered_test_bound {E : ℝ} (D : ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 1)
    (h : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ D v ∧ D v ≤ E) :
    |∫ v in (0:ℝ)..1, (2*v-1)*D v| ≤ E/4 := by
  let a := fun v : ℝ ↦ 2*v-1
  have ha : Continuous a := by dsimp [a]; fun_prop
  have he0 := (h 0 ⟨le_rfl,zero_le_one⟩).1.trans (h 0 ⟨le_rfl,zero_le_one⟩).2
  have hAD := hD.continuousOn_mul ha.continuousOn
  have hAE : IntervalIntegrable (fun v ↦ a v * (E/2)) volume 0 1 := (ha.mul continuous_const).intervalIntegrable _ _
  have hsub : IntervalIntegrable (fun v ↦ a v*(D v-E/2)) volume 0 1 := by
    simpa only [mul_sub] using hAD.sub hAE
  have he : (∫ v in (0:ℝ)..1, a v*(D v-E/2)) = ∫ v in (0:ℝ)..1, a v*D v := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hAD hAE, intervalIntegral.integral_mul_const]
    dsimp only [a]
    rw [linear_integral]
    ring
  change |∫ v in (0:ℝ)..1, a v*D v| ≤ _
  rw [← he]
  calc
    _ ≤ ∫ v in (0:ℝ)..1, |a v*(D v-E/2)| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ v in (0:ℝ)..1, |a v| * (E/2) := by
      apply intervalIntegral.integral_mono_on zero_le_one hsub.abs
        ((ha.abs.mul continuous_const).intervalIntegrable _ _)
      intro v hv
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(h v hv).1],by linarith [(h v hv).2]⟩
    _ = _ := by rw [intervalIntegral.integral_mul_const, show (∫ v in (0:ℝ)..1, |a v|) = 1/2 from abs_linear_integral]; ring

theorem variance_one_sided_cdf {T E : ℝ} (ht : 1 < T)
    (h : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E) :
    -(7*E/12) ≤ varianceMass (rows T) (weight T) (freq T) - 1/12 ∧
      varianceMass (rows T) (weight T) (freq T) - 1/12 ≤ E/4 := by
  let D := fun v : ℝ ↦ v-cdf T v
  let k := 1-moment T 0
  let I := ∫ v in (0:ℝ)..1, D v
  let J := ∫ v in (0:ℝ)..1, (2*v-1)*D v
  have hF : IntervalIntegrable (cdf T) volume 0 1 := (monotone_cdf ht).intervalIntegrable
  have hD : IntervalIntegrable D volume 0 1 := ((show Continuous (fun v : ℝ ↦ v) from continuous_id).intervalIntegrable _ _).sub hF
  have hk := h 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at hk
  have hm : 0 ≤ moment T 0 := Finset.sum_nonneg fun n _ ↦ mul_nonneg (row_weight_nonneg ht _) (by simp)
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one (fun v hv ↦ (h v hv).1)
  have hi' : I ≤ E := by
    have hh := intervalIntegral.integral_mono_on zero_le_one hD
      (intervalIntegrable_const (b:=1) (c:=E)) (fun v hv ↦ (h v hv).2)
    simpa [I] using hh
  have hj : |J| ≤ E/4 := centered_test_bound D hD h
  have h1 := moment_succ_identity ht 0
  have h2 := moment_succ_identity ht 1
  norm_num at h1 h2
  have hI : I = 1/2-(∫ v in (0:ℝ)..1, cdf T v) := by
    dsimp only [I,D]
    rw [intervalIntegral.integral_sub ((show Continuous (fun v : ℝ ↦ v) from continuous_id).intervalIntegrable _ _) hF,integral_id]
    norm_num
  have hJ : J = 1/6 - ((∫ v in (0:ℝ)..1, cdf T v * (2*v)) - (∫ v in (0:ℝ)..1, cdf T v)) := by
    let a := fun v : ℝ ↦ 2*v
    have ha : Continuous a := by dsimp [a]; fun_prop
    have hv : Continuous (fun v : ℝ ↦ 2*v^2-v) := by fun_prop
    have hlin : ∀ v : ℝ, (2*v-1)*D v = (2*v^2-v) - (cdf T v * a v - cdf T v) := by
      intro v; dsimp [D,a]; ring
    dsimp only [J]
    simp_rw [hlin]
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _)
      ((hF.mul_continuousOn ha.continuousOn).sub hF),
      intervalIntegral.integral_sub (hF.mul_continuousOn ha.continuousOn) hF,
      intervalIntegral.integral_sub ((show Continuous (fun v : ℝ ↦ 2*v^2) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun v : ℝ ↦ v) from continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const_mul,integral_pow,integral_id]
    dsimp [a]; norm_num
  have hV : 0 ≤ varianceMass (rows T) (weight T) (freq T) := by
    unfold varianceMass diffSum
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (row_weight_nonneg ht _) (row_weight_nonneg ht _)) (sq_nonneg _)
  apply variance_one_sided_algebra hk.1 (by dsimp [k]; linarith : k ≤ 1) hk.2 hi hi' hj hV
  rw [variance_moments]
  have m1 : moment T 1 = moment T 0 - 1/2 + I := by linarith
  have m2 : moment T 2 = moment T 1 - 1/6 + J := by linarith
  rw [m2,m1]
  ring

/-- The improved one-sided bound uses the sign of the centered CDF error. -/
theorem pair_bound_of_one_sided_cdf {T E : ℝ} (ht : 1 < T)
    (h : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E) (g : ℝ) :
    |rawDet T g - Real.pi^2/3*g^2| ≤ (7/3:ℝ)*Real.pi^2*E*g^2 + Real.pi^4/3*g^4 ∧
      rawDet T g ≤ (Real.pi^2/3 + Real.pi^2*E)*g^2 := by
  have hE := (h 0 ⟨le_rfl,zero_le_one⟩).1.trans (h 0 ⟨le_rfl,zero_le_one⟩).2
  have hM := (h 1 ⟨zero_le_one,le_rfl⟩).1
  rw [cdf_one ht] at hM
  have hw : ∀ n ∈ rows T, 0 ≤ weight T n := fun n _ ↦ row_weight_nonneg ht n
  have hx := fun n (hn : n ∈ rows T) ↦ row_frequency_bounds ht hn
  have hm : (∑ n ∈ rows T, weight T n) ≤ 1 := by
    simpa [moment] using (sub_nonneg.mp hM)
  have span : ∀ i ∈ rows T, ∀ j ∈ rows T, |freq T i - freq T j| ≤ 1 := by
    intro i hi j hj
    exact abs_le.mpr ⟨by linarith [(hx i hi).1,(hx j hj).2],by linarith [(hx i hi).2,(hx j hj).1]⟩
  have hR := finite_loss_bounds hw span g
  have hV := variance_one_sided_cdf ht h
  have hcap := variance_cap hw hx hm
  let V := varianceMass (rows T) (weight T) (freq T)
  let R := lossSum (rows T) (weight T) (freq T) g
  have hrl : 0 ≤ R := hR.1
  have hru : R ≤ ((4/3:ℝ)*Real.pi^4*g^4)*(1/4) :=
    hR.2.trans (mul_le_mul_of_nonneg_left hcap (by positivity))
  have hl := mul_le_mul_of_nonneg_left hV.1 (show 0 ≤ 4*Real.pi^2*g^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left hV.2 (show 0 ≤ 4*Real.pi^2*g^2 by positivity)
  rw [rawDet_eq_cosPair, finite_pair_split]
  change |4*Real.pi^2*g^2*V-R-Real.pi^2/3*g^2| ≤ _ ∧ 4*Real.pi^2*g^2*V-R ≤ _
  change _ ≤ 4*Real.pi^2*g^2*(V-1/12) at hl
  change 4*Real.pi^2*g^2*(V-1/12) ≤ _ at hu
  have epos : 0 ≤ Real.pi^2*E*g^2 := by positivity
  have qpos : 0 ≤ Real.pi^4*g^4 := by positivity
  constructor
  · exact abs_le.mpr ⟨by linarith only [hl,hru],by linarith only [hu,hrl,epos,qpos]⟩
  · linarith only [hu,hrl]


/-- The actual prime variance is positive from the first cutoff containing
two distinct positive frequency atoms. -/
theorem variance_pos_at_three {T : ℝ} (ht : 3 ≤ T) :
    0 < varianceMass (rows T) (weight T) (freq T) := by
  have h1 : 1 < T := by linarith
  have h3 : 3 ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using ht)
  have htwo : 2 ∈ rows T := Finset.mem_range.mpr (by omega)
  have hthree : 3 ∈ rows T := Finset.mem_range.mpr (by omega)
  have hlog := Real.log_pos h1
  have hw2 : 0 < weight T 2 := by
    unfold weight RiemannResearch.RH.primeSquareWeight
    norm_num <;> positivity
  have hw3 : 0 < weight T 3 := by
    unfold weight RiemannResearch.RH.primeSquareWeight
    norm_num <;> positivity
  have he : freq T 2 < freq T 3 := by
    unfold freq
    apply div_lt_div_of_pos_right _ (Real.log_pos h1)
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let term := fun i j ↦ weight T i*weight T j*(freq T i-freq T j)^2
  have hp (i j : ℕ) : 0 ≤ term i j :=
    mul_nonneg (mul_nonneg (row_weight_nonneg h1 i) (row_weight_nonneg h1 j)) (sq_nonneg _)
  have hpos : 0 < term 2 3 := mul_pos (mul_pos hw2 hw3) (sq_pos_of_ne_zero (sub_ne_zero.mpr he.ne))
  have hinner := Finset.single_le_sum (f:=term 2) (fun j _ ↦ hp 2 j) hthree
  have houter := Finset.single_le_sum (f:=fun i ↦ ∑ j ∈ rows T, term i j)
    (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hp i j)) htwo
  exact div_pos (lt_of_lt_of_le hpos (hinner.trans houter)) (by norm_num)

end RiemannResearch.Analysis.PrimeGramCurvature
