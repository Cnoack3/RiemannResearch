import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Selberg's moving abscissa on actual zero neighborhoods

For x = H^κ each occurrence at ordinate γ and displacement d contributes the
closed neighborhood |t − γ| ≤ x^(3d)/log x. We integrate the maximum of the
active displacements, including the floor 1/log x. The zero neighborhoods
are measured at their individual physical widths. Their integrated cost
spends slope 3κ, and an exponential tilt of the true abscissa spends a further
2s. One fixed uniform density estimate with slope a > 3κ + 2s suffices.
For κ ≤ 2/3 and κ log H ≥ 3 the finite maximum equals the maximum over
all nontrivial zeros on H/3 < t ≤ 2H/3. Ingham’s proved density bound gives
a fourth moment of size O(H (log log H)^4) on this interval for 0 < κ < 4/9.

This proves the moving-abscissa moment step in the method of Simonič,
Trudgian and Turnage-Butterbaugh, *Some explicit and unconditional results on gaps
between zeroes of the Riemann zeta-function*, Lemma 3, https://arxiv.org/abs/2010.10675 .
The signed approximation to the continued argument in their Lemma 2 is a
separate analytic input.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.SelbergMovingAbscissa
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs

/-- Physical radius from Selberg's definition, with x = H^κ. -/
def zeroRadius (H κ d : ℝ) : ℝ :=
  Real.exp (3 * κ * (Real.log H * d)) / (κ * Real.log H)

theorem zeroRadius_eq_source {H : ℝ} (hH : 0 < H) (κ d : ℝ) :
    zeroRadius H κ d = (H ^ κ) ^ (3 * d) / Real.log (H ^ κ) := by
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hH κ),Real.log_rpow hH,zeroRadius]
  congr 2 <;> ring

def activeWindow (H κ : ℝ) (i : Copies H) : Set ℝ :=
  Icc (copyOrdinate H i - zeroRadius H κ (copyDisplacement H i))
      (copyOrdinate H i + zeroRadius H κ (copyDisplacement H i))

private def markAt (H κ : ℝ) (i : Copies H) (t : ℝ) : ℝ :=
  if t ∈ activeWindow H κ i then mark H i else κ⁻¹

private def listMax (H κ : ℝ) (t : ℝ) : List (Copies H) → ℝ
  | [] => κ⁻¹
  | i :: l => max (markAt H κ i t) (listMax H κ t l)

/-- The maximum in units of log H, before Selberg's factor of two. -/
def movingMark (H κ t : ℝ) : ℝ :=
  listMax H κ t (Finset.univ : Finset (Copies H)).toList

/-- Selberg's actual center-dependent real part. -/
def movingAbscissa (H κ t : ℝ) : ℝ :=
  1/2 + 2 * movingMark H κ t / Real.log H

private theorem listMax_le_iff (H κ t u : ℝ) (l : List (Copies H)) :
    listMax H κ t l ≤ u ↔ κ⁻¹ ≤ u ∧ ∀ i ∈ l, markAt H κ i t ≤ u := by
  induction l with
  | nil => simp [listMax]
  | cons i l ih => simp [listMax, max_le_iff, ih, and_assoc, and_comm, and_left_comm]

theorem movingMark_le_iff (H κ t u : ℝ) :
    movingMark H κ t ≤ u ↔ κ⁻¹ ≤ u ∧
      ∀ i : Copies H, t ∈ activeWindow H κ i → mark H i ≤ u := by
  rw [movingMark,listMax_le_iff]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0, fun i hi => ?_⟩
    simpa [markAt,hi] using h i (by simp)
  · rintro ⟨h0,h⟩
    refine ⟨h0, fun i _ => ?_⟩
    by_cases hi : t ∈ activeWindow H κ i
    · simpa [markAt,hi] using h i hi
    · simpa [markAt,hi] using h0

private theorem window_mem_iff (H κ t : ℝ) (i : Copies H) :
    t ∈ activeWindow H κ i ↔
      |t - copyOrdinate H i| ≤ zeroRadius H κ (copyDisplacement H i) := by
  rw [activeWindow, mem_Icc, abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Every eligible nontrivial zero is included, even when the zero is repeated
or off the line. The quantification on the right has no height cutoff. -/
theorem movingMark_le_iff_all_zeros {H κ t u : ℝ} (hH : 1 < H)
    (hκ : 0 < κ) (hκ' : κ ≤ 2/3) (hL : 3 ≤ κ * Real.log H)
    (ht : t ∈ Ioc (H/3) (2*H/3)) :
    movingMark H κ t ≤ u ↔ κ⁻¹ ≤ u ∧ ∀ ρ : ℂ, IsNontrivialZero ρ →
      |t - ρ.im| ≤ zeroRadius H κ |ρ.re - 1/2| → Real.log H * |ρ.re-1/2| ≤ u := by
  rw [movingMark_le_iff]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0,?_⟩
    intro ρ hρ hw
    have hd : |ρ.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hρ.2.1], by linarith [hρ.2.2]⟩
    have hr : zeroRadius H κ |ρ.re-1/2| ≤ H/3 := by
      rw [zeroRadius, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hL)]
      have hm : 3*κ*|ρ.re-1/2| ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*κ by positivity)
        linarith only [h1,hκ']
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (Real.log_pos hH).le)
      rw [one_mul,Real.exp_log (by linarith : 0 < H)] at he
      have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ H/3 by linarith)
      calc
        _ = Real.exp ((3*κ*|ρ.re-1/2|)*Real.log H) := by congr 1; ring
        _ ≤ H := he
        _ ≤ _ := by linarith only [hh]
    have hz := abs_le.mp (hw.trans hr)
    have hcut : ρ ∈ cutoff H := mem_cutoff.mpr ⟨hρ,by linarith [ht.1,hz.2],
      by linarith [ht.2,hz.1]⟩
    let i : Copies H := ⟨⟨ρ,hcut⟩,⟨0,multiplicity_pos hcut⟩⟩
    exact h i ((window_mem_iff _ _ _ _).mpr hw)
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun i hi => h i.1.1 (mem_cutoff.mp i.1.property).1
      ((window_mem_iff _ _ _ _).mp hi)⟩

private theorem listMax_measurable (H κ : ℝ) (l : List (Copies H)) :
    Measurable (fun t => listMax H κ t l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    have h : Measurable (markAt H κ i) :=
      Measurable.ite measurableSet_Icc measurable_const measurable_const
    exact h.max ih

private theorem listMax_select {H κ t B : ℝ} (F : ℝ → ℝ) (l : List (Copies H))
    (hf : F κ⁻¹ ≤ B) (hi : ∀ i ∈ l, F (markAt H κ i t) ≤ B) :
    F (listMax H κ t l) ≤ B := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    by_cases hc : markAt H κ i t ≤ listMax H κ t l
    · rw [listMax,max_eq_right hc]
      exact ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    · rw [listMax,max_eq_left (le_of_not_ge hc)]
      exact hi i (by simp)

private def pulse (H κ b : ℝ) (i : Copies H) : ℝ → ℝ :=
  (activeWindow H κ i).indicator (fun _ => Real.exp (b * mark H i))

private theorem pulse_nonneg (H κ b t : ℝ) (i : Copies H) :
    0 ≤ pulse H κ b i t := by
  by_cases ht : t ∈ activeWindow H κ i <;> simp [pulse,ht,(Real.exp_pos _).le]

private theorem exp_movingMark_le (H κ b t : ℝ) :
    Real.exp (b * movingMark H κ t) ≤
      Real.exp (b * κ⁻¹) + ∑ i : Copies H, pulse H κ b i t := by
  classical
  apply listMax_select (fun v => Real.exp (b*v))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => pulse_nonneg _ _ _ _ i))
  · intro i _
    by_cases ht : t ∈ activeWindow H κ i
    · have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Copies H))) =>
          pulse_nonneg H κ b t j) (Finset.mem_univ i)
      rw [markAt,if_pos ht]
      simp only [pulse,indicator_of_mem ht] at h
      exact h.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [markAt,if_neg ht]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => pulse_nonneg _ _ _ _ j))

private theorem pulse_integrable (H κ b : ℝ) (i : Copies H) : Integrable (pulse H κ b i) := by
  rw [pulse, activeWindow, integrable_indicator_iff measurableSet_Icc]
  exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr intervalIntegrable_const.1

private theorem pulse_integral {H κ : ℝ} (hH : 1 < H) (hκ : 0 < κ) (b : ℝ) (i : Copies H) :
    ∫ t, pulse H κ b i t = (2 / (κ * Real.log H)) * Real.exp ((b + 3*κ) * mark H i) := by
  have hL : 0 < κ * Real.log H := mul_pos hκ (Real.log_pos hH)
  have hr : 0 ≤ zeroRadius H κ (copyDisplacement H i) := div_nonneg (Real.exp_nonneg _) hL.le
  rw [pulse, activeWindow, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith)]
  rw [add_mul,Real.exp_add]
  simp only [smul_eq_mul,zeroRadius,mark]
  ring

private theorem exp_movingMark_integrableOn (H κ b : ℝ) :
    IntegrableOn (fun t => Real.exp (b * movingMark H κ t)) (Ioc (H/3) (2*H/3)) := by
  have hp : IntegrableOn (fun t => ∑ i : Copies H, pulse H κ b i t) (Ioc (H/3) (2*H/3)) :=
    integrable_finsetSum _ fun i _ => (pulse_integrable H κ b i).integrableOn
  have h0 : IntegrableOn (fun _ => Real.exp (b * κ⁻¹)) (Ioc (H/3) (2*H/3)) :=
    intervalIntegrable_const.1
  apply (h0.add hp).mono'
  · exact (Real.measurable_exp.comp
      (measurable_const.mul (listMax_measurable _ _ _))).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply] using
        exp_movingMark_le H κ b t

/-- The integrated cost of each actual active zero window is its physical
width times the tilt of its mark. This estimate uses no density hypothesis. -/
theorem movingMark_exp_integral_le {H κ : ℝ} (hH : 1 < H) (hκ : 0 < κ) (b : ℝ) :
    ∫ t in Ioc (H/3) (2*H/3), Real.exp (b * movingMark H κ t) ≤
      (H/3) * Real.exp (b * κ⁻¹) + (2 / (κ * Real.log H)) *
        ∑ i : Copies H, Real.exp ((b + 3*κ) * mark H i) := by
  let J := Ioc (H/3) (2*H/3)
  have h0 : IntegrableOn (fun _ => Real.exp (b * κ⁻¹)) J := intervalIntegrable_const.1
  have hp (i : Copies H) : IntegrableOn (pulse H κ b i) J :=
    (pulse_integrable H κ b i).integrableOn
  have hsum : IntegrableOn (fun t => ∑ i : Copies H, pulse H κ b i t) J :=
    integrable_finsetSum _ (fun i _ => hp i)
  have hle := setIntegral_mono_on (exp_movingMark_integrableOn H κ b) (h0.add hsum)
    measurableSet_Ioc (fun t _ => exp_movingMark_le H κ b t)
  calc
    _ ≤ ∫ t in J, Real.exp (b * κ⁻¹) + ∑ i : Copies H, pulse H κ b i t := hle
    _ = (H/3)*Real.exp (b*κ⁻¹) + ∑ i : Copies H, ∫ t in J, pulse H κ b i t := by
      rw [integral_add h0 hsum,integral_finsetSum _ (fun i _ => hp i),setIntegral_const]
      dsimp only [J]
      rw [Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul]
      ring
    _ ≤ (H/3)*Real.exp (b*κ⁻¹) +
        ∑ i : Copies H, (2 / (κ*Real.log H))*Real.exp ((b+3*κ)*mark H i) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i _
      exact (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun t => pulse_nonneg H κ b t i)) (pulse_integrable H κ b i)).trans_eq
          (pulse_integral hH hκ b i)
    _ = _ := by rw [Finset.mul_sum]

theorem scaled_movingAbscissa {H : ℝ} (hH : 1 < H) (κ t : ℝ) :
    Real.log H * (movingAbscissa H κ t - 1/2) = 2 * movingMark H κ t := by
  rw [movingAbscissa]
  field_simp [(Real.log_pos hH).ne']
  ring

private theorem finite_exp_density_le {H a κ s C c K : ℝ} (hH : 1 < H) (hκ : 0 < κ)
    (hs : 0 < s) (hroom : 2 * s + 3 * κ < a) (hC : 0 ≤ C) (hc : 0 < c)
    (hcount : c * H * Real.log H ≤ (Ncount 0 H : ℝ))
    (hupper : (Ncount 0 H : ℝ) ≤ K * H * Real.log H) (hD : SelbergDensityBound H C a) :
    ∫ t in Ioc (H/3) (2*H/3), Real.exp (s * (Real.log H * (movingAbscissa H κ t - 1/2))) ≤
      (Real.exp ((2*s)*κ⁻¹)/3 + (2/κ)*(1+(2*C/c)*((2*s+3*κ)/(a-(2*s+3*κ))))*K)*H := by
  let q : ℝ := 2*s + 3*κ
  let M : ℝ := 1+(2*C/c)*(q/(a-q))
  have hq : 0 < q := by dsimp [q]; positivity
  have hqa : 0 < a-q := sub_pos.mpr hroom
  have hF : 0 ≤ (2*C/c)*(q/(a-q)) := by positivity
  have hM : 0 < M := by dsimp [M]; linarith only [hF]
  have hHpos := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  have hN : 0 < (Ncount 0 H : ℝ) := (mul_pos (mul_pos hc hHpos) hL).trans_le hcount
  have hmean : (∑ i : Copies H, (Ncount 0 H : ℝ)⁻¹ * Real.exp (q * mark H i)) ≤ M := by
    apply (normalized_exp_mark_le hH hq.le hroom hC hc hD hcount).trans
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (sub_le_self 1 (Real.exp_nonneg _)) hF).trans_eq (mul_one _))
  have hraw : (∑ i : Copies H, Real.exp (q * mark H i)) ≤ M * (K * H * Real.log H) := by
    have hdiv : (∑ i : Copies H, Real.exp (q * mark H i)) / (Ncount 0 H : ℝ) ≤ M := by
      simpa only [div_eq_inv_mul,Finset.mul_sum] using hmean
    exact ((div_le_iff₀ hN).mp hdiv).trans (mul_le_mul_of_nonneg_left hupper hM.le)
  have hp : 0 ≤ 2/(κ*Real.log H) := by positivity
  simp_rw [scaled_movingAbscissa hH κ]
  have htilt (t : ℝ) : s*(2*movingMark H κ t) = (2*s)*movingMark H κ t := by ring
  simp_rw [htilt]
  apply (movingMark_exp_integral_le hH hκ (2*s)).trans
  calc
    _ ≤ (H/3)*Real.exp ((2*s)*κ⁻¹) + 2/(κ*Real.log H)*(M*(K*H*Real.log H)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hraw hp)
    _ = _ := by dsimp [M,q]; field_simp [hκ.ne',hL.ne']

/-- One positive density slope suffices for an exponential moment of the
actual Selberg abscissa whenever the neighborhood widths and the moment tilt
fit within this slope. The constants are independent of the height. -/
theorem movingAbscissa_exp_moment_of_density {a κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hroom : 2 * s + 3 * κ < a) (hD : UniformSelbergDensity a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℝ in atTop,
      ∫ t in Ioc (H/3) (2*H/3),
        Real.exp (s * (Real.log H * (movingAbscissa H κ t - 1/2))) ≤ B*H := by
  obtain ⟨C,H₀,hC,hH₀,hD⟩ := hD
  obtain ⟨K,hK,hupper⟩ := exists_count_le_height_log
  let c : ℝ := 1 / (16 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hqa := sub_pos.mpr hroom
  refine ⟨Real.exp ((2*s)*κ⁻¹)/3 + (2/κ)*(1+(2*C/c)*((2*s+3*κ)/(a-(2*s+3*κ))))*K,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H₀, eventually_ge_atTop (9 : ℝ), eventually_count_ge_log]
    with H hH₀' h9 hcount
  exact finite_exp_density_le (hH₀.trans_le hH₀') hκ hs hroom hC hc
    hcount (hupper H h9) (hD H hH₀')

/-- Ingham's proved absolute density profile gives a logarithmic loss of
two in the normalized moving-abscissa exponential moment, without any
additional analytic premise. -/
theorem movingAbscissa_exp_moment_ingham {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hroom : 2 * s + 3 * κ < 4 / 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℝ in atTop,
      ∫ t in Ioc (H/3) (2*H/3), Real.exp (s * (Real.log H * (movingAbscissa H κ t - 1/2))) ≤
        B * H * (Real.log H)^2 := by
  obtain ⟨A,H₀,hA,hH₀,hprofile⟩ := ingham_tangent_density_log_loss
  obtain ⟨K,hK,hupper⟩ := exists_count_le_height_log
  let c : ℝ := 1/(16*Real.pi)
  let q := 2*s+3*κ
  let P := Real.exp ((2*s)*κ⁻¹)/3 + (2/κ)*K
  let Q := (2/κ)*((2*A/c)*(q/(4/3-q)))*K
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqa : 0 < 4/3-q := sub_pos.mpr hroom
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨P+Q, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop H₀,eventually_ge_atTop (9:ℝ),eventually_count_ge_log,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with H ht h9 hcount hlog
  have hH : 1 < H := by linarith only [h9]
  have hD : SelbergDensityBound H (A*(Real.log H)^2) (4/3) := by
    rw [selbergDensityBound_iff_exp H _ _ (zero_lt_one.trans hH)]
    intro σ hσ
    have hh : rightInclusiveCount H σ ≤ A * H * (Real.log H)^(3:ℕ) *
        Real.exp (-((4/3)*Real.log H)*(σ-1/2)) := by simpa using hprofile H ht σ hσ
    exact hh.trans_eq (by ring)
  apply (finite_exp_density_le hH hκ hs hroom (mul_nonneg hA (sq_nonneg _)) hc
    hcount (hupper H h9) hD).trans
  have hL2 : 1 ≤ (Real.log H)^2 := by nlinarith only [hlog,sq_nonneg (Real.log H - 1)]
  have hPL := mul_le_mul_of_nonneg_left hL2 hP.le
  calc
    _ = (P + Q * (Real.log H)^2)*H := by dsimp [P,Q,q]; ring
    _ ≤ (P*(Real.log H)^2 + Q*(Real.log H)^2)*H :=
      mul_le_mul_of_nonneg_right (add_le_add (by simpa using hPL) le_rfl) (by linarith)
    _ = _ := by ring

/-- The polynomial-exponential moments appearing in the source Lemma 3.
For fixed x = H^κ and ξ = H^r this is the normalized form of the bound for
∫ (σₓ,ₜ − 1/2)^n ξ^(σₓ,ₜ − 1/2) dt. -/
theorem movingAbscissa_weighted_moment_of_density {a κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 ≤ r) (hroom : 2 * r + 3 * κ < a) (hD : UniformSelbergDensity a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∫ t in Ioc (H/3) (2*H/3), (Real.log H * (movingAbscissa H κ t - 1/2))^n *
        Real.exp (r * (Real.log H * (movingAbscissa H κ t - 1/2))) ≤ C*H := by
  let s := (a-(2*r+3*κ))/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hrs : 0 < r+s := by linarith
  have hfit : 2*(r+s) + 3*κ < a := by dsimp [s]; linarith
  obtain ⟨B,hB,hmoment⟩ := movingAbscissa_exp_moment_of_density hκ hrs hfit hD
  let D := (n.factorial : ℝ) / s^n
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hDpos : 0 < D := div_pos hn (pow_pos hs n)
  refine ⟨D*B, mul_pos hDpos hB, ?_⟩
  filter_upwards [hmoment,eventually_gt_atTop (1:ℝ)] with H hm hH
  let z := fun t => Real.log H * (movingAbscissa H κ t - 1/2)
  have hz (t : ℝ) : 0 ≤ z t := by
    have hf := ((movingMark_le_iff H κ t (movingMark H κ t)).mp le_rfl).1
    rw [show z t = 2*movingMark H κ t from scaled_movingAbscissa hH κ t]
    exact mul_nonneg (by norm_num) ((inv_pos.mpr hκ).le.trans hf)
  have hpoint (t : ℝ) : (z t)^n * Real.exp (r*z t) ≤ D * Real.exp ((r+s)*z t) := by
    have hp := (div_le_iff₀ hn).mp
      (Real.pow_div_factorial_le_exp (s*z t) (mul_nonneg hs.le (hz t)) n)
    have hn' : (z t)^n ≤ (Real.exp (s*z t)*(n.factorial:ℝ))/s^n :=
      (le_div_iff₀ (pow_pos hs n)).mpr (by simpa only [mul_pow,mul_comm] using hp)
    calc
      _ ≤ ((Real.exp (s*z t)*(n.factorial:ℝ))/s^n) * Real.exp (r*z t) :=
        mul_le_mul_of_nonneg_right hn' (Real.exp_nonneg _)
      _ = _ := by rw [add_mul,Real.exp_add]; dsimp [D]; ring
  have hzmeas : Measurable z := by
    have heq : z = fun t => 2*movingMark H κ t := funext (scaled_movingAbscissa hH κ)
    rw [heq]; exact measurable_const.mul (listMax_measurable _ _ _)
  let J := Ioc (H/3) (2*H/3)
  have he : IntegrableOn (fun t => Real.exp ((r+s)*z t)) J := by
    have e (t : ℝ) : (r+s)*z t = (2*(r+s))*movingMark H κ t := by
      dsimp [z]; rw [scaled_movingAbscissa hH κ]; ring
    simp_rw [e]; exact exp_movingMark_integrableOn H κ (2*(r+s))
  have hg := he.const_mul D
  have hf : IntegrableOn (fun t => (z t)^n * Real.exp (r*z t)) J := by
    apply hg.mono' ((hzmeas.pow_const n).mul
      (Real.measurable_exp.comp (measurable_const.mul hzmeas))).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      change ‖(z t)^n * Real.exp (r*z t)‖ ≤ D * Real.exp ((r+s)*z t)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hz t) n) (Real.exp_nonneg _))]
      exact hpoint t
  calc
    _ ≤ ∫ t in J, D*Real.exp ((r+s)*z t) :=
      setIntegral_mono_on hf hg measurableSet_Ioc (fun t _ => hpoint t)
    _ = D * ∫ t in J, Real.exp ((r+s)*z t) := integral_const_mul _ _
    _ ≤ D * (B*H) := mul_le_mul_of_nonneg_left hm hDpos.le
    _ = _ := by ring

/-- The actual moving-abscissa fourth moment at Selberg scale, conditional
only on uniform zero density with enough slope for the active windows. -/
theorem movingAbscissa_fourth_moment_of_density {a κ : ℝ} (hκ : 0 < κ)
    (hroom : 3 * κ < a) (hD : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∫ t in Ioc (H/3) (2*H/3), (Real.log H * (movingAbscissa H κ t - 1/2))^4 ≤ C*H := by
  simpa only [zero_mul,mul_zero,zero_add,Real.exp_zero,mul_one] using
    movingAbscissa_weighted_moment_of_density (r:=0) hκ (by norm_num) (by simpa using hroom) hD 4

/-- A premise-free fourth moment for the actual moving abscissa, with the
(log log H)^4 loss from Ingham's proved density bound. The constant is
independent of H. -/
theorem movingAbscissa_fourth_moment_ingham {κ : ℝ} (hκ : 0 < κ) (hroom : 3 * κ < 4 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∫ t in Ioc (H/3) (2*H/3), (Real.log H * (movingAbscissa H κ t - 1/2))^4 ≤
        C*H*(Real.log (Real.log H))^4 := by
  let u := (4/3 - 3*κ)/8
  have hu : 0 < u := by dsimp [u]; linarith
  have hfit : 2*(2*u)+3*κ < 4/3 := by dsimp [u]; linarith
  obtain ⟨B,hB,hm⟩ := movingAbscissa_exp_moment_ingham hκ (show 0 < 2*u by positivity) hfit
  let D := 24 / u^4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(2/u)^4/3 + D*B, by positivity, ?_⟩
  filter_upwards [hm,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with H hm hH hL hll
  let L := Real.log H
  let z := fun t => L*(movingAbscissa H κ t - 1/2)
  let M := (2/u)*Real.log L
  let J := Ioc (H/3) (2*H/3)
  have hL0 : 0 < L := Real.log_pos hH
  have hL2 : 0 < L^2 := pow_pos hL0 2
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Real.log_pos hL).le
  have hz (t : ℝ) : 0 ≤ z t := by
    have hf := ((movingMark_le_iff H κ t (movingMark H κ t)).mp le_rfl).1
    rw [show z t = 2*movingMark H κ t from scaled_movingAbscissa hH κ t]
    exact mul_nonneg (by norm_num) ((inv_pos.mpr hκ).le.trans hf)
  have heq (t : ℝ) : (2*u)*z t = (2*(2*u))*movingMark H κ t := by
    rw [show z t = 2*movingMark H κ t from scaled_movingAbscissa hH κ t]; ring
  have hexp : IntegrableOn (fun t => Real.exp ((2*u)*z t)) J := by
    simp_rw [heq]; exact exp_movingMark_integrableOn H κ (2*(2*u))
  have hg0 : IntegrableOn (fun _ : ℝ => M^4) J := intervalIntegrable_const.1
  have hg1 := hexp.const_mul (D/L^2)
  have hpoint (t : ℝ) : (z t)^4 ≤ M^4 + (D/L^2)*Real.exp ((2*u)*z t) := by
    by_cases hsmall : z t ≤ M
    · exact (pow_le_pow_left₀ (hz t) hsmall 4).trans (le_add_of_nonneg_right (by positivity))
    have hm' : 2*Real.log L ≤ u*z t := by
      have hid : u * M = 2 * Real.log L := by
        dsimp only [M]
        field_simp [hu.ne']
      rw [← hid]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hu.le
    have hlex : L^2 ≤ Real.exp (u*z t) := by
      calc
        _ = Real.exp (2*Real.log L) := by rw [two_mul,Real.exp_add,Real.exp_log hL0]; ring
        _ ≤ _ := Real.exp_le_exp.mpr hm'
    have hex : Real.exp (u*z t) ≤ Real.exp ((2*u)*z t)/L^2 := (le_div_iff₀ hL2).mpr (by
      calc
        _ ≤ Real.exp (u*z t)*Real.exp (u*z t) :=
          mul_le_mul_of_nonneg_left hlex (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring)
    have hp := Real.pow_div_factorial_le_exp (u*z t) (mul_nonneg hu.le (hz t)) 4
    norm_num [Nat.factorial,mul_pow] at hp
    have hp' : (z t)^4 ≤ (24*Real.exp (u*z t))/u^4 :=
      (le_div_iff₀ (pow_pos hu 4)).mpr (by linarith only [hp])
    calc
      _ ≤ D*Real.exp (u*z t) := hp'.trans_eq (by dsimp [D]; ring)
      _ ≤ D*(Real.exp ((2*u)*z t)/L^2) := mul_le_mul_of_nonneg_left hex hD.le
      _ ≤ _ := by
        rw [show D*(Real.exp ((2*u)*z t)/L^2) = (D/L^2)*Real.exp ((2*u)*z t) by ring]
        exact le_add_of_nonneg_left (pow_nonneg hM 4)
  have hzmeas : Measurable z := by
    have eqn : z = fun t => 2*movingMark H κ t := funext (scaled_movingAbscissa hH κ)
    rw [eqn]; exact measurable_const.mul (listMax_measurable _ _ _)
  have hf : IntegrableOn (fun t => (z t)^4) J := (hg0.add hg1).mono'
    (hzmeas.pow_const 4).aestronglyMeasurable (ae_of_all _ (fun t => by
      simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hz t) 4)] using
        hpoint t))
  have hlog4 : 1 ≤ (Real.log L)^4 := one_le_pow₀ (show 1 ≤ Real.log L from hll)
  have hDB : D*B*H ≤ D*B*H*(Real.log L)^4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog4 (show 0 ≤ D*B*H by positivity)
  calc
    _ ≤ ∫ t in J, M^4 + (D/L^2)*Real.exp ((2*u)*z t) :=
      setIntegral_mono_on hf (hg0.add hg1) measurableSet_Ioc (fun t _ => hpoint t)
    _ = (H/3)*M^4 + (D/L^2)* ∫ t in J, Real.exp ((2*u)*z t) := by
      rw [integral_add hg0 hg1, setIntegral_const, integral_const_mul]
      dsimp only [J]
      rw [Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    _ ≤ (H/3)*M^4 + (D/L^2)*(B*H*L^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (div_nonneg hD.le hL2.le))
    _ = (H/3)*M^4 + D*B*H := by field_simp [hL0.ne']
    _ ≤ (H/3)*M^4 + D*B*H*(Real.log L)^4 := add_le_add le_rfl hDB
    _ = _ := by dsimp [M,L]; ring

/--
info: 'RiemannResearch.Analysis.SelbergMovingAbscissa.movingMark_le_iff_all_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingMark_le_iff_all_zeros

/--
info: 'RiemannResearch.Analysis.SelbergMovingAbscissa.movingMark_exp_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingMark_exp_integral_le

/--
info: 'RiemannResearch.Analysis.SelbergMovingAbscissa.movingAbscissa_fourth_moment_of_density' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingAbscissa_fourth_moment_of_density

/--
info: 'RiemannResearch.Analysis.SelbergMovingAbscissa.movingAbscissa_fourth_moment_ingham' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingAbscissa_fourth_moment_ingham

end RiemannResearch.Analysis.SelbergMovingAbscissa
