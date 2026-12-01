import RiemannResearch.Analysis.ActualEvenHorizontalMomentRate
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroLoglogTilt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Horizontal transfer at a prescribed square-root-log frequency

The quadratic mark retains every zero occurrence and its actual phase. The sharp finite-height
remainder uses the Selberg density statement with a fixed positive
slope. Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), Theorem
1.2.1, proves that input analytically for each fixed slope below 8/7.
The limiting equivalence follows from the unconditional curved Ingham density theorem.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The exact signed expansion for Landau minus ordinate. -/
theorem sqrtLog_horizontal_residual_eq {T : ℝ} (hT : 1 < T) (u : ℝ) :
    (landauSum T u - ordinateSum T u) / (T : ℂ) -
        (((((u / Real.sqrt (Real.log T)) ^ 2 / 2 : ℝ) : ℂ)) *
          (((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1)) =
      -(horizontalTaylorError T u 1 / (T : ℂ)) := by
  have hL := Real.log_pos hT
  have hS := Real.sqrt_pos.2 hL
  have hT₀ : 0 < T := by linarith
  have hs : (Real.sqrt (Real.log T) : ℂ) ^ 2 = (Real.log T : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  have hco : ((((u / Real.sqrt (Real.log T)) ^ 2 / 2 : ℝ) : ℂ) *
      ((Real.log T / T : ℝ) : ℂ)) = ((u : ℂ) ^ 2 / 2) / T := by
    push_cast
    rw [div_pow, hs]
    field_simp [hL.ne', hT₀.ne']
  rw [← mul_assoc,hco,horizontalTaylorError_one]
  ring

/-- A finite-height bound uniform in all prescribed frequencies with
`u² ≤ B² log T`. The constant tracks the density prefactor and slope. -/
theorem sqrtLog_horizontalTaylorError_le {T u B C a : ℝ}
    (hT : 1 < T) (hC : 0 ≤ C) (ha : 0 < a) (hD : SelbergDensityBound T C a)
    (hu : u ^ 2 ≤ B ^ 2 * Real.log T) (hwidth : 2 * B ^ 2 ≤ a ^ 2 * Real.log T) :
    ‖horizontalTaylorError T u 1 / (T : ℂ)‖ ≤ 4 * C * B ^ 4 / (a ^ 4 * Real.log T) := by
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hq : 0 < a * L := mul_pos ha hL
  let r := |u|/(a * L)
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) hq.le
  have hr2 : r ^ 2 ≤ B ^ 2 / (a ^ 2 * L) := by
    dsimp [r]
    rw [div_pow, sq_abs]
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) (by positivity)).mpr
    calc
      u ^ 2 * (a ^ 2 * L) ≤ (B ^ 2 * L) * (a ^ 2 * L) := by gcongr
      _ = B ^ 2 * (a * L) ^ 2 := by ring
  have hhalf : r ^ 2 ≤ 1 / 2 := hr2.trans (by
    apply (div_le_iff₀ (show 0 < a ^ 2 * L by positivity)).mpr
    linarith)
  have hr1 : r < 1 := by nlinarith [sq_nonneg (r - 1)]
  have huq : |u| < a * L := (div_lt_one hq).mp hr1
  have hgeo := normalized_horizontalTaylorError_geometric_of_selberg T u C a 1 hT hC ha huq hD
  change ‖horizontalTaylorError T u 1 / (T : ℂ)‖ ≤ 2 * C * L * r ^ 4 / (1 - r ^ 2) at hgeo
  apply hgeo.trans
  apply (div_le_iff₀ (show 0 < 1 - r ^ 2 by linarith)).mpr
  have hr4 : r ^ 4 ≤ (B ^ 2 / (a ^ 2 * L)) ^ 2 := by
    rw [show r ^ 4=(r ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg r) hr2 2
  calc
    2 * C * L * r ^ 4 ≤ 2 * C * L * (B ^ 2 / (a ^ 2 * L)) ^ 2 := by gcongr
    _ = 4 * C * B ^ 4 / (a ^ 4 * L) * (1 / 2) := by field_simp; ring
    _ ≤ 4 * C * B ^ 4 / (a ^ 4 * L) * (1 - r ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

/-- The one - term cosh remainder has a quartic zero at the origin. -/
private theorem cosh_quartic_majorant (x : ℝ) :
    Real.coshTaylorRemainder 1 x ≤ Real.exp 1 * x ^ 4 * Real.exp |x| := by
  have hn := abs_nonneg x
  have he : ∀ y : ℝ, 0 ≤ y → Real.cosh y - 1 ≤ Real.exp y := by
    intro y hy
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show - y ≤ y by linarith)]
  have hx4 : |x|^4 = x ^ 4 := by rw [show (4:ℕ) = 2 * 2 by norm_num,pow_mul,sq_abs,←pow_mul]
  rw [← Real.coshTaylorRemainder_abs, ← hx4]
  by_cases h : |x| ≤ 1
  · have hb := Real.coshTaylorRemainder_mul_le 1 |x| 1 hn h
    calc
      _ ≤ |x|^4 * Real.coshTaylorRemainder 1 1 := by simpa using hb
      _ ≤ |x|^4 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left
          ((Real.coshTaylorRemainder_le_cosh_sub_one 1 1).trans (he 1 (by norm_num)))
          (by positivity)
      _ ≤ Real.exp 1 * |x|^4 * Real.exp |x| := by
        calc
          _ = Real.exp 1 * |x|^4 * 1 := by ring
          _ ≤ _ := by gcongr; exact (Real.one_le_exp_iff).mpr hn
  · have h4 : 1 ≤ |x|^4 := one_le_pow₀ (le_of_not_ge h)
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    apply ((Real.coshTaylorRemainder_le_cosh_sub_one 1 _).trans (he _ hn)).trans
    calc
      _ = 1 * Real.exp |x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le he1 h4) (Real.exp_pos _).le

/-- The curved Ingham theorem controls the normalized quadratic remainder
simultaneously on every fixed multiple of the square-root - log band. -/
theorem eventually_sqrtLog_horizontalTaylorError_ingham {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ B * Real.sqrt (Real.log T) →
      ‖horizontalTaylorError T u 1 / (T : ℂ)‖ ≤
        A * ((Real.log (Real.log T)) ^ 4 / Real.log T) := by
  obtain ⟨K,hK,hfour⟩ := exists_ingham_tilted_fourth_moment_bound (2 * B) (by positivity)
  refine ⟨Real.exp 1 * B ^ 4 * K,by positivity,?_⟩
  filter_upwards [hfour,Real.tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (1:ℝ)] with T h4 hLg ht
  intro u hb
  let L := Real.log T
  have hT : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos ht
  have hell : 0 < Real.log L := Real.log_pos hLg
  have hS := Real.sqrt_pos.mpr hL
  have hss := Real.sq_sqrt hL.le
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have hz := Real.log_le_sub_one_of_pos hS
    rw [Real.log_sqrt hL.le] at hz
    linarith
  have hfreq : |u| ≤ 2 * B * L / Real.log L := by
    apply (le_div_iff₀ hell).mpr
    calc
      _ ≤ (B * Real.sqrt L) * (2 * Real.sqrt L) :=
        mul_le_mul hb hlog hell.le (by positivity)
      _ = 2 * B * (Real.sqrt L) ^ 2 := by ring
      _ = 2 * B * L := by rw [hss]
  have hmark := h4 |u| (abs_nonneg _) hfreq
  have hu4 : u ^ 4 ≤ B ^ 4 * L ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) hb 4
    rw [mul_pow] at hh
    rw [show (4:ℕ)=2 * 2 by norm_num, pow_mul, sq_abs, pow_mul (Real.sqrt L),hss] at hh
    simpa only [← pow_mul] using hh
  let M : ℝ := ∑ i : Copies T, (i.1.1.re - 1 / 2) ^ 4 * Real.exp (|u| * |i.1.1.re - 1 / 2|)
  have hmajor : ‖horizontalTaylorError T u 1‖ ≤ Real.exp 1 * u ^ 4 * M := by
    apply (horizontalTaylorError_norm_le T u 1).trans
    rw [realSum_eq_copies]
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := cosh_quartic_majorant (u * (i.1.1.re - 1 / 2))
    simp only [mul_pow,abs_mul] at h
    exact h.trans_eq (by ring)
  have hm : M / T ≤ K * (Real.log L) ^ 4 / L ^ 3 := hmark
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  calc
    _ ≤ Real.exp 1 * u ^ 4 * (M / T) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hmajor hT.le
    _ ≤ Real.exp 1 * u ^ 4 * (K * (Real.log L) ^ 4 / L ^ 3) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ Real.exp 1 * (B ^ 4 * L ^ 2) * (K * (Real.log L) ^ 4 / L ^ 3) := by gcongr
    _ = (Real.exp 1 * B ^ 4 * K) * ((Real.log L) ^ 4 / L) := by field_simp

/-- At any prescribed frequency asymptotic to a nonzero multiple of
`sqrt (log T)`, the transfer carries any limiting quadratic mark with
factor `c² / 2`. Taking `z = 0` characterizes vanishing of the transfer. -/
theorem sqrtLog_horizontal_transfer_iff {c : ℝ} {u : ℝ → ℝ} (hc : c ≠ 0) (z : ℂ)
    (hu : Tendsto (fun T => u T / Real.sqrt (Real.log T)) atTop (𝓝 c)) :
    Tendsto (fun T => (landauSum T (u T) - ordinateSum T (u T)) / (T : ℂ))
        atTop (𝓝 ((((c ^ 2 / 2 : ℝ)) : ℂ) * z)) ↔
      Tendsto (fun T => ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T (u T) 1)
        atTop (𝓝 z) := by
  let B := |c|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbnd : ∀ᶠ T : ℝ in atTop, |u T / Real.sqrt (Real.log T)| ≤ B :=
    hu.abs.eventually_le_const (by dsimp [B]; linarith)
  have hb : ∀ᶠ T : ℝ in atTop, |u T| ≤ B * Real.sqrt (Real.log T) := by
    filter_upwards [hbnd,eventually_gt_atTop (1:ℝ)] with T h hT
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact (div_le_iff₀ (Real.sqrt_pos.2 (Real.log_pos hT))).mp h
  obtain ⟨A, _, hA⟩ := eventually_sqrtLog_horizontalTaylorError_ingham hB.le
  have hdecay : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 4 / Real.log T) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    simp only [Function.comp_def,Real.exp_neg,Real.exp_log (Real.log_pos hT),div_eq_mul_inv]
  have he : Tendsto (fun T => horizontalTaylorError T (u T) 1 / (T : ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto
      (fun T : ℝ => A * ((Real.log (Real.log T)) ^ 4 / Real.log T)) atTop (𝓝 0) by
      simpa using hdecay.const_mul A)
    filter_upwards [hb,hA] with T hbT hAT
    exact hAT (u T) hbT
  let k := fun T : ℝ => ((((u T / Real.sqrt (Real.log T)) ^ 2 / 2 : ℝ)) : ℂ)
  let m := fun T : ℝ => ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T (u T) 1
  let d := fun T : ℝ => (landauSum T (u T) - ordinateSum T (u T)) / (T : ℂ)
  have hk : Tendsto k atTop (𝓝 (((c ^ 2 / 2 : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((hu.pow 2).div_const 2)
  have hk₀ : (((c ^ 2 / 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (pow_ne_zero 2 hc) (by norm_num : (2:ℝ)≠0)
  have hdiff : Tendsto (fun T => d T - k T * m T) atTop (𝓝 0) := by
    apply (show Tendsto (fun T => -(horizontalTaylorError T (u T) 1 / (T : ℂ)))
      atTop (𝓝 0) by simpa using he.neg).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (sqrtLog_horizontal_residual_eq hT (u T)).symm
  let k₀ := (((c ^ 2 / 2 : ℝ)) : ℂ)
  change Tendsto d atTop (𝓝 (k₀ * z)) ↔ Tendsto m atTop (𝓝 z)
  constructor
  · intro hd
    have hkm : Tendsto (fun T => k T * m T) atTop (𝓝 (k₀ * z)) := by
      simpa [sub_sub_cancel] using hd.sub hdiff
    have hzero : k₀ ≠ 0 := hk₀
    have hq : k₀ * z / k₀ = z := by field_simp
    have hquot := hkm.div (show Tendsto k atTop (𝓝 k₀) from hk) hzero
    rw [hq] at hquot
    apply hquot.congr'
    filter_upwards [hk.eventually_ne hk₀] with T hne
    change k T * m T / k T = m T
    field_simp
  · intro hm
    simpa [k₀] using hdiff.add (hk.mul hm)

end RiemannResearch.Analysis.ActualZeroOrdinate
