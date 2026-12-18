import RiemannResearch.Analysis.FMZFejerEndpoint
import RiemannResearch.Analysis.FMZFractionalDyadic
import RiemannResearch.Analysis.FMZFejerReflection
import RiemannResearch.Analysis.FMZFractionalLocalization
import RiemannResearch.Analysis.FMZWeightedWindowCriterion
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.FMZWeightedRow
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Signed localization and nonradial weighted windows

Source: the user-provided FMZ endpoint problem. A bounded dual budget gives
convergence for every dominated family off the punctured window. A vanishing
budget allows the entire unit ball. The two arithmetic tests have different
quantifiers.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint
variable {d : ℕ}

theorem fejer_localization (α : Fin d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    {a : Mode d → ℂ} (ha : Summable (fmzDensity e b a))
    (c : ℝ → Mode d → ℂ) (hc : ∀ T k, ‖c T k‖ ≤ ‖a k‖) :
    Tendsto (fun T => signedError T (angularFrequency α) (c T) -
      smallSignedSum T (angularFrequency α) (c T)) atTop (𝓝 0) :=
  localization_of_off_window α (fmz_summable he hb ha)
    (fejer_off_window α he he' hb hs ha) c hc

theorem fejer_FMZ_iff_small_signed_sum (α : Fin d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    (a : Mode d → ℂ) (ha : Summable (fmzDensity e b a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
      (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) ↔
    Tendsto (fun T => smallSignedSum T (angularFrequency α) a) atTop (𝓝 0) := by
  have h := fejer_localization α he he' hb hs ha (fun _ => a) (fun _ _ => le_rfl)
  rw [← tendsto_sub_nhds_zero_iff]
  change Tendsto (fun T => signedError T (angularFrequency α) a) atTop (𝓝 0) ↔ _
  constructor
  · intro hu
    simpa only [sub_sub_cancel, sub_zero] using hu.sub h
  · intro hu
    simpa only [sub_add_cancel, zero_add] using h.add hu

private theorem weighted_inverse {e b : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b)
    {w : Mode d → ℝ} (hw : ∀ k, fmzWeight e b k ≤ w k) :
    Summable fun k => (w k)⁻¹ := by
  have hp k := (fmzWeight_pos _ _ _).trans_le (hw k)
  exact Summable.of_nonneg_of_le (fun k => (inv_pos.mpr (hp k)).le)
    (fun k => inv_anti₀ (fmzWeight_pos _ _ _) (hw k)) (fmzWeight_inverse he hb)

/-- Every fixed test, allowing a nonradial cost above the indicated weight. -/
theorem fejer_all_weighted_iff (α : Fin d → ℝ) (w : Mode d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    (hw : ∀ k, fmzWeight e b k ≤ w k) :
    (∀ a : Mode d → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) →
      Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
        (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, X ^ 2 *
      nearZeroMass (angularFrequency α) (fun k => (w k)⁻¹) X ≤ C := by
  have hp k := (fmzWeight_pos _ _ _).trans_le (hw k)
  have hi := weighted_inverse he hb hw
  constructor
  · intro h
    exact weighted_window_necessary _ _ hp hi
      (fun a ha => tendsto_sub_nhds_zero_iff.mpr (h a ha))
  · rintro ⟨C,hC⟩ a ha
    have h : Summable (fmzDensity e b a) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (fmzWeight_pos _ _ _).le)
        (fun k => mul_le_mul_of_nonneg_left (hw k) (sq_nonneg _)) ha
    exact (fejer_FMZ_iff_small_signed_sum α he he' hb hs a h).mpr
      (smallSignedSum_of_mass α a (fmz_summable he hb h) (weighted_window_tail _ _ hp hi ha hC))

private theorem weighted_clip (v w : Mode d → ℝ) (hp : ∀ k, 0 < w k)
    (hi : Summable fun k => (w k)⁻¹) {U : ℝ} (hu : 0 < U) :
    let f := fun T k => (min ‖signedMode T (v k)‖ U)^2 / w k
    (∀ T, Summable (f T)) ∧ Tendsto (fun T => ∑' k, f T k) atTop (𝓝 0) := by
  intro f
  have hd (T k) : ‖f T k‖ ≤ U^2 * (w k)⁻¹ := by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hp k).le), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (le_min (norm_nonneg _) hu.le) (min_le_right ..) 2) (inv_pos.mpr (hp k)).le
  have ht (k) : Tendsto (fun T => f T k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => ‖signedMode T (v k)‖) atTop (𝓝 0) := by
      simpa [signedMode] using ((ordinateMode_limit (v k)).sub_const (mainMode (v k))).norm
    simpa only [min_eq_left hu.le,zero_pow (by decide : 2 ≠ 0),zero_div] using
      (((h0.min (tendsto_const_nhds (x:=U))).pow 2).div_const (w k))
  exact ⟨fun T => (hi.mul_left _).of_norm_bounded (hd T), by
    simpa using tendsto_tsum_of_dominated_convergence (hi.mul_left _) ht (Eventually.of_forall hd)⟩

private theorem weighted_near_lower (v w : Mode d → ℝ) (hp : ∀ k, 0 < w k)
    (hi : Summable fun k => (w k)⁻¹)
    (h : Tendsto (fun T => rowMass T v w) atTop (𝓝 0)) :
    Tendsto (fun X => X^2 * nearZeroMass v (fun k => (w k)⁻¹) X) atTop (𝓝 0) := by
  classical
  obtain ⟨c,hc,hl⟩ := OrbitGram.signed_window_lower
  have ht := (h.comp Real.tendsto_exp_atTop).div_const (c^2)
  rw [zero_div] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards with X
    apply mul_nonneg (sq_nonneg _)
    exact tsum_nonneg fun k => by
      split_ifs <;> first | exact (inv_pos.mpr (hp k)).le | exact le_rfl
  filter_upwards [hl,eventually_ge_atTop (0:ℝ)] with X hx hX
  rw [le_div_iff₀ (sq_pos_of_pos hc),mul_comm _ (c^2),← mul_assoc,nearZeroMass,← tsum_mul_left]
  have hsum := summable_signed_dual (Real.exp_pos X) v w hp hi
  apply Real.tsum_le_of_sum_le
  · intro k
    apply mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    split_ifs <;> first | exact (inv_pos.mpr (hp k)).le | exact le_rfl
  intro t
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hsum.sum_le_tsum t
    (fun k _ => div_nonneg (sq_nonneg _) (hp k).le))
  rw [div_eq_mul_inv]
  split_ifs with hk
  · rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc.le hX)
      (hx _ hk.1 hk.2) 2) (inv_nonneg.mpr (hp k).le)
  · rw [mul_zero]
    exact mul_nonneg (sq_nonneg _) (inv_pos.mpr (hp k)).le

/-- In the regime of a vanishing dual bound, the exact squared norm
tends to zero precisely when the scaled reciprocal window mass does. -/
theorem fejer_weighted_row_iff (α : Fin d → ℝ) (w : Mode d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 < b)
    (hw : ∀ k, fmzWeight e b k ≤ w k) :
    Tendsto (fun T => rowMass T (angularHom α) w) atTop (𝓝 0) ↔
    Tendsto (fun X => X^2 * nearZeroMass (angularHom α) (fun k => (w k)⁻¹) X)
      atTop (𝓝 0) := by
  classical
  have hp k := (fmzWeight_pos _ _ _).trans_le (hw k)
  have hi := weighted_inverse he hb hw
  refine ⟨weighted_near_lower _ _ hp hi,?_⟩
  intro hnear
  by_cases hα : ∃ i, α i ≠ 0
  · obtain ⟨i,hαi⟩ := hα
    let v := angularHom α
    let M := 1 + (2 * Real.pi) * ∑ j, |α j|
    have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
    have hv (k : Mode d) : |v k| ≤ M * ‖k‖ :=
      (angularFrequency_bound α k).trans (mul_le_mul_of_nonneg_right
        (by unfold M; linarith) (norm_nonneg k))
    obtain ⟨B,hB,h⟩ := eventually_reflected_cost α i hαi hM hv he he' hb
    obtain ⟨U,hu,hout⟩ := eventually_fejer_outside hM v hv
    obtain ⟨A,hA,hraw⟩ := exists_normalized_ordinate_bound
    obtain ⟨hcs,hct⟩ := weighted_clip v w hp hi hu
    let Z := A + 1/(Real.pi * Real.exp 1)
    let X := fun T : ℝ => Real.log T / 4
    have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.atTop_div_const (by norm_num)
    have hlim := ((hct.const_mul 2).add ((fejerRate_zero hM he hb hs).const_mul
      (2*B))).add ((hnear.comp hX).const_mul ((4*Z)^2))
    simp only [mul_zero,add_zero] at hlim
    apply squeeze_zero' _ _ hlim
    · exact Eventually.of_forall fun _ => tsum_nonneg fun k => div_nonneg (sq_nonneg _) (hp k).le
    filter_upwards [h,hout,eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T ht houtT hT hl
    let P := fun k => 0 < |v k| ∧ |v k| ≤ Real.exp (-(X T))
    let m := fun k => if P k then (w k)⁻¹ else 0
    have hm k : 0 ≤ m k := by
      unfold m; split <;> first | exact (inv_pos.mpr (hp k)).le | exact le_rfl
    have hms : Summable m := by
      apply Summable.of_nonneg_of_le hm _ hi
      intro k
      dsimp only [m]
      split <;> first | exact le_rfl | exact (inv_pos.mpr (hp k)).le
    let f := reflectedCost T (lineRadius M T) v
    let y := fun k => (min ‖signedMode T (v k)‖ U)^2 / w k
    have hy k : 0 ≤ y k := div_nonneg (sq_nonneg _) (hp k).le
    have hpw (k) : ‖signedMode T (v k)‖^2 / w k ≤
        2 * y k + 2 * (f k ^ 2 / fmzWeight e b k) + (4*Z)^2 * ((X T)^2 * m k) := by
      have hf : 0 ≤ f k := by dsimp only [f,reflectedCost]; split <;> positivity
      have hn : 0 ≤ f k ^ 2 / fmzWeight e b k :=
        div_nonneg (sq_nonneg _) (fmzWeight_pos _ _ _).le
      by_cases hk : P k
      · refine le_trans ?_ (le_add_of_nonneg_left
          (add_nonneg (mul_nonneg (by norm_num) (hy _)) (mul_nonneg (by norm_num) hn)))
        have hu' : ‖signedMode T (v k)‖ ≤ 4 * Z * X T := by
          have hu0 := (norm_signedMode_le_raw T (v k)).trans
            (add_le_add (hraw T (v k) hT) le_rfl)
          dsimp only [Z,X]
          nlinarith only [hu0,mul_nonneg (sub_nonneg.mpr hl)
            (by positivity : 0 ≤ 1/(Real.pi*Real.exp 1))]
        dsimp only [m]
        rw [if_pos hk,← mul_assoc,← mul_pow,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
          (inv_pos.mpr (hp k)).le
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (hm _))))
      have hz : ‖signedMode T (v k)‖ ≤ min ‖signedMode T (v k)‖ U + f k := by
        rcases le_total ‖signedMode T (v k)‖ U with hh|hh
        · rw [min_eq_left hh]
          exact le_add_of_nonneg_right hf
        rw [min_eq_right hh]
        exact houtT ht.1 k hk
      have hs' : ‖signedMode T (v k)‖^2 ≤
          2 * (min ‖signedMode T (v k)‖ U)^2 + 2 * f k ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,
          sq_nonneg (min ‖signedMode T (v k)‖ U - f k)]
      refine (div_le_div_of_nonneg_right hs' (hp k).le).trans ?_
      rw [add_div,mul_div_assoc,mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (fmzWeight_pos _ _ _) (hw k)) (by norm_num))
    apply Real.tsum_le_of_sum_le (fun k => div_nonneg (sq_nonneg _) (hp k).le)
    intro s
    refine (Finset.sum_le_sum (fun k _ => hpw k)).trans ?_
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    have hcost : 2 * (∑ k ∈ s, f k ^ 2 / fmzWeight e b k) ≤ 2 * B * fejerRate M e b T :=
      (mul_le_mul_of_nonneg_left (ht.2.2 s) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (mul_assoc ..).symm
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      ((hcs T).sum_le_tsum s (fun k _ => hy k)) (by norm_num)) hcost)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hms.sum_le_tsum s (fun k _ => hm k)) (sq_nonneg _)) (sq_nonneg _))
  · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using hα
    have hv (k : Mode d) : angularHom α k = 0 := by
      change angularFrequency α k = 0
      simp [angularFrequency,hzero]
    simp [rowMass,hv,signedMode,ordinateMode,mainMode,orient,tendsto_const_nhds]

theorem fejer_uniform_weighted_iff (α : Fin d → ℝ) (w : Mode d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 < b)
    (hw : ∀ k, fmzWeight e b k ≤ w k) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖^2 * w k) → (∑' k, ‖a k‖^2 * w k) ≤ 1 →
      ‖signedError T (angularHom α) a‖ < ε) ↔
    Tendsto (fun X => X^2 * nearZeroMass (angularHom α) (fun k => (w k)⁻¹) X)
      atTop (𝓝 0) := by
  rw [← fejer_weighted_row_iff α w he he' hb hs hw]
  have hp k := (fmzWeight_pos _ _ _).trans_le (hw k)
  have hi := weighted_inverse he hb hw
  let Z := fun T => rowMass T (angularHom α) w
  have hz T : 0 ≤ Z T := tsum_nonneg fun k => div_nonneg (sq_nonneg _) (hp k).le
  constructor
  · intro hall
    have hroot : Tendsto (fun T => Real.sqrt (Z T)) atTop (𝓝 0) := by
      apply tendsto_order.2
      refine ⟨fun y hy => Eventually.of_forall (fun T => hy.trans_le (Real.sqrt_nonneg _)),?_⟩
      intro ε hε
      filter_upwards [hall ε hε,eventually_gt_atTop (0:ℝ)] with T hT ht
      obtain ⟨a,ha,hu,hval⟩ := (isGreatest_signedError ht (angularHom α) w hp hi).1
      change ‖signedError T (angularHom α) a‖ = Real.sqrt (Z T) at hval
      exact hval ▸ hT a ha hu
    simpa only [Real.sq_sqrt (hz _),zero_pow (by decide : 2 ≠ 0)] using hroot.pow 2
  · intro h ε hε
    have hroot : Tendsto (fun T => Real.sqrt (Z T)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using h.sqrt
    filter_upwards [hroot.eventually_lt_const hε,eventually_gt_atTop (0:ℝ)] with T ht hT a ha hn
    exact ((isGreatest_signedError hT (angularHom α) w hp hi).2 ⟨a,ha,hn,rfl⟩).trans_lt ht

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.fejer_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejer_localization

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.fejer_all_weighted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejer_all_weighted_iff

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.fejer_uniform_weighted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejer_uniform_weighted_iff

end RiemannResearch.Analysis.GeneralFrequencyFMZ
