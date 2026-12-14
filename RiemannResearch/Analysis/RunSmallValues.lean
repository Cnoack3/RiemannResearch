import RiemannResearch.Analysis.RunTraceDerivatives
import RiemannResearch.Analysis.RunPrimeCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Small finite Gaussian prime readings

Source: user-provided argument, Prime Windows and Fixed Zeros, §§2–3.
The index of the window may be real. No simplicity assumption is used.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate PrimePhasePassage.SharedArray

def slopeRate (j : ℕ) : ℝ :=
  (insert 0 ((modes j).image (rate j))).max' (Finset.insert_nonempty _ _)

theorem slopeRate_nonneg (j : ℕ) : 0 ≤ slopeRate j :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem rate_le_slopeRate {j : ℕ} {z : ℂ} (hz : z ∈ modes j) : rate j z ≤ slopeRate j :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))

theorem slopeRate_le {j : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ modes j, rate j z ≤ b) : slopeRate j ≤ b := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact h z hz

theorem slopeRate_le_displacement {j : ℕ} (hj : 4 ≤ j) :
    slopeRate j ≤ maximalDisplacement :=
  slopeRate_le maximalDisplacement_nonneg fun _ hz =>
    (rate_lt hj hz).le.trans ((le_abs_self _).trans (displacement_le_maximal hz))

theorem slopeRate_attained {j : ℕ} (hp : 0 < slopeRate j) :
    (leaders j (slopeRate j)).Nonempty := by
  have hm : slopeRate j ∈ insert 0 ((modes j).image (rate j)) := Finset.max'_mem _ _
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left hp.ne')
  exact ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩

theorem slopeRate_tendsto : Tendsto slopeRate atTop (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 0 ≤ b
    · obtain ⟨j,hj,d,hb',⟨z,hz⟩,_⟩ := leading_above h hb
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
      filter_upwards [fixed_mode_above hm ((hb'.trans_eq he.symm).trans (rate_lt hj hm))]
        with k hk
      exact hk.2.trans_le (rate_le_slopeRate hk.1)
    · exact Eventually.of_forall fun j => (lt_of_not_ge h).trans_le (slopeRate_nonneg j)
  · intro b hb
    filter_upwards [eventually_ge_atTop 4] with j hj
    exact (slopeRate_le_displacement hj).trans_lt hb

theorem reading_error {j : ℕ} (hj : 4 ≤ j) :
    ∀ᶠ x : ℝ in atTop, |runReading j x - runTrace j x| ≤ 1 := by
  filter_upwards [(prime_comparison j hj).eventually
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1))] with x hx
  exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩

private def finiteReading (j : ℕ) (p : ℝ × ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 p.2).filter Nat.Prime, Real.log q *
    GaussianPrimePowerTest.heatWeight p.1 (p.1/j) (Real.log q)

private theorem finiteReading_measurable (j : ℕ) : Measurable (finiteReading j) := by
  apply measurable_from_prod_countable_left
  intro n
  dsimp only [finiteReading,GaussianPrimePowerTest.heatWeight]
  fun_prop

private theorem primeSum_measurable (j : ℕ) : Measurable (runPrimeSum j) := by
  have hn : Measurable (fun t : ℝ => ⌊Real.exp (2*t)⌋₊) := by fun_prop
  have he : runPrimeSum j = (finiteReading j) ∘
      (fun t : ℝ => (t,⌊Real.exp (2*t)⌋₊)) := rfl
  rw [he]
  exact (finiteReading_measurable j).comp (measurable_id.prodMk hn)

theorem reading_measurable (j : ℕ) : Measurable (runReading j) := by
  have hm : Measurable (runMain j) := by unfold runMain; fun_prop
  have he : Measurable (fun h : ℝ => Real.exp (h / 2 + (h / (j : ℝ)) / 16)) := by fun_prop
  exact (hm.sub (primeSum_measurable j)).div he

def smallSet (j : ℕ) (b x : ℝ) : Set ℝ :=
  {t ∈ Icc x (x+2) | |runReading j t| ≤ Real.exp (t*b)}

theorem measurableSet_smallSet (j : ℕ) (b x : ℝ) : MeasurableSet (smallSet j b x) :=
  measurableSet_Icc.inter (measurableSet_le (reading_measurable j).abs (by fun_prop))

/-- Exact denominator 2r−1 for r distinct leading roots. -/
def jetOrder (j : ℕ) := 2*(leaders j (slopeRate j)).card - 1

theorem jetOrder_pos {j : ℕ} (hp : 0 < slopeRate j) : 0 < jetOrder j := by
  have hh := Finset.card_pos.mpr (slopeRate_attained hp)
  unfold jetOrder
  omega

theorem exp_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-(x*a))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)

/-- Applies also when the threshold is below 1/j or zero. -/
theorem prime_smallSet_decay {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b)
    (hd : b < slopeRate j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      volume (smallSet j b x) ≤ ENNReal.ofReal
        (C * Real.exp (-(x*((slopeRate j-b)/(jetOrder j:ℝ))))) := by
  let d := slopeRate j
  let m := jetOrder j
  let a := (d-b)/(m:ℝ)
  have hm : 0 < m := jetOrder_pos (hb.trans_lt hd)
  have ha : 0 < a := div_pos (sub_pos.mpr hd) (Nat.cast_pos.mpr hm)
  have hmax : ∀ z ∈ modes j, rate j z ≤ d := fun _ hz => rate_le_slopeRate hz
  obtain ⟨c,hc,hl⟩ := traceJet_large hj (slopeRate_attained (hb.trans_lt hd)) hmax
  obtain ⟨B,hB,hu⟩ := traceJet_bounded hmax (m+1)
  obtain ⟨C,hC,hwin⟩ := (traceJet_deriv j d).windows (m:=m) hc hB
    (fun k hk => hu (k+1) (Nat.succ_le_succ hk)) hl
  let D := 1 + 3/c
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD' : 0 < D := one_pos.trans_le hD
  have hcoef : 2 < c * D^m := by
    have hpow : D ≤ D^m := by simpa using pow_le_pow_right₀ hD (show 1 ≤ m from hm)
    have he : c*D = c+3 := by unfold D; field_simp
    nlinarith
  obtain ⟨T,hT⟩ := eventually_atTop.1 (reading_error hj)
  have hsmall := (exp_decay ha).const_mul D
  rw [mul_zero] at hsmall
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hwin, hsmall.eventually_le_const zero_lt_one,
    eventually_ge_atTop T, eventually_ge_atTop (0:ℝ)] with x hw hx ht h0
  let δ := D * Real.exp (-(x*a))
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : c*δ^m = (c*D^m)*Real.exp (-(x*(d-b))) := by
    unfold δ a
    rw [mul_pow,← Real.exp_nat_mul,← mul_assoc]
    congr 2
    field_simp
  change volume (smallSet j b x) ≤ ENNReal.ofReal (C*D*Real.exp (-(x*a)))
  rw [mul_assoc]
  apply le_trans _ (hw δ hp hx)
  apply measure_mono
  rintro t ⟨hxt,hyt⟩
  refine ⟨hxt,?_⟩
  rw [traceJet_zero,hδ,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h1 : 1 ≤ Real.exp (t*b) := Real.one_le_exp_iff.mpr
    (mul_nonneg (h0.trans hxt.1) hb)
  have ht' : |runTrace j t| ≤ 2*Real.exp (t*b) := by
    linarith [hT t (ht.trans hxt.1),abs_sub_abs_le_abs_sub (runTrace j t) (runReading j t),
      abs_sub_comm (runReading j t) (runTrace j t)]
  calc
    _ ≤ Real.exp (-(t*d)) * (2*Real.exp (t*b)) :=
      mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le
    _ = 2 * Real.exp (-(t*(d-b))) := by
      rw [mul_left_comm,← Real.exp_add,show -(t*d) + t*b = -(t*(d-b)) by ring]
    _ ≤ 2 * Real.exp (-(x*(d-b))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right hxt.1 (sub_nonneg.mpr hd.le)))
    _ < _ := mul_lt_mul_of_pos_right hcoef (Real.exp_pos _)

end RiemannResearch.Analysis.PrimeRuns
