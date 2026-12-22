import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.Analysis.PalmDilation
import RiemannResearch.Analysis.SinePalmDilationModel
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SignedCoveragePalmLaw
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.ParetoGapJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-sided all-width criterion for the sine–Palm gap law

The area is fixed by the first moment. Its positive and negative
discrepancies determine each other even if there are repeated ordinates.
See PRIME_PARETO_SCALES.md for the analytic rank estimates.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePareto
open PalmDilation (Valid)
open DyadicVoid DyadicFirstGapContour SinePalmGapBlockSieve

private theorem point_nonneg (a x : ℝ) : 0 ≤ transform a x :=
  div_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem point_area {x : ℝ} (hx : 0 ≤ x) :
    (∫ a in Ioi (0:ℝ), transform a x) = (Real.pi/2)*x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [transform]
  let g := fun a : ℝ => x * Real.arctan (a/x)
  have hd (a : ℝ) (_ha : a ∈ Ici (0:ℝ)) :
      HasDerivAt g (transform a x) a := by
    have h := (((hasDerivAt_id' a).div_const x).arctan).const_mul x
    have he : transform a x = x * (1 / (1 + (a/x)^2) * (1/x)) := by
      unfold transform
      field_simp
      ring
    rw [he]
    exact h
  have ht : Tendsto g atTop (𝓝 (x*(Real.pi/2))) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_id.atTop_div_const hx)).const_mul x
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun a _ => point_nonneg a x) ht]
  simp [g, mul_comm]

private theorem point_int {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun a => transform a x) (Ioi (0:ℝ)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [transform]
  by_contra hn
  have he := integral_undef hn
  rw [point_area hx.le] at he
  exact (ne_of_gt (by positivity)) he

private theorem joint_int {μ : ProbabilityMeasure ℝ} (hm : Valid μ) :
    Integrable (fun p : ℝ × ℝ => transform p.2 p.1)
      ((μ : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
  have hc : Measurable (fun p : ℝ × ℝ => transform p.2 p.1) := by
    unfold transform
    fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  refine ⟨hm.1.mono (fun _ h => point_int h), ?_⟩
  apply (hm.2.const_mul (Real.pi/2)).congr
  filter_upwards [hm.1] with x hx
  simp only [Real.norm_of_nonneg (point_nonneg _ _), point_area hx, id_eq]

theorem reading_int {μ : ProbabilityMeasure ℝ} (hm : Valid μ) :
    IntegrableOn (reading μ) (Ioi (0:ℝ)) :=
  (joint_int hm).integral_prod_right

theorem reading_area {μ : ProbabilityMeasure ℝ} (hm : Valid μ) :
    (∫ a in Ioi (0:ℝ), reading μ a) = (Real.pi/2) * ∫ x : ℝ, x ∂μ := by
  unfold reading
  have h : Integrable (Function.uncurry (fun x a => transform a x))
      ((μ : Measure ℝ).prod (volume.restrict (Ioi 0))) := joint_int hm
  rw [← integral_integral_swap h, ← integral_const_mul]
  exact integral_congr_ae (hm.1.mono fun _ hx => point_area hx)

def shortfall (μ ν : ProbabilityMeasure ℝ) (a : ℝ) :=
  max (reading ν a - reading μ a) 0

def deficit (μ ν : ProbabilityMeasure ℝ) :=
  ∫ a in Ioi (0:ℝ), shortfall μ ν a

def distance (μ ν : ProbabilityMeasure ℝ) :=
  ∫ a in Ioi (0:ℝ), |reading μ a - reading ν a|

private theorem short_int {μ ν : ProbabilityMeasure ℝ} (hμ : Valid μ) (hν : Valid ν) :
    IntegrableOn (shortfall μ ν) (Ioi (0:ℝ)) :=
  ((reading_int hν).sub (reading_int hμ)).sup (integrable_zero ℝ ℝ _)

theorem balance {μ ν : ProbabilityMeasure ℝ} (hμ : Valid μ) (hν : Valid ν) :
    distance μ ν = Real.pi/2*((∫ x : ℝ, x ∂μ) - ∫ x : ℝ, x ∂ν) + 2*deficit μ ν := by
  have hd : IntegrableOn (fun a => reading μ a - reading ν a) (Ioi (0:ℝ)) :=
    (reading_int hμ).sub (reading_int hν)
  unfold distance deficit
  rw [mul_sub, ← reading_area hμ, ← reading_area hν,
    ← integral_sub (reading_int hμ) (reading_int hν), ← integral_const_mul,
    ← integral_add hd ((short_int hμ hν).const_mul 2)]
  apply integral_congr_ae
  filter_upwards with a
  unfold shortfall
  rcases le_total (reading μ a) (reading ν a) with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl), max_eq_left (sub_nonneg.mpr hl)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hl)]
    ring

private theorem right_bound (x : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |transform a x - transform b x| ≤ 2*(b-a)/a := by
  have hb := ha.trans_le hab
  have h₁ : transform a x ≤ 1 :=
    (div_le_one (by positivity : 0 < a^2 + x^2)).mpr (by nlinarith)
  have h₂ : (a+b)/(b^2+x^2) ≤ 2/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+2*b by positivity)]
  have h₃ := sub_nonneg.mpr hab
  rw [show transform a x - transform b x =
      transform a x * ((a+b)/(b^2+x^2)) * (b-a) by
        unfold transform
        field_simp
        ring, abs_of_nonneg
        (mul_nonneg (mul_nonneg (point_nonneg a x) (by positivity)) h₃)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) zero_le_one) h₃).trans_eq (by ring)

private theorem x_int (μ : ProbabilityMeasure ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (transform a) (μ : Measure ℝ) := by
  have hc : Continuous (transform a) := by
    unfold transform
    fun_prop (disch := intros; positivity)
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (point_nonneg _ _)]
  exact (div_le_one (by positivity : 0 < a^2 + x^2)).mpr (by nlinarith)

theorem reading_modulus (μ : ProbabilityMeasure ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |reading μ a - reading μ b| ≤ 2*(b-a)/a := by
  unfold reading
  rw [← integral_sub (x_int μ ha) (x_int μ (ha.trans_le hab)), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le
    (integrable_const (μ := (μ : Measure ℝ)) (2*(b-a)/a))
    (f := fun x => transform a x - transform b x)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (right_bound x ha hab))
  simpa using h

/-- A discrepancy at any one positive width forces a quantitative area loss. -/
theorem local_cost {μ ν : ProbabilityMeasure ℝ} (hμ : Valid μ) (hν : Valid ν)
    {a e : ℝ} (ha : 0 < a) (he : 0 < e) (hd : e ≤ |reading μ a - reading ν a|) :
    a*e^2/16 ≤ distance μ ν := by
  let b := a + a*e/8
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hi : IntegrableOn (fun x => |reading μ x - reading ν x|) (Ioi (0:ℝ)) :=
    ((reading_int hμ).sub (reading_int hν)).abs
  have hsub : Ioc a b ⊆ Ioi 0 := fun _ hx => ha.trans hx.1
  calc
    _ = ∫ _x in Ioc a b, e/2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
      unfold b
      ring
    _ ≤ ∫ x in Ioc a b, |reading μ x - reading ν x| := by
      apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
        (hi.mono_set hsub) measurableSet_Ioc
      intro x hx
      have hb : 2*(x-a)/a ≤ e/4 := by
        rw [div_le_iff₀ ha]
        have h := hx.2
        unfold b at h
        linarith
      have h₁ := abs_le.mp ((reading_modulus μ ha hx.1.le).trans hb)
      have h₂ := abs_le.mp ((reading_modulus ν ha hx.1.le).trans hb)
      rcases le_abs.mp hd with h|h
      · exact le_abs.mpr (Or.inl (by linarith))
      · exact le_abs.mpr (Or.inr (by linarith))
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallyLE

private theorem valid_empirical : ∀ᶠ T in atTop, Valid (dyadicLaw T) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_pos,
    dyadicLaw_mean.eventually_const_lt zero_lt_one] with T ht hn hm
  constructor
  · rw [SignedCoverageRanks.dyadic_uniform]
    refine ParetoGap.uniform_support (P := fun y : ℝ => 0 ≤ y) hn _ (fun j => ?_) measurableSet_Ici
    exact (le_max_right _ _).trans_eq (SignedCoverageRanks.gap_pos_part ht (Ncount 0 T + j))
  · by_contra h
    exact hm.ne' (integral_undef h)

private theorem valid_target : Valid sineFirstGapLaw := by
  constructor
  · apply ae_iff.mpr
    exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) sineFirstGapLaw_Iic_zero
  · by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans sineFirstGapLaw_mean)

def Lower : Prop := ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ T in atTop, reading sineFirstGapLaw a ≤ reading (dyadicLaw T) a + ε

theorem deficit_of_lower (h : Lower) :
    Tendsto (fun T => deficit (dyadicLaw T) sineFirstGapLaw) atTop (𝓝 0) := by
  unfold deficit
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioi (0:ℝ))) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (reading sineFirstGapLaw)
  · exact valid_empirical.mono fun T ht => (short_int ht valid_target).aestronglyMeasurable
  · refine Eventually.of_forall fun T => ae_of_all _ fun a => ?_
    unfold shortfall
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (integral_nonneg (point_nonneg a)))
      (integral_nonneg (point_nonneg a))
  · exact reading_int valid_target
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  apply tendsto_order.mpr
  constructor
  · exact fun b hb => Eventually.of_forall fun T => hb.trans_le (le_max_right _ _)
  intro b hb
  filter_upwards [h a ha (b/2) (half_pos hb)] with T ht
  exact max_lt (by linarith only [ht,hb]) hb

theorem law_of_deficit
    (h : Tendsto (fun T => deficit (dyadicLaw T) sineFirstGapLaw) atTop (𝓝 0)) :
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  have hd : Tendsto (fun T => distance (dyadicLaw T) sineFirstGapLaw) atTop (𝓝 0) := by
    have hh := ((dyadicLaw_mean.sub_const 1).const_mul (Real.pi/2)).add (h.const_mul 2)
    rw [sub_self, mul_zero, mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [valid_empirical] with T ht
    rw [balance ht valid_target, sineFirstGapLaw_mean]
  apply all_widths_iff.mp
  intro a ha
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [valid_empirical,hd.eventually_lt_const
    (show 0 < a*ε^2/16 by positivity)] with T ht hb
  rw [Real.dist_eq]
  exact lt_of_not_ge fun hn => hb.not_ge (local_cost ht valid_target ha he hn)

theorem lower_iff_gap : Lower ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  refine ⟨fun h => law_of_deficit (deficit_of_lower h), ?_⟩
  intro h a ha ε he
  filter_upwards [(reading_limit h ha).eventually_const_lt
    (sub_lt_self (reading sineFirstGapLaw a) he)] with T ht
  linarith

theorem deficit_iff_gap :
    Tendsto (fun T => deficit (dyadicLaw T) sineFirstGapLaw) atTop (𝓝 0) ↔
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) :=
  ⟨law_of_deficit, fun h => deficit_of_lower (lower_iff_gap.mpr h)⟩

/-- Equal-mean distinct laws necessarily have a positive one-sided area,
even if their masses at zero agree. -/
theorem deficit_pos {μ ν : ProbabilityMeasure ℝ} (hμ : Valid μ) (hν : Valid ν)
    (hm : (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, x ∂ν) (hne : μ ≠ ν) :
    0 < deficit μ ν := by
  by_contra! h
  have hd : distance μ ν ≤ 0 := by
    rw [balance hμ hν, hm, sub_self, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
  have he (a : ℝ) (ha : 0 < a) : reading μ a = reading ν a := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    have hb := local_cost hμ hν ha hp le_rfl
    exact (not_lt_of_ge hd) (lt_of_lt_of_le (by positivity) hb)
  have hs : Accumulates Set.univ :=
    fun ε he' => ⟨ε/2, trivial, half_pos he', half_lt_self he'⟩
  have hread : Matches (fun _ : ℝ => μ) ν Set.univ := by
    intro t _ ht
    rw [← he (Real.sqrt (1+t)) (by positivity)]
    exact tendsto_const_nhds
  have hl := law hs hread (Eventually.of_forall fun _ => hμ.1) hν.1
  exact hne (tendsto_nhds_unique tendsto_const_nhds hl)

/-- In particular an atomic spacing model cannot have zero shortfall
against sine–Palm, regardless of its restricted pair correlations. -/
theorem deficit_pos_of_atom {μ : ProbabilityMeasure ℝ} (hμ : Valid μ)
    (hm : (∫ x : ℝ, x ∂μ) = 1) {s : ℝ} (hatom : (μ : Measure ℝ) {s} ≠ 0) :
    0 < deficit μ sineFirstGapLaw := by
  apply deficit_pos hμ valid_target (hm.trans sineFirstGapLaw_mean.symm)
  intro h
  rw [h] at hatom
  exact hatom (sineFirstGapLaw_atomless s)

/-- Exact error of the tangent at rank j for the complementary reading.
For j ≥ a it is nonnegative everywhere on the half-line. -/
def remainder (a j x : ℝ) :=
  a^2 * (x-j)^2 * (2*j*x + j^2 - a^2) / ((a^2+x^2)*(a^2+j^2)^2)

theorem tangent_identity {a : ℝ} (ha : 0 < a) (j x : ℝ) :
    1 - transform a x =
      1 - transform a j - 2*j*a^2/(a^2+j^2)^2*(x-j) + remainder a j x := by
  unfold transform remainder
  field_simp
  ring

theorem remainder_nonneg {a j x : ℝ} (ha : 0 < a) (hj : a ≤ j) (hx : 0 ≤ x) :
    0 ≤ remainder a j x := by
  have hj' := ha.trans_le hj
  have h : 0 ≤ 2*j*x+j^2-a^2 := by nlinarith
  unfold remainder
  exact div_nonneg (mul_nonneg (by positivity) h) (by positivity)

/-- The rank-2 and rank-3 displacement errors control the first one
when their two weights satisfy the indicated scalar inequality. -/
theorem two_remainders {u v A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (_hc : 0 < C)
    (h : A + B ≤ 6 * C) :
    (v-u)^2 / (6*C) ≤ u^2/A + v^2/B := by
  calc
    _ ≤ (v-u)^2/(A+B) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h
    _ ≤ _ := by
      field_simp
      linarith only [sq_nonneg (B*u + A*v)]

private theorem rem_mono {a j s t : ℝ} (ha : 0 < a) (hj : a ≤ j)
    (hs : j ≤ s) (ht : s ≤ t) : remainder a j s ≤ remainder a j t := by
  rcases hs.eq_or_lt with rfl | h
  · simpa [remainder] using remainder_nonneg ha hj ((ha.le.trans hj).trans ht)
  have hj0 := ha.le.trans hj
  have hs0 := hj0.trans h.le
  have hat := hj.trans h.le
  have slope : 2*s*a^2/(a^2+s^2)^2 ≤ 2*j*a^2/(a^2+j^2)^2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    linarith only [tangent_identity ha s j, tangent_identity ha j s,
      remainder_nonneg ha hj hs0, remainder_nonneg ha hat hj0]
  linarith only [mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr ht),
    tangent_identity ha j s, tangent_identity ha j t, tangent_identity ha s t,
    remainder_nonneg ha hat (hs0.trans ht)]

private def cost (x : ℝ) := 35/4*(x+9/4)

private theorem first_cost {x : ℝ} (hx : 0 ≤ x) :
    remainder (8/5) 1 x / 6 ≤ (x-1)^2/(30+cost x) := by
  have h : 0 ≤ 9763/800*x^2 - 3429/40*x + 1535541/10000 := by
    linarith only [sq_nonneg (x - 34290/9763)]
  have he : (8/5:ℝ)^2 * (2*1*x+1^2-(8/5)^2)*(30+cost x) ≤
      6*((8/5)^2+x^2)*((8/5)^2+1^2)^2 := by
    unfold cost
    linarith only [h]
  unfold remainder
  rw [div_div, div_le_div_iff₀ (by positivity) (by unfold cost; positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (x-1))]

private theorem second_cost {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9 / 4) :
    (y-2)^2/30 ≤ remainder (8/5) 2 y := by
  have he : ((8/5)^2+y^2)*((8/5)^2+2^2)^2 ≤
      (8/5)^2 * (2*2*y+2^2-(8/5)^2)*30 := by
    linarith only [mul_le_mul_of_nonneg_right hy' hy,hy]
  unfold remainder
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (y-2))]

private theorem third_cost {x y : ℝ} (hx : 39 / 50 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 9 / 4) :
    (x+y-3)^2 / cost x ≤ remainder (8/5) 3 (x+y) := by
  have hx0 : 0 < x := by linarith
  have he : ((8/5)^2+(x+y)^2)*((8/5)^2+3^2)^2 ≤
      (8/5)^2 * (2*3*(x+y)+3^2-(8/5)^2)*cost x := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right (add_le_add_right hy' x) (add_nonneg hx0.le hy),
      mul_nonneg (add_nonneg hx0.le hy) (show 0 ≤ x+9/4 by positivity), hx]
  unfold remainder
  rw [div_le_div_iff₀ (by unfold cost; positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (x+y-3))]

/-- The two later ranks pay at least one sixth of the first tangent
remainder. This is a pointwise bound on three consecutive gaps, with
x the first gap and y the sum of the next two. -/
theorem rank_coupling {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    remainder (8/5) 1 x / 6 ≤ remainder (8/5) 2 y + remainder (8/5) 3 (x+y) := by
  rcases le_total x (39/50) with hs | hs
  · have h₁ : remainder (8/5) 1 x ≤ 0 := by
      unfold remainder
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (by linarith)) (by positivity)
    exact (div_nonpos_of_nonpos_of_nonneg h₁ (by norm_num)).trans
      (add_nonneg (remainder_nonneg (by norm_num) (by norm_num) hy)
        (remainder_nonneg (by norm_num) (by norm_num) (add_nonneg hx hy)))
  let z := min y (9/4)
  have hz : 0 ≤ z := le_min hy (by norm_num)
  have hz' : z ≤ 9/4 := min_le_right _ _
  have hb := two_remainders (u := z-2) (v := x+z-3)
    (show (0 : ℝ) < 30 by norm_num) (show 0 < cost x by unfold cost; positivity)
    (show 0 < (30+cost x)/6 by unfold cost; positivity) (by linarith)
  rw [show x+z-3-(z-2) = x-1 by ring, show 6*((30+cost x)/6) = 30+cost x by ring] at hb
  have hc := (first_cost hx).trans (hb.trans
    (add_le_add (second_cost hz hz') (third_cost hs hz hz')))
  rcases le_total y (9/4) with hl | hl
  · simpa only [z, min_eq_left hl] using hc
  rw [show z = 9/4 from min_eq_right hl] at hc
  exact hc.trans (add_le_add
    (rem_mono (by norm_num) (by norm_num) (by norm_num) hl)
    (rem_mono (by norm_num) (by norm_num) (by linarith) (by linarith)))

/-- Jensen's supporting line for propagation to wider scales.
Both arguments on the right are in [0,1]. -/
theorem wider_support {c u v : ℝ} (hc : 1 ≤ c)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    u / (c-(c-1)*u) + c / (c-(c-1)*u)^2 * (v-u) ≤ v / (c-(c-1)*v) := by
  have hp : 0 < c-(c-1)*u := by nlinarith
  have hq : 0 < c-(c-1)*v := by nlinarith
  set p := c-(c-1)*u
  set q := c-(c-1)*v
  field_simp
  unfold p q
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr hc))
    (sq_nonneg (v-u))]

theorem rank_anchor :
    (5/21 : ℝ) < 1/(1+(8/5)^2) - 6/(7*4*(157/50)*(8/5)) := by norm_num

private def corr (j u : ℝ) :=
  (8/5)/(2*((8/5)^2+j^2)) + u/(2*j) - (8/5)/j^2

/-- Rational part of the short-width calculation, after the arctangent bounds. -/
theorem short_arithmetic :
    (8/5)/6 + (7/22)^2 *
      (corr 1 (101220/100000) + corr 2 (67475/100000) + corr 3 (48996/100000) +
       corr 4 (38051/100000) + corr 5 (30971/100000) + corr 6 (26061/100000) +
       corr 7 (22472/100000) + corr 8 (19740/100000)) < 1632/10000 := by
  norm_num [corr]

theorem area_arithmetic :
    let c : ℝ := 5/4
    let b : ℝ := 8/5
    (1632+5586)/10000 - (1/(c*b) - 1/(3*c^2*b^3) + 1/(5*c^3*b^5) -
      1/(7*c^4*b^7) + 1/(9*c^5*b^9) - 1/(11*c^6*b^11)) < 266/1000 := by norm_num

open Lean in
run_cmd do
  for decl in [``reading_area, ``balance, ``local_cost, ``lower_iff_gap,
               ``deficit_iff_gap, ``deficit_pos, ``deficit_pos_of_atom,
               ``tangent_identity, ``remainder_nonneg,
               ``two_remainders, ``rank_coupling, ``short_arithmetic,
               ``wider_support, ``rank_anchor, ``area_arithmetic] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimePareto
