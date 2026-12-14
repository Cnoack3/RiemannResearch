import RiemannResearch.Analysis.ActualLewkoBellottiBand
import RiemannResearch.Analysis.ActualCriticalFarStrip
import RiemannResearch.Analysis.HarmonicCover
import RiemannResearch.Analysis.HarmonicCentralDiagonal
import RiemannResearch.Analysis.FiniteEdgeMass
import RiemannResearch.Analysis.HarmonicDensityNumbers
import Mathlib.Tactic

/-!
# Localization of the signed correction at the exact frequency ceiling

Source: HorizontalTransferExceptionalDimension.md, equations (1), (4) and (6).
We retain the signed sum on the actual edge, including every copy. The tail
estimate is uniform in an arbitrary truncation radius measured from the
zero-free boundary in units of 1/log T. We use the existing transfer of the
Bellotti, Huxley and Tao–Bourgain compact-strip density inputs. Bellotti's Theorem 1.2
at https://arxiv.org/abs/2508.02041 supplies the fixed-multiple census.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HorizontalEdge
open ActualZeroOrdinate HorizontalTransferDensity ZeroOrdinate

def width (T : ℝ) := 1 - bellottiAbscissa T

def atom (u : ℝ) (ρ : ℂ) :=
  phase u ρ.im * ((Real.cosh (u * (ρ.re - 1 / 2)) : ℂ) - 1)

def fringe (T u : ℝ) : ℂ := (∑ i : Copies T,
  if radialCoordinate i.1.1 < 13/60 then atom u i.1.1 else 0) / (T:ℂ)

def edgeList (T b : ℝ) := Finset.univ.filter fun i : Copies T => radialCoordinate i.1.1 ≤ b

def edgeSum (T b u : ℝ) : ℂ := (∑ i ∈ edgeList T b, atom u i.1.1) / (T:ℂ)

def boundaryDistance (T : ℝ) (i : Copies T) :=
  Real.log T * (radialCoordinate i.1.1 - width T)

theorem edgeList_card (T b : ℝ) : ((edgeList T b).card:ℝ) = radialCount T b := by
  simp [radialCount,realSum_eq_copies,edgeList]

theorem bounded_list (hc : BellottiBoundedEdgeCount) {M : ℝ} (hm : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ((edgeList T (M*width T)).card : ℝ) ≤ K := by
  obtain ⟨K,hK,h⟩ := hc M hm
  refine ⟨2*K, by positivity, ?_⟩
  filter_upwards [h] with T ht
  rw [edgeList_card]
  exact (radialCount_le_twice_inclusive _ _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem width_limit : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa only [sub_self] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_bellottiAbscissa

theorem width_log : Tendsto (fun T => Real.log T * width T) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_loglog_le_bellottiWidth 1 one_pos,
    eventually_gt_atTop (1:ℝ)] with T h ht
  simpa only [Function.comp_apply,one_mul,mul_comm,width] using
    (div_le_iff₀ (Real.log_pos ht)).mp h

theorem width_pos : ∀ᶠ T : ℝ in atTop, 0 < width T := by
  filter_upwards [width_log.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)] with T h ht
  exact pos_of_mul_pos_right h (Real.log_pos ht).le

theorem outside_boundary (hv : BellottiKorobovVinogradovCount) :
    ∀ᶠ T : ℝ in atTop, ∀ i : Copies T, width T < radialCoordinate i.1.1 := by
  filter_upwards [hv] with T h i
  have h0 := radialCount_le_twice_inclusive T (width T)
  rw [show 1-width T = bellottiAbscissa T by unfold width; ring,
    ← edgeList_card] at h0
  change rightInclusiveCount T (bellottiAbscissa T) = 0 at h
  rw [h,mul_zero] at h0
  by_contra! he
  have hi : 0 < (edgeList T (width T)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  exact h0.not_gt (by exact_mod_cast hi)

theorem atom_norm (u : ℝ) (ρ : ℂ) :
    ‖atom u ρ‖ = Real.cosh (u * |ρ.re-1/2|) - 1 := by
  have he : Real.cosh (u * |ρ.re-1/2|) = Real.cosh (u * (ρ.re-1/2)) := by
    rcases le_total 0 (ρ.re-1/2) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg,Real.cosh_neg]
  rw [atom,norm_mul,phase_norm,one_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,he,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]

/-- Quantitative surplus estimate, valid even on a resonance. -/
theorem edge_surplus {T b u g : ℝ} (hT : 0 < T) (hw : width T < 1 / 2)
    (hz : ∀ i : Copies T, width T < radialCoordinate i.1.1)
    (hu : |u| ≤ HorizontalHarmonicCover.cutoff T g) :
    ‖edgeSum T b u‖ ≤ ((edgeList T b).card:ℝ) * Real.exp (-g/2) := by
  rw [edgeSum,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  refine (_root_.norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ edgeList T b, Real.exp (Real.log T) * Real.exp (-g/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [atom_norm]
      have hd := hz i
      unfold radialCoordinate at hd
      exact edge_cosh_weight_le hw hu (abs_nonneg _) (by linarith)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Real.exp_log hT]; ring

theorem atom_endpoint {T u : ℝ} (i : Copies T) (hT : 1 < T)
    (hw : 0 ≤ width T) (hw' : width T < 1 / 2)
    (hz : width T < radialCoordinate i.1.1)
    (hu : |u| ≤ HorizontalHarmonicCover.cutoff T 0) :
    ‖atom u i.1.1‖ / T ≤ Real.exp (-2*boundaryDistance T i) := by
  let d := |i.1.1.re-1/2|
  let L := Real.log T
  let w := width T
  have hp := zero_lt_one.trans hT
  have hl : 0 < L := Real.log_pos hT
  have hd : 0 ≤ d := abs_nonneg _
  have he : 0 ≤ (1/2-d-w) := sub_nonneg.mpr hz.le
  have hw0 : 0 ≤ w := hw
  have hw1 : 0 < 1-2*w := by dsimp [w]; linarith
  change |u| ≤ (2*L-0)/(1-2*w) at hu
  have hub : |u| * d ≤ L + -2*boundaryDistance T i := by
    refine (mul_le_mul_of_nonneg_right hu hd).trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hw1).mpr
    change _ ≤ (L + -2*(L*(1/2-d-w))) * _
    linarith only [mul_nonneg (mul_nonneg hl.le hw0) he]
  rw [atom_norm,div_le_iff₀ hp]
  have he' : Real.exp (-2*boundaryDistance T i) * T =
      Real.exp (L + -2*boundaryDistance T i) := by
    rw [Real.exp_add,show Real.exp L = T from Real.exp_log hp,mul_comm]
  rw [he',Real.cosh_eq]
  have habs : |u*d| = |u| * d := by rw [abs_mul,abs_of_nonneg hd]
  have hp1 := Real.exp_le_exp.mpr ((le_abs_self (u*d)).trans (habs.le.trans hub))
  have hp2 := Real.exp_le_exp.mpr ((neg_le_abs (u*d)).trans (habs.le.trans hub))
  change (Real.exp (u*d) + Real.exp (-(u*d)))/2 - 1 ≤ _
  linarith only [hp1,hp2]


/-- The compact interval uses a fixed-abscissa estimate and a strict
numerical margin. On the moving interval we use Huxley, absorbing the
logarithms with the bounded Bellotti census. -/
theorem boundary_count (hD : TaoBourgainFarDensityHypothesis)
    (hH : HuxleyDensityHypothesis) (hc : BellottiBoundedEdgeCount)
    (hv : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (47/60:ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ ((199/100) * (bellottiAbscissa T - σ)) := by
  obtain ⟨C,hC,h⟩ := weighted_compact_count_of_farDensity (σ₀:=47/60) (B:=7/8)
    hD (by norm_num) (by norm_num) le_rfl (by norm_num : (0:ℝ) < 1/3000)
  obtain ⟨B,hB,hb⟩ := huxley_floor_of_margin (s:=7/8) (c:=199/100) (k:=199/100)
    (by norm_num) (by norm_num) (by norm_num) hH hc
  have he : farWeightedExcessBudget (47/60) (7/8) ≤ -3/1000 := by
    norm_num [farWeightedExcessBudget,farWeightedExcess,farDensityCoefficient,max_le_iff]
  refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,hb,hv,eventually_ge_atTop (1:ℝ),
    width_limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/10000)]
    with T ht hbt hzero hT hw σ hσ
  have hp := zero_lt_one.trans_le hT
  by_cases hs : σ ≤ 7/8
  · unfold width at hw
    have hm : 1 + farWeightedExcessBudget (47/60) (7/8) + 1/3000 ≤
        199/100*(bellottiAbscissa T-σ)+2*(σ-1/2) := by linarith only [he,hw,hσ.1]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (2*(σ-1/2)))
    refine (ht σ ⟨hσ.1,hs⟩).trans ?_
    refine (mul_le_mul (le_max_left _ B) (Real.rpow_le_rpow_of_exponent_le hT hm)
      (Real.rpow_nonneg hp.le _) (hC.le.trans (le_max_left _ _))).trans_eq ?_
    rw [Real.rpow_add hp]; ring
  by_cases hz : bellottiAbscissa T ≤ σ
  · change rightInclusiveCount T (bellottiAbscissa T) = 0 at hzero
    exact ((rightInclusiveCount_antitone T hz).trans hzero.le).trans (by positivity)
  have hq : 199/100*(1-σ)-199/100*(1-bellottiAbscissa T) =
      199/100*(bellottiAbscissa T-σ) := by ring
  have hh := hbt σ ⟨(lt_of_not_ge hs).le,hσ.2⟩
  rw [hq,max_eq_right (by linarith : 0 ≤ 199/100*(bellottiAbscissa T-σ))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _))

/-- A radial counting hypothesis, independent of frequencies and of scales.
The coefficient 199/100 leaves a strict margin below two. -/
def OuterCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, 0 ≤ t →
    (∑ i : Copies T, if radialCoordinate i.1.1 < 13/60 ∧ boundaryDistance T i ≤ t
      then (1:ℝ) else 0) ≤ C * Real.exp (199/100*t)

theorem outer_count (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    OuterCount := by
  obtain ⟨C,hC,h⟩ := boundary_count hD hH hc hv
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),width_pos] with T ht hT hw t htp
  let b := min (13/60) (width T+t/Real.log T)
  have hl := Real.log_pos hT
  have hb : 0 ≤ b := le_min (by norm_num) (by positivity)
  have hs : 1-b ∈ Icc (47/60:ℝ) 1 :=
    ⟨by linarith only [show b ≤ 13/60 from min_le_left _ _],by linarith only [hb]⟩
  have hr : Real.log T * (199/100 * (bellottiAbscissa T-(1-b))) ≤ 199/100*t := by
    have hx := (le_div_iff₀ hl).mp (show b-width T ≤ t/Real.log T by
      linarith only [show b ≤ width T + t/Real.log T from min_le_right _ _])
    unfold width at hx
    linarith only [hx]
  calc
    _ ≤ radialCount T b := by
      rw [radialCount,realSum_eq_copies]
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · next hi =>
          have hy : radialCoordinate i.1.1 ≤ b := le_min hi.1.le (by
            have hq := (le_div_iff₀ hl).mpr (show
                (radialCoordinate i.1.1-width T)*Real.log T ≤ t by
              rw [mul_comm]; exact hi.2)
            linarith)
          simp only [if_pos hy, le_refl]
      · split <;> norm_num
    _ ≤ 2 * rightInclusiveCount T (1-b) := radialCount_le_twice_inclusive _ _
    _ ≤ 2 * (C * Real.exp (199/100*t)) := by
      refine mul_le_mul_of_nonneg_left ((ht _ hs).trans ?_) (by norm_num)
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hT)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hC.le
    _ = _ := by ring

/-- Uniform in b. A truncation at b = w + R/log T has error at most
K exp(-R/100), and b = M w gives this with R = (M-1) w log T. -/
theorem localization (hc : OuterCount) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, width T ≤ b → b < 13/60 →
      ∀ u : ℝ, |u| ≤ HorizontalHarmonicCover.cutoff T 0 →
        ‖fringe T u - edgeSum T b u‖ ≤
          K * Real.exp (-(Real.log T * (b-width T))/100) := by
  obtain ⟨C,hC,h⟩ := hc
  refine ⟨C*(2/(2-199/100)),by norm_num; positivity,?_⟩
  filter_upwards [h,width_pos,eventually_gt_atTop (1:ℝ)] with T ht hw hT b hb hb' u hu
  let s := (Finset.univ : Finset (Copies T)).filter fun i =>
    radialCoordinate i.1.1 < 13/60 ∧ b < radialCoordinate i.1.1
  let R := Real.log T * (b-width T)
  have hl := Real.log_pos hT
  have hp := zero_lt_one.trans hT
  have hR : 0 ≤ R := mul_nonneg hl.le (sub_nonneg.mpr hb)
  have hy (i : Copies T) (hi : i ∈ s) : R ≤ boundaryDistance T i :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Finset.mem_filter.mp hi).2.2.le _) hl.le
  have hcount (t : ℝ) (ht' : R ≤ t) :
      (∑ i ∈ s, if boundaryDistance T i ≤ t then (1:ℝ) else 0) ≤
        C*Real.exp (199/100*t) := by
    refine le_trans ?_ (ht t (hR.trans ht'))
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · next hh => simp only [hh.1,true_and,le_refl]
    · split <;> norm_num
  have hsum := FiniteEdgeMass.sum_exp_neg_le s (boundaryDistance T)
    (a:=2) (c:=199/100) (by norm_num) (by norm_num) hC.le hy hcount
  have heq : fringe T u - edgeSum T b u = (∑ i ∈ s, atom u i.1.1) / (T:ℂ) := by
    rw [fringe,edgeSum,← sub_div,edgeList,Finset.sum_filter,← Finset.sum_sub_distrib]
    unfold s
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : radialCoordinate i.1.1 ≤ b
    · simp [he,he.trans_lt hb',not_lt.mpr he]
    · simp [he,lt_of_not_ge he]
  rw [heq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (_root_.norm_sum_le _ _) hp.le).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun i hi => atom_endpoint i hT hw.le
    (by linarith only [hb,hb']) (hb.trans_lt (Finset.mem_filter.mp hi).2.2) hu)).trans ?_
  refine hsum.trans_eq ?_
  change _ = _ * Real.exp (-R/100)
  rw [show -(2-199/100)*R = -R/100 by ring]

/-- In particular, the tiny surplus log log T extends the band by an
unbounded additive amount beyond twice the logarithm. -/
theorem loglog_beyond_two :
    Tendsto (fun T : ℝ => HorizontalHarmonicCover.cutoff T (Real.log (Real.log T))
        - 2*Real.log T) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_loglog_le_bellottiWidth 1 one_pos,
    width_limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    width_pos,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hw hw' hL
  have hp : 0 < Real.log T := by linarith
  have hl := (div_le_iff₀ hp).mp h
  change 1 * Real.log (Real.log T) ≤ width T * Real.log T at hl
  have hn := Real.log_nonneg hL
  change Real.log (Real.log T) ≤ (2*Real.log T-Real.log (Real.log T))/(1-2*width T) -
    2*Real.log T
  rw [le_sub_iff_add_le]
  apply (le_div_iff₀ (by linarith : 0 < 1-2*width T)).mpr
  linarith only [hl,hn,mul_nonneg hw'.le hn]

end RiemannResearch.Analysis.HorizontalEdge
