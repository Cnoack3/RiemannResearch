import RiemannResearch.Analysis.HarmonicCentralLimit
import RiemannResearch.Analysis.HarmonicEdgeList
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-!
# Simultaneous harmonic transfer with the signed endpoint list

See RiemannResearch/RH/HorizontalTransferExceptionalDimension.md. The
only hypotheses of the sharp result are zero counts or nonvanishing.
The central result with dimension 731/1095 uses the repository's
unconditional Ingham count. No maximal or block mean square is assumed.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal NNReal
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalGram HorizontalEdge HorizontalBlocks
open HorizontalTransferDensity
open HorizontalHarmonicCover (signedError)

def correction (T u : ℝ) := (landauSum T u - ordinateSum T u) / (T:ℂ)
def core (T u : ℝ) := weightedCoshCorrection T u (goodWeight (17/60))

/-- The split is exact before taking absolute values. -/
theorem split_correction (T u : ℝ) :
    correction T u = core T u / (T:ℂ) + fringe T u := by
  rw [correction,exact_signed_correction,sub_sub_cancel,fringe,← add_div]
  congr 1
  unfold core coshCorrection weightedCoshCorrection
  rw [sum_eq_copies,sum_eq_copies,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : |i.1.1.re - 1/2| ≤ 17/60
  · have hh : ¬radialCoordinate i.1.1 < 13/60 := by
      unfold radialCoordinate; linarith only [h]
    simp only [goodWeight,if_pos h,if_neg hh,one_mul,add_zero]
  · have hh : radialCoordinate i.1.1 < 13/60 := by
      unfold radialCoordinate; linarith only [h]
    simp only [goodWeight,atom,if_neg h,if_pos hh,zero_mul,zero_add]

theorem core_neg (T u : ℝ) : core T (-u) = star (core T u) := by
  unfold core weightedCoshCorrection
  rw [sum_eq_copies,sum_eq_copies,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase_neg,neg_mul,Real.cosh_neg]
  unfold goodWeight
  have hs (x : ℝ) : star (x : ℂ) = (x:ℂ) := Complex.conj_ofReal _
  split <;> simp only [star_mul,star_sub,hs,star_one,star_zero] <;> ring

theorem core_central (T u : ℝ) :
    core T u = central (13/60) T tilted u - central (13/60) T projected u := by
  have h := good_exact_signed_correction T u (17/60)
  have heq : weightedCoshCorrection T u (goodWeight (17/60)) =
      weightedLandauSum T u (goodWeight (17/60)) - weightedOrdinateSum T u (goodWeight (17/60)) := by
    rw [h,sub_sub_cancel]
  rw [core,heq,central,central]
  congr 1
  · unfold weightedLandauSum
    congr 1
    funext ρ
    have he : 13/60 ≤ radialCoordinate ρ ↔ |ρ.re - 1/2| ≤ 17/60 := by
      unfold radialCoordinate; constructor <;> intro h' <;> linarith only [h']
    simp only [he,goodWeight,wave,tilted,mul_comm (ρ-1/2)]
    split <;> simp
  · unfold weightedOrdinateSum
    congr 1
    funext ρ
    have he : 13/60 ≤ radialCoordinate ρ ↔ |ρ.re - 1/2| ≤ 17/60 := by
      unfold radialCoordinate; constructor <;> intro h' <;> linarith only [h']
    have hp : wave (projected ρ) u = phase u ρ.im := by
      rw [wave,projected,phase,Complex.ofReal_mul]
      congr 1; ring
    simp only [he,goodWeight,hp]
    split <;> simp

def freq (α : ℝ) (k : ℤ) := 2*Real.pi*(k:ℝ)*α

def CoreLimit (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
    |freq α k| ≤ HorizontalHarmonicCover.cutoff T 0 →
      ‖core T (freq α k) / (T:ℂ)‖ < ε

theorem central_exceptional {D : ℝ≥0} (H : DiagonalSaving (13/60) tilted D) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ D ∧
      ∀ α : ℝ, 0 < α → α ∉ E → CoreLimit α := by
  have ha : Admissible tilted := by constructor <;> intro ρ <;> simp [tilted]
  have hb : Admissible projected := by constructor <;> intro ρ <;> simp [projected]
  obtain ⟨A,hA,hd,h⟩ := central_limit H ha
  obtain ⟨B,hB,hd',h'⟩ := central_limit (projected_saving (13/60)) hb
  refine ⟨A ∪ B,union_subset hA hB,by rw [dimH_union]; exact max_le hd (hd'.trans (by simp)),?_⟩
  intro α hα hx ε hε
  filter_upwards [h α hα (fun ha' => hx (Or.inl ha')) (ε/2) (by linarith),
    h' α hα (fun hb' => hx (Or.inr hb')) (ε/2) (by linarith),
    eventually_gt_atTop (0:ℝ)] with T h₁ h₂ hT k hk
  by_cases hzero : k = 0
  · subst k
    simpa [freq,core,weightedCoshCorrection,ActualZeroOrdinate.sum] using hε
  let u := freq α k
  have he : ‖core T u‖ = ‖core T |u|‖ := by
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,core_neg,norm_star]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,he,core_central]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hT.le).trans_lt ?_
  rw [add_div]
  exact (add_lt_add (h₁ k hzero hk) (h₂ k hzero hk)).trans_eq (by ring)

/-- Uniform vanishing is quantified over all real heights and all integer
harmonics simultaneously. The zero mode is included. -/
def InBand (α : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
    |freq α k| ≤ HorizontalHarmonicCover.cutoff T (g T) → ‖F T (freq α k)‖ < ε

def residual (b : ℝ → ℝ) (T u : ℝ) := correction T u - edgeSum T (b T) u

theorem localized_limit {α : ℝ} (ha : CoreLimit α) (ho : OuterCount)
    {b : ℝ → ℝ} (hb : ∀ᶠ T : ℝ in atTop, width T ≤ b T ∧ b T < 13 / 60)
    (hR : Tendsto (fun T => Real.log T * (b T - width T)) atTop atTop) :
    InBand α (fun _ => 0) (residual b) := by
  obtain ⟨C,hC,h⟩ := localization ho
  have ht : Tendsto (fun T => C * Real.exp (-(Real.log T * (b T - width T))/100))
      atTop (𝓝 0) := by
    have hx := tendsto_neg_atTop_atBot.comp (hR.atTop_div_const (by norm_num : (0:ℝ)<100))
    simpa only [Function.comp_def,neg_div,mul_zero] using
      (Real.tendsto_exp_atBot.comp hx).const_mul C
  intro ε hε
  filter_upwards [ha (ε/2) (by linarith),hb,h,
    ht.eventually_lt_const (by linarith : 0 < ε/2)] with T hcore hbt he hs k hk
  rw [residual,split_correction,add_sub_assoc]
  refine (norm_add_le _ _).trans_lt ?_
  exact (add_lt_add (hcore k hk) ((he _ hbt.1 hbt.2 _ hk).trans_lt hs)).trans_eq (by ring)

/-- Any fixed multiple greater than one works, including 64. -/
theorem multiple_limit {α M : ℝ} (ha : CoreLimit α) (ho : OuterCount) (hm : 1 < M) :
    InBand α (fun _ => 0) (residual (fun T => M*width T)) := by
  apply localized_limit ha ho
  · have hlim : Tendsto (fun T => M*width T) atTop (𝓝 0) := by
      simpa only [mul_zero] using width_limit.const_mul M
    filter_upwards [width_pos,hlim.eventually_lt_const (by norm_num : (0:ℝ)<13/60)]
      with T hw ht
    exact ⟨le_mul_of_one_le_left hw.le hm.le,ht⟩
  · convert width_log.const_mul_atTop (sub_pos.mpr hm) using 1
    funext T; ring

/-- The thinner list keeps the same result. The permitted extra width is
at most log log T / log T and its logarithmic distance diverges. -/
def thin (T : ℝ) := width T + Real.log (Real.log T)/Real.log T

theorem thin_width {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, width T ≤ thin T ∧ thin T ≤ (1+η)*width T := by
  filter_upwards [eventually_loglog_le_bellottiWidth (1/η) (by positivity),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hT
  have hp : 0 < Real.log T := by linarith
  have hl := Real.log_nonneg hT
  refine ⟨le_add_of_nonneg_right (div_nonneg hl hp.le),?_⟩
  rw [thin,add_mul,one_mul]
  have hh := mul_le_mul_of_nonneg_left h hη.le
  rw [← mul_div_assoc,← mul_assoc,mul_one_div_cancel hη.ne',one_mul] at hh
  exact add_le_add le_rfl hh

theorem thin_limit {α : ℝ} (ha : CoreLimit α) (ho : OuterCount) :
    InBand α (fun _ => 0) (residual thin) := by
  apply localized_limit ha ho
  · filter_upwards [thin_width one_pos,width_limit.eventually_lt_const
      (by norm_num : (0:ℝ)<1/10)] with T ht hw
    exact ⟨ht.1,by linarith only [ht.2,hw]⟩
  · apply (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    simp [thin,mul_div_cancel₀ _ (Real.log_pos ht).ne']

theorem bounded_thin (hc : BellottiBoundedEdgeCount) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ((edgeList T (thin T)).card:ℝ) ≤ K := by
  obtain ⟨K,hK,h⟩ := bounded_list hc (by norm_num : (0:ℝ) < 1+1)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,thin_width one_pos] with T ht hw
  refine le_trans ?_ ht
  have hs : edgeList T (thin T) ⊆ edgeList T ((1+1)*width T) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hw.2⟩
  exact_mod_cast Finset.card_le_card hs

theorem moving_limit {α : ℝ} (ha : CoreLimit α) (ho : OuterCount)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) : InBand α g correction := by
  obtain ⟨K,hK,h⟩ := bounded_thin hc
  have he : Tendsto (fun T => K * Real.exp (-(g T)/2)) atTop (𝓝 0) := by
    have hz := tendsto_neg_atTop_atBot.comp (hg.atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa only [Function.comp_def,neg_div,mul_zero] using
      (Real.tendsto_exp_atBot.comp hz).const_mul K
  intro ε hε
  filter_upwards [thin_limit ha ho (ε/2) (by linarith),h,hg.eventually_ge_atTop 0,
    width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/2),outside_boundary hv,
    eventually_gt_atTop (0:ℝ),he.eventually_lt_const (by linarith : 0 < ε/2)]
    with T hr ht hgT hw hz hp hs k hk
  have hden : 0 < 1-2*(1-bellottiAbscissa T) := by unfold width at hw; linarith
  have hfull : |freq α k| ≤ HorizontalHarmonicCover.cutoff T 0 :=
    hk.trans (div_le_div_of_nonneg_right (by linarith only [hgT]) hden.le)
  have hid : correction T (freq α k) = residual thin T (freq α k) +
      edgeSum T (thin T) (freq α k) := (sub_add_cancel _ _).symm
  rw [hid]
  refine (norm_add_le _ _).trans_lt ?_
  have hsmall := (edge_surplus (b:=thin T) hp hw hz hk).trans
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  exact (add_lt_add (hr k hfull) (hsmall.trans_lt hs)).trans_eq (by ring)

/-- At the unshortened endpoint the finite signed sum is the *only*
remaining obstruction, in both directions. -/
theorem endpoint_iff {α : ℝ} (ha : CoreLimit α) (ho : OuterCount) :
    InBand α (fun _ => 0) correction ↔
      InBand α (fun _ => 0) (fun T => edgeSum T (thin T)) := by
  constructor
  · intro h ε hε
    filter_upwards [thin_limit ha ho (ε/2) (by linarith),
      h (ε/2) (by linarith)] with T hr ht k hk
    have he : edgeSum T (thin T) (freq α k) =
        correction T (freq α k) - residual thin T (freq α k) := by
      rw [residual,sub_sub_cancel]
    rw [he]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add (ht k hk) (hr k hk)).trans_eq (by ring))
  · intro h ε hε
    filter_upwards [thin_limit ha ho (ε/2) (by linarith),
      h (ε/2) (by linarith)] with T hr ht k hk
    have he : correction T (freq α k) = residual thin T (freq α k) +
        edgeSum T (thin T) (freq α k) := (sub_add_cancel _ _).symm
    rw [he]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hr k hk) (ht k hk)).trans_eq (by ring))

/-- Simultaneous conclusions at a single positive scale. -/
structure HarmonicTransfer (α : ℝ) : Prop where
  moving : ∀ g : ℝ → ℝ, Tendsto g atTop atTop → InBand α g correction
  exact : ∀ M : ℝ, 1 < M → InBand α (fun _ => 0) (residual (fun T => M*width T))
  narrow : InBand α (fun _ => 0) (residual thin)
  criterion : InBand α (fun _ => 0) correction ↔
    InBand α (fun _ => 0) (fun T => edgeSum T (thin T))

theorem of_counts {D : ℝ≥0} (H : DiagonalSaving (13/60) tilted D) (ho : OuterCount)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ D ∧
      ∀ α : ℝ, 0 < α → α ∉ E → HarmonicTransfer α := by
  obtain ⟨E,he,hd,h⟩ := central_exceptional H
  refine ⟨E,he,hd,?_⟩
  intro α hα hx
  have ha := h α hα hx
  exact ⟨moving_limit ha ho hc hv,fun _ hm => multiple_limit ha ho hm,
    thin_limit ha ho,endpoint_iff ha ho⟩

/-- Sharp Hausdorff dimension bound from the stated density inputs.
The exceptional set is independent of the surplus, the cutoff height
and the choice of the fixed multiple at the edge. -/
theorem sharp_harmonic_transfer (hC : CentralFixedAbscissaDensity)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovNonvanishing) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((32447/56947:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E → HarmonicTransfer α :=
  of_counts (sharp_saving hC) (outer_count hD hH hc (bellotti_count_of_nonvanishing hv))
    hc (bellotti_count_of_nonvanishing hv)

/-- The central part on its own has no outside arithmetic input at this
weaker dimension. The off-centre range has deliberately been excluded. -/
theorem ingham_central_transfer :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((731/1095:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E → CoreLimit α :=
  central_exceptional ingham_saving

theorem HarmonicTransfer.beyond (α : ℝ) (h : HarmonicTransfer α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
      |2*Real.pi*(k:ℝ)*α| ≤ HorizontalHarmonicCover.cutoff T (Real.log (Real.log T)) →
        signedError T (2*Real.pi*(k:ℝ)*α) < ε :=
  h.moving _ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

#print axioms sharp_harmonic_transfer
#print axioms ingham_central_transfer
#print axioms endpoint_iff

end RiemannResearch.Analysis.HorizontalCircle
