import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.HarmonicCentralLimit
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# All-height endpoint transfer detects individual boundary zeros

A jump at a real height isolates exactly the occurrences at this ordinate.
After reflection they all have the same phase and nonnegative amplitudes.
This gives a necessary condition at even one prescribed positive circle scale.
For the converse we use the central limit and the outer density bound from
HorizontalTransferExceptionalDimension.md. Neither direction assumes RH.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators NNReal ENNReal

namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalEdge HorizontalTransferDensity

/-- Every fixed additional R/log T strip beyond the stated boundary is
eventually empty, including the initial part of the actual zero list. -/
def BoundaryEscape : Prop :=
  ∀ R : ℝ, 0 < R → ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ cutoff T,
    width T + R / Real.log T < radialCoordinate ρ

def jumpMass (T u : ℝ) := ∑ ρ ∈ cutoff T,
  if ρ.im = T then (Zeta23.zeroMult ρ : ℝ) * (Real.cosh (u*(ρ.re-1/2))-1) else 0

def Before (S T : ℝ) : Prop :=
  T/2 ≤ S ∧ S < T ∧ ∀ ρ ∈ cutoff T, ρ.im < T → ρ.im ≤ S

theorem exists_before {T : ℝ} (ht : 0 < T) : ∃ S, Before S T := by
  classical
  let A := insert (T/2) (((cutoff T).filter (fun ρ => ρ.im < T)).image Complex.im)
  have h : T/2 ∈ A := Finset.mem_insert_self _ _
  have hn : A.Nonempty := ⟨_,h⟩
  refine ⟨A.max' hn,Finset.le_max' _ _ h,?_,?_⟩
  · rcases Finset.mem_insert.mp (A.max'_mem hn) with he|hi
    · linarith
    obtain ⟨ρ,hρ,he⟩ := Finset.mem_image.mp hi
    rw [← he]
    exact (Finset.mem_filter.mp hρ).2
  · intro ρ hρ hlt
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hρ,hlt⟩)))

theorem jump_identity {S T : ℝ} (hb : Before S T) (u : ℝ) :
    coshCorrection T u - coshCorrection S u = phase u T * (jumpMass T u : ℂ) := by
  classical
  have hs : cutoff S = (cutoff T).filter (fun ρ => ρ.im ≠ T) := by
    ext ρ
    rw [Finset.mem_filter]
    constructor
    · intro hρ
      obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hρ
      exact ⟨mem_cutoff.mpr ⟨h,hp,hu.trans hb.2.1.le⟩,(hu.trans_lt hb.2.1).ne⟩
    · rintro ⟨hρ,hne⟩
      obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hρ
      exact mem_cutoff.mpr ⟨h,hp,hb.2.2 ρ hρ (lt_of_le_of_ne hu hne)⟩
  unfold coshCorrection ActualZeroOrdinate.sum jumpMass
  rw [hs,Finset.sum_filter,← Finset.sum_sub_distrib,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hx : ρ.im = T
  · rw [if_neg (not_not.mpr hx),if_pos hx]
    dsimp only
    rw [hx]
    push_cast
    ring
  · rw [if_pos hx,if_neg hx]
    simp

theorem jump_atom {S T : ℝ} (hb : Before S T) {ρ : ℂ} (hρ : ρ ∈ cutoff T)
    (hγ : ρ.im = T) (u : ℝ) :
    Real.cosh (u * |ρ.re-1/2|) - 1 ≤ ‖coshCorrection T u - coshCorrection S u‖ := by
  have hn (w : ℂ) := sub_nonneg.mpr (Real.one_le_cosh (u*(w.re-1/2)))
  have hs : Real.cosh (u * |ρ.re-1/2|) - 1 ≤ jumpMass T u := by
    unfold jumpMass
    refine le_trans ?_ (Finset.single_le_sum (a:=ρ) ?_ hρ)
    · rw [if_pos hγ]
      have he : Real.cosh (u * |ρ.re-1/2|) = Real.cosh (u*(ρ.re-1/2)) := by
        rw [← Real.cosh_abs (u*(ρ.re-1/2)),← Real.cosh_abs (u * |ρ.re-1/2|),
          abs_mul,abs_abs,abs_mul]
      rw [he]
      exact le_mul_of_one_le_left (hn ρ)
        (by exact_mod_cast (show 1 ≤ Zeta23.zeroMult ρ from multiplicity_pos hρ))
    · intro w _
      split
      · exact mul_nonneg (Nat.cast_nonneg _) (hn w)
      · exact le_rfl
  rw [jump_identity hb,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact hs.trans (le_abs_self _)

theorem correction_norm {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ‖correction T u‖ = ‖coshCorrection T u‖ / T := by
  rw [correction,exact_signed_correction,sub_sub_cancel,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hT]

private theorem last_harmonic {α w S T : ℝ} (ha : 0 < α) (hs : 1 ≤ S) (hst : S ≤ T)
    (hw : 0 < w) (hw' : w < 1 / 4) :
    ∃ k : ℤ, 0 ≤ freq α k ∧ freq α k ≤ 4*Real.log T ∧
      freq α k*(1/2-w) ≤ Real.log S ∧
      Real.log S ≤ (freq α k + 2*Real.pi*α)*(1/2-w) := by
  let p := 2*Real.pi*α
  have hp : 0 < p := by unfold p; positivity
  have hd : 0 < 1/2-w := by linarith
  let n := ⌊Real.log S/(p*(1/2-w))⌋₊
  have he : freq α (n:ℤ) = (n:ℝ)*p := by
    unfold freq p
    push_cast
    ring
  have hl : (n:ℝ)*p*(1/2-w) ≤ Real.log S := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp
      (Nat.floor_le (div_nonneg (Real.log_nonneg hs) (by positivity)))
  have hu : Real.log S < ((n:ℝ)+1)*(p*(1/2-w)) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨n,?_⟩
  rw [he]
  refine ⟨by positivity,?_,hl,?_⟩
  · have h := Real.log_le_log (zero_lt_one.trans_le hs) hst
    linarith only [hl,h,mul_le_mul_of_nonneg_left
      (show 1/4 ≤ 1/2-w by linarith) (show 0 ≤ (n:ℝ)*p by positivity)]
  · change Real.log S ≤ ((n:ℝ)*p+p)*(1/2-w)
    linarith only [hu]

private theorem same_mode {T S Y u : ℝ}
    (hy : Real.exp (Real.exp 1) ≤ Y) (hsy : S ≤ Y) (hyt : Y ≤ T)
    (hw : width Y < 1 / 4) (hu : 0 ≤ u) (hs : 0 < S)
    (h : u * (1 / 2 - width T) ≤ Real.log S) :
    |u| ≤ HorizontalHarmonicCover.cutoff Y 0 := by
  have hw' : width T ≤ width Y := sub_le_sub_left
    (bellottiAbscissa_mono hy (hy.trans hyt) hyt) 1
  have hd : 0 < 1-2*width Y := by linarith
  rw [abs_of_nonneg hu]
  apply (le_div_iff₀ hd).mpr
  linarith only [mul_le_mul_of_nonneg_left hw' hu,h,Real.log_le_log hs hsy]

private theorem large_atom {S T Y u p R y : ℝ}
    (hs : 0 < S) (hsY : Y / 2 ≤ S) (ht : 1 < T)
    (hw : 0 < width T) (hp : 0 < p) (hR : 0 < R)
    (hu : 0 ≤ u) (hu' : u ≤ 4 * Real.log T)
    (hs' : Real.log S ≤ (u + p) * (1 / 2 - width T))
    (hy : y ≤ width T + R / Real.log T) :
    Y * Real.exp (-p/2-4*R) / 4 - 1 ≤ Real.cosh (u*(1/2-y))-1 := by
  have hl := Real.log_pos ht
  have ht' : (y-width T)*Real.log T ≤ R :=
    (le_div_iff₀ hl).mp (by linarith only [hy])
  have hh : u*(y-width T) ≤ 4*R := by
    rcases le_total y (width T) with he|he
    · exact (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr he)).trans (by positivity)
    · linarith only [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr he),ht']
  have h : Real.log S+(-p/2-4*R) ≤ u*(1/2-y) := by
    linarith only [hh,hs',mul_nonneg hp.le hw.le]
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log hs] at h'
  rw [Real.cosh_eq]
  linarith only [mul_le_mul_of_nonneg_right hsY (Real.exp_pos (-p/2-4*R)).le,
    h',Real.exp_pos (-(u*(1/2-y)))]

/-- A single prescribed scale seeing the unshortened band at every real
height already forces the logarithmic boundary distances to escape.
This implication does not use any density or zero-free hypothesis. -/
theorem escape_of_one_scale {α : ℝ} (ha : 0 < α)
    (h : InBand α (fun _ => 0) correction) : BoundaryEscape := by
  intro R hR
  let p := 2*Real.pi*α
  have hp : 0 < p := by unfold p; positivity
  let ε := Real.exp (-p/2-4*R)/16
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h ε he)
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/4))
  let H := max (max A B) (max (Real.exp (Real.exp 1)) (max 1 (1/ε)))
  have h1 : 1 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM : Real.exp (Real.exp 1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have ha' : A ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hb' : B ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have he' : 1/ε ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht : Tendsto (fun T => width T + R / Real.log T) atTop (𝓝 0) := by
    simpa only [add_zero] using width_limit.add
      ((tendsto_const_nhds (x:=R)).div_atTop Real.tendsto_log_atTop)
  have small : ∀ᶠ T : ℝ in atTop, ∀ ρ : {z // z ∈ cutoff (2*H)},
      width T + R / Real.log T < radialCoordinate ρ.1 :=
    eventually_all.mpr fun ρ => ht.eventually_lt_const
      (sub_pos.mpr (displacement_lt_half ρ.2))
  filter_upwards [small,width_pos,eventually_gt_atTop (1:ℝ)] with T hsmall hw hT ρ hρ
  obtain ⟨hz,hγ,hγT⟩ := mem_cutoff.mp hρ
  by_cases low : ρ.im ≤ 2*H
  · exact hsmall ⟨ρ,mem_cutoff.mpr ⟨hz,hγ,low⟩⟩
  by_contra! hbad
  obtain ⟨S,hs⟩ := exists_before hγ
  have hHS : H ≤ S := by linarith only [hs.1,low]
  have hsγ := hs.2.1.le
  have hHγ := hHS.trans hsγ
  have hs0 := zero_lt_one.trans_le (h1.trans hHS)
  obtain ⟨k,hk,hk',hlo,hhi⟩ := last_harmonic ha (h1.trans hHS) (hsγ.trans hγT)
    hw (hB T (hb'.trans (hHγ.trans hγT)))
  let u := freq α k
  have hS := hA S (ha'.trans hHS) k
    (same_mode (hM.trans hHS) le_rfl (hsγ.trans hγT) (hB S (hb'.trans hHS)) hk hs0 hlo)
  have hY := hA ρ.im (ha'.trans hHγ) k
    (same_mode (hM.trans hHγ) hsγ hγT (hB ρ.im (hb'.trans hHγ)) hk hs0 hlo)
  rw [correction_norm hs0,div_lt_iff₀ hs0] at hS
  rw [correction_norm hγ,div_lt_iff₀ hγ] at hY
  have hu := large_atom hs0 hs.1 hT hw hp hR hk hk' hhi hbad
  rw [radialCoordinate,sub_sub_cancel] at hu
  have hj := jump_atom hs (ρ:=ρ) (mem_cutoff.mpr ⟨hz,hγ,le_rfl⟩) rfl u
  have hh := (hu.trans hj).trans (norm_sub_le _ _)
  have hε := (div_le_iff₀ he).mp (he'.trans hHγ)
  have hc : ρ.im * Real.exp (-p/2-4*R)/4 = 4*(ε*ρ.im) := by unfold ε; ring
  rw [hc] at hh
  dsimp only [u] at hh
  linarith only [hh,hS,hY,hε,mul_le_mul_of_nonneg_left hsγ he.le]

theorem endpoint_of_escape {α : ℝ} (ha : CoreLimit α) (ho : OuterCount)
    (h : BoundaryEscape) : InBand α (fun _ => 0) correction := by
  obtain ⟨K,hK,hk⟩ := localization ho
  intro ε hε
  have hlim : Tendsto (fun R : ℝ => K * Real.exp (-R/100)) atTop (𝓝 0) := by
    have hz := tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<100))
    simpa only [Function.comp_def,neg_div,mul_zero,id_eq] using
      (Real.tendsto_exp_atBot.comp hz).const_mul K
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually_lt_const (show 0 < ε/2 by linarith))).exists
  let b := fun T => width T + R / Real.log T
  have hb : Tendsto b atTop (𝓝 0) := by
    unfold b
    simpa only [add_zero] using width_limit.add
      ((tendsto_const_nhds (x:=R)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [ha (ε/2) (by linarith),hk,h R hR,eventually_gt_atTop (1:ℝ),
    hb.eventually_lt_const (show (0:ℝ) < 13/60 by norm_num)]
    with T ht hkt hzero hT hbt k hu
  have hl := Real.log_pos hT
  have he : edgeList T (b T) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (hzero i.1.1 i.1.2).not_ge (Finset.mem_filter.mp hi).2
  have hx := hkt (b T) (le_add_of_nonneg_right (div_nonneg hR.le hl.le)) hbt _ hu
  have hR' : Real.log T * (b T-width T) = R := by
    rw [show b T = width T + R / Real.log T from rfl,add_sub_cancel_left,mul_div_cancel₀ _ hl.ne']
  rw [edgeSum,he,Finset.sum_empty,zero_div,sub_zero,hR'] at hx
  rw [split_correction]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (ht k hu) (hx.trans_lt hsmall)).trans_eq (by ring))

/-- The exact endpoint depends on an arithmetic condition independent
of the scale. Necessity applies even to a scale in the exceptional set. -/
theorem endpoint_iff_escape {α : ℝ} (hα : 0 < α) (ha : CoreLimit α) (ho : OuterCount) :
    InBand α (fun _ => 0) correction ↔ BoundaryEscape :=
  ⟨escape_of_one_scale hα,endpoint_of_escape ha ho⟩

theorem endpoint_dichotomy (hC : CentralFixedAbscissaDensity)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovNonvanishing) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((32447/56947:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E →
        (InBand α (fun _ => 0) correction ↔ BoundaryEscape) := by
  obtain ⟨E,he,hd,h⟩ := central_exceptional (HorizontalBlocks.sharp_saving hC)
  exact ⟨E,he,hd,fun α ha hx => endpoint_iff_escape ha (h α ha hx)
    (outer_count hD hH hc (bellotti_count_of_nonvanishing hv))⟩

/-- The same exceptional set works for the diverging margin, both individual
sums and the equivalence at the unshortened endpoint. A single successful
endpoint scale, even an exceptional one, suffices for all the regular scales. -/
theorem common_harmonic_set (hC : CentralFixedAbscissaDensity)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovNonvanishing) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((32447/56947:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E →
        HarmonicTransfer α ∧ NonzeroBand α (fun _ => 0) ordinate ∧
        (∀ g : ℝ → ℝ, Tendsto g atTop atTop → NonzeroBand α g landau) ∧
        NonzeroBand α (fun _ => 0) (fun T u => landau T u - edgeSum T (thin T) u) ∧
        (InBand α (fun _ => 0) correction ↔ BoundaryEscape) ∧
        ((∃ β : ℝ, 0 < β ∧ InBand β (fun _ => 0) correction) →
          InBand α (fun _ => 0) correction) := by
  obtain ⟨A,ha,hd,h⟩ := all_circle_harmonics hC hD hH hc hv
  obtain ⟨B,hb,hz,hp⟩ := endpoint_dichotomy hC hD hH hc hv
  refine ⟨A ∪ B,union_subset ha hb,by rw [dimH_union]; exact max_le hd hz,?_⟩
  intro α hα hx
  obtain ⟨hm,ho,hl,he⟩ := h α hα (fun h' => hx (Or.inl h'))
  have hi := hp α hα (fun h' => hx (Or.inr h'))
  refine ⟨hm,ho,hl,he,hi,?_⟩
  rintro ⟨β,hβ,ht⟩
  exact hi.mpr (escape_of_one_scale hβ ht)

#print axioms common_harmonic_set
#print axioms escape_of_one_scale
#print axioms endpoint_dichotomy

end RiemannResearch.Analysis.HorizontalCircle
