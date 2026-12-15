import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Tactic

/-! # Control of both boundary terms of the exact covariance

For a compact test, an anchor loses background only near one of the two
ends. The number of such occurrences is negligible. No separation of the
ordinates is used. The overlap integral keeps its first absolute moment.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open ActualZeroOrdinate DyadicPrimeGapZeroMode TentSpectralPairing TentFourierIntegral

def edges (T : ℝ) :=
  (Finset.Ico (Ncount 0 T) (Ncount 0 (T+1))) ∪
    (Finset.Ico (Ncount 0 (2*T-1)) (Ncount 0 (2*T)))

theorem edges_negligible :
    Tendsto (fun T : ℝ => ((edges T).card:ℝ) / countD T) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := local_zero_count
  have hc : 0 < C := by linarith
  refine squeeze_zero' (eventually_geometry.mono fun T h' =>
    div_nonneg (Nat.cast_nonneg _) (h'.1.le.trans h'.2.2.1)) ?_
    (scale_atTop.const_div_atTop (12*C))
  filter_upwards [eventually_geometry,eventually_ge_atTop (4:ℝ)] with T hg ht
  have ht0 := hg.1
  have hs := hg.2.1
  have hd := ht0.trans_le hg.2.2.1
  have h1 := Ncount_add (a:=0) (b:=T) (c:=T+1) ht0.le (by linarith)
  have h2 := Ncount_add (a:=0) (b:=2*T-1) (c:=2*T) (by linarith) (by linarith)
  have hm : (edges T).card ≤ Ncount T (T+1) + Ncount (2*T-1) (2*T) := by
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Ico,Nat.card_Ico]
    omega
  have hx := h T
  have hy := h (2*T-1)
  rw [show 2*T-1+1=2*T by ring,abs_of_pos (by linarith : 0 < 2*T-1)] at hy
  rw [abs_of_pos ht0] at hx
  have he : ((edges T).card:ℝ) ≤ 6*C*T := by
    have hh : ((edges T).card:ℝ) ≤ (Ncount T (T+1):ℝ) + (Ncount (2*T-1) (2*T):ℝ) :=
      by exact_mod_cast hm
    linarith only [hh,hx,hy,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0 < T+3)) hc.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0 < 2*T-1+3)) hc.le,
      mul_le_mul_of_nonneg_left ht hc.le]
  apply (div_le_div_iff₀ hd hs).mpr
  linarith only [mul_le_mul_of_nonneg_right he hs.le,
    mul_le_mul_of_nonneg_left hg.2.2.2.1 hc.le]

theorem row_interior (R : ℝ) {f : ℝ → ℝ} (hf : ∀ u, R ≤ |u| → f u = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ ranks T, i ∉ edges T →
      row (U T) (U (2*T)) f (position T i) = ∫ u, f u := by
  filter_upwards [eventually_geometry,eventually_ge_atTop (2:ℝ),
    scale_atTop.eventually (eventually_ge_atTop (2*R))] with T hg ht hs
  change 2*R ≤ scale T at hs
  intro i hi hne
  have ht0 := hg.1
  have hp := hg.2.1
  have hh := hg.2.2.2.2
  have hy := height_bounds ht0.le hi
  have hi0 := (mem_ranks_iff ht0.le).mp hi
  have hin := Finset.mem_Ico.mp hi
  have hlo : T+1 < height T i := by
    by_contra! hu
    have h' := (cutoffOrdinate_le_iff_lt_Ncount (b:=T+1) hi0.1).mp hu
    rw [min_eq_right (by linarith)] at h'
    exact hne (Finset.mem_union.mpr (.inl (Finset.mem_Ico.mpr ⟨hin.1,h'⟩)))
  have hhi : height T i ≤ 2*T-1 := by
    apply (cutoffOrdinate_le_iff_lt_Ncount (b:=2*T-1) hi0.1).mpr
    rw [min_eq_right (by linarith)]
    by_contra! hl
    exact hne (Finset.mem_union.mpr (.inr (Finset.mem_Ico.mpr ⟨hl,hin.2⟩)))
  have hx := hh T ⟨le_rfl,by linarith⟩ _ hy hy.1
  have hz := hh _ hy (2*T) ⟨by linarith,le_rfl⟩ hy.2
  have ha : U T + R ≤ position T i := by unfold position; nlinarith
  have hb : position T i + R ≤ U (2*T) := by unfold position; nlinarith
  have hab : U T ≤ U (2*T) := by nlinarith [hy.1,hy.2]
  rw [row_shift hab]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  apply hf
  by_contra! h
  exact hu ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩


theorem row_sum_tendsto {R : ℝ} {f : ℝ → ℝ} (hf : Integrable f)
    (hR : ∀ u, R ≤ |u| → f u = 0) :
    Tendsto (fun T : ℝ =>
      (∑ i ∈ ranks T, row (U T) (U (2*T)) f (position T i)) / countD T)
      atTop (𝓝 (∫ u, f u)) := by
  let M := ∫ u, ‖f u‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have ht := edges_negligible.mul_const (2*M)
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_geometry,row_interior R hR] with T hg hi
  have hd := hg.1.trans_le hg.2.2.1
  let g := fun i => row (U T) (U (2*T)) f (position T i)
  have hx (i : ℕ) : ‖g i‖ ≤ M := by
    have hab : U T ≤ U (2*T) := by
      have hp := hg.1
      have ha := hg.2.2.2.2 T ⟨le_rfl,by linarith⟩ (2*T) ⟨by linarith,le_rfl⟩ (by linarith)
      nlinarith [hg.2.1]
    unfold g
    rw [row_shift hab]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _))
  have hb : ‖(∑ i ∈ ranks T, g i) - (∫ u, f u) * countD T‖ ≤
      ((edges T).card:ℝ) * (2*M) := by
    rw [show (∫ u, f u) * countD T = ∑ _i ∈ ranks T, ∫ u, f u by
      simp [countD,mul_comm],← Finset.sum_sub_distrib]
    refine (_root_.norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ ranks T, if i ∈ edges T then 2*M else 0 := by
        apply Finset.sum_le_sum
        intro i his
        split_ifs with he
        · exact (norm_sub_le _ _).trans ((add_le_add (hx i)
            (show ‖∫ u, f u‖ ≤ M from norm_integral_le_integral_norm f)).trans
            (by linarith))
        · simp [g,hi i his he]
      _ ≤ _ := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card fun i his => (Finset.mem_filter.mp his).2))
          (by positivity)
  change ‖(∑ i ∈ ranks T, g i) / countD T - (∫ u, f u)‖ ≤ _
  rw [show (∑ i ∈ ranks T, g i) / countD T - (∫ u, f u) =
      ((∑ i ∈ ranks T, g i) - (∫ u, f u) * countD T) / countD T by field_simp,
    norm_div,Real.norm_of_nonneg hd.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hb hd.le

theorem overlap_tendsto {R : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f)
    (hR : ∀ u, R ≤ |u| → f u = 0) :
    Tendsto (fun T => (∫ u, tent (lengthU T) u * f u) / countD T)
      atTop (𝓝 (∫ u, f u)) := by
  have hm : Integrable (fun u => |u| * f u) := by
    refine (hf.norm.const_mul |R|).mono'
      ((continuous_id.abs.mul hc).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    by_cases h : R ≤ |u|
    · simp [hR u h]
    rw [norm_mul,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right ((le_of_not_ge h).trans (le_abs_self _)) (norm_nonneg _)
  have ht := (lengthU_ratio.mul_const (∫ u, f u)).sub
    (countD_atTop.const_div_atTop (∫ u, |u| * f u))
  rw [one_mul,sub_zero] at ht
  apply ht.congr'
  filter_upwards [lengthU_atTop.eventually (eventually_ge_atTop R)] with T hl
  have he (u : ℝ) : tent (lengthU T) u * f u = lengthU T * f u - |u| * f u := by
    by_cases h : R ≤ |u|
    · simp [hR u h]
    rw [tent,max_eq_left (sub_nonneg.mpr ((le_of_not_ge h).trans hl))]
    ring
  simp_rw [he]
  rw [integral_sub (hf.const_mul _) hm,integral_const_mul]
  ring

theorem covariance_sub_factorial_tendsto {R : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Integrable f) (he : ∀ x, f (-x) = f x) (hR : ∀ u, R ≤ |u| → f u = 0) :
    Tendsto (fun T => covariance T f - factorial T f) atTop (𝓝 (f 0 - ∫ u, f u)) := by
  have ht := ((tendsto_const_nhds (x:=f 0)).sub
    ((row_sum_tendsto hf hR).const_mul 2)).add (overlap_tendsto hc hf hR)
  rw [show f 0 - 2 * (∫ u, f u) + (∫ u, f u) = f 0 - ∫ u, f u by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_geometry,lengthU_atTop.eventually (eventually_ge_atTop 0)]
    with T hg hl
  have hd := (hg.1.trans_le hg.2.2.1).ne'
  rw [covariance_exact (sub_nonneg.mp hl) hc hf he,factorial]
  field_simp
  ring

end RiemannResearch.Analysis.ExactDyadicUnfolding
