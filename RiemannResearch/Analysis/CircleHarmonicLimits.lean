import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.HarmonicCentralLimit
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-!
# Ordinate and Landau sums on the same circle harmonics

The zero-dimensional exceptional set for the projected phase needs no
density assumption. The two sums have the same signed endpoint obstruction
as in HorizontalTransferExceptionalDimension.md, once the ordinary phase
has been removed. The zero mode must be excluded for the individual sums.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal NNReal
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalGram HorizontalEdge HorizontalBlocks
open HorizontalTransferDensity
open HorizontalHarmonicCover (signedError)

def NonzeroBand (α : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
    |freq α k| ≤ HorizontalHarmonicCover.cutoff T (g T) → ‖F T (freq α k)‖ < ε

def ordinate (T u : ℝ) := ordinateSum T u / (T:ℂ)
def landau (T u : ℝ) := landauSum T u / (T:ℂ)

theorem projected_all (T u : ℝ) : central 0 T projected u = ordinateSum T u := by
  unfold central ordinateSum
  rw [sum_eq_copies,sum_eq_copies]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 0 ≤ radialCoordinate i.1.1 := sub_nonneg.mpr (displacement_lt_half i.1.2).le
  rw [if_pos h,wave,projected,phase,Complex.ofReal_mul]
  congr 1
  ring

theorem abs_ordinate (T u : ℝ) : ‖ordinateSum T |u|‖ = ‖ordinateSum T u‖ := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
  have he : ordinateSum T (-u) = star (ordinateSum T u) := by
    unfold ordinateSum
    rw [sum_eq_copies,sum_eq_copies,star_sum]
    exact Finset.sum_congr rfl fun _ _ => phase_neg _ _
  rw [abs_of_nonpos hu,he,norm_star]

/-- Unconditional for all positive real heights tending to infinity. The
exceptional dimension is zero, including at the exact frequency ceiling. -/
theorem ordinate_exceptional_zero :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E = 0 ∧
      ∀ α : ℝ, 0 < α → α ∉ E → NonzeroBand α (fun _ => 0) ordinate := by
  have hp : Admissible projected := by constructor <;> intro ρ <;> simp [projected]
  obtain ⟨E,he,hd,h⟩ := central_limit (projected_saving 0) hp
  refine ⟨E,he,le_antisymm (by simpa using hd) (by simp),?_⟩
  intro α hα hx ε hε
  filter_upwards [h α hα hx ε hε,eventually_gt_atTop (0:ℝ)] with T ht hp' k hk hu
  have hh := ht k hk hu
  rw [projected_all,abs_ordinate] at hh
  rw [ordinate,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp']
  exact hh

theorem landau_split (T u : ℝ) : landau T u = correction T u + ordinate T u := by
  rw [landau,correction,ordinate,← add_div,sub_add_cancel]

theorem moving_landau {α : ℝ} (h : HarmonicTransfer α)
    (hp : NonzeroBand α (fun _ => 0) ordinate)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) : NonzeroBand α g landau := by
  intro ε hε
  filter_upwards [h.moving g hg (ε/2) (by linarith),hp (ε/2) (by linarith),
    hg.eventually_ge_atTop 0,width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with T ht hp' hg' hw k hk hu
  have hd : 0 < 1-2*(1-bellottiAbscissa T) := by unfold width at hw; linarith
  have hu' : |freq α k| ≤ HorizontalHarmonicCover.cutoff T 0 :=
    hu.trans (div_le_div_of_nonneg_right (by linarith only [hg']) hd.le)
  rw [landau_split]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (ht k hu) (hp' k hk hu')).trans_eq (by ring))

theorem landau_endpoint {α : ℝ} (h : HarmonicTransfer α)
    (hp : NonzeroBand α (fun _ => 0) ordinate) :
    NonzeroBand α (fun _ => 0) (fun T u => landau T u - edgeSum T (thin T) u) := by
  intro ε hε
  filter_upwards [h.narrow (ε/2) (by linarith),hp (ε/2) (by linarith)]
    with T ht hp' k hk hu
  rw [landau_split,add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (ht k hu) (hp' k hk hu)).trans_eq (by ring))

/-- One exceptional set for the correction, the ordinate sum, and the
centered Landau sum. All heights and surplus functions use the same set. -/
theorem all_circle_harmonics (hC : CentralFixedAbscissaDensity)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hc : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovNonvanishing) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((32447/56947:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E →
        HarmonicTransfer α ∧ NonzeroBand α (fun _ => 0) ordinate ∧
        (∀ g : ℝ → ℝ, Tendsto g atTop atTop → NonzeroBand α g landau) ∧
        NonzeroBand α (fun _ => 0) (fun T u => landau T u - edgeSum T (thin T) u) := by
  obtain ⟨A,ha,hd,h⟩ := sharp_harmonic_transfer hC hD hH hc hv
  obtain ⟨B,hb,hz,hp⟩ := ordinate_exceptional_zero
  refine ⟨A ∪ B,union_subset ha hb,?_,?_⟩
  · rw [dimH_union,hz,max_eq_left (by simp)]
    exact hd
  intro α hα hx
  have ht := h α hα (fun he => hx (Or.inl he))
  have hp' := hp α hα (fun he => hx (Or.inr he))
  exact ⟨ht,hp',moving_landau ht hp',landau_endpoint ht hp'⟩

/-- The moving band properly contains every fixed additive enlargement
of the 2 log T band once T is sufficiently large. -/
theorem fixed_extension {α : ℝ} (h : HarmonicTransfer α) (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
      |freq α k| ≤ 2*Real.log T+B → signedError T (freq α k) < ε := by
  intro ε hε
  filter_upwards [h.beyond α ε hε,loglog_beyond_two.eventually_ge_atTop B] with T ht hx k hk
  apply ht k
  exact hk.trans (by linarith only [hx])

#print axioms ordinate_exceptional_zero
#print axioms all_circle_harmonics
#print axioms fixed_extension

end RiemannResearch.Analysis.HorizontalCircle
