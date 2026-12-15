import RiemannResearch.Analysis.FZHorizontalSieve
import RiemannResearch.Analysis.FZCenteredWidths
import Mathlib.Tactic

/-!
# The remaining box test at a prescribed prime resonance

The weighted projection can be removed through log T / (8πα).
For the horizontal correction remove any band of size o((log T)^(2/3)).
Neither operation costs anything in the limiting two-width test.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def landauBlock (α T : ℝ) := frequencyBlock ⌊Real.log T / (8 * Real.pi * α)⌋₊

theorem landau_block_zero {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G) :
    Tendsto (fun T => ∑ k ∈ landauBlock α T, ‖weightedError α G T k‖) atTop (𝓝 0) := by
  apply weighted_band_zero ha hg
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  intro k hk
  have hl := Real.log_pos ht
  have hi := block_index hk
  refine ⟨hi.1, ?_⟩
  rw [omega_abs ha]
  have hm := hi.2.trans (Nat.floor_le (by positivity : 0 ≤ Real.log T / (8 * Real.pi * α)))
  linarith only [(le_div_iff₀ (by positivity : 0 < 8 * Real.pi * α)).mp hm]

theorem joint_band_zero {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G)
    {K : ℝ → ℕ} (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ k ∈ frequencyBlock (K T), ‖lowCoefficient α G T k‖) atTop (𝓝 0) := by
  have hw := weighted_band_zero ha hg (J := fun T => frequencyBlock (K T)) (by
    filter_upwards [legal_band ha hK, eventually_gt_atTop (1 : ℝ)] with T ht hT
    intro k hk
    refine ⟨(block_index hk).1, ?_⟩
    rw [omega_abs ha]
    have hp : 0 < 2 * Real.pi * α := by positivity
    exact (mul_le_mul_of_nonneg_left (block_index hk).2 hp.le).trans
      (by linarith [Real.log_pos hT, ht.2]))
  have h := hw.add (joint_spectrum_zero ha hK)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    ?_ h
  filter_upwards with T
  simp_rw [split_coefficient, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => norm_add_le _ _

theorem prime_boxes_two_thirds {p a q : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q)
    (hc : a.Coprime q) {K : ℝ → ℕ}
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ x : ℝ,
      |slide (projection (frequencyBlock (K T))
        (lowCoefficient (scale p a q) (resonant p a q) T)) d x| < ε := by
  filter_upwards [(joint_band_zero (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    hK).eventually_lt_const hε] with T ht
  exact fun _ hd x => (slide_project_le _ _ x hd).trans_lt ht

def resolvedSlide (α : ℝ) (G : ℝ → ℝ) (K : ℝ → ℕ) (T d x : ℝ) :=
  slide (projection (landauBlock α T) (weightedError α G T)) d x +
  slide (projection (frequencyBlock (K T)) (horizontalMode α T)) d x

def tailSlide (α : ℝ) (G : ℝ → ℝ) (K : ℝ → ℕ) (T d x : ℝ) :=
  slide (residual α G T) d x - resolvedSlide α G K T d x

theorem slide_decomposition (α : ℝ) (G : ℝ → ℝ) (K : ℝ → ℕ) (T d x : ℝ) :
    slide (residual α G T) d x =
      resolvedSlide α G K T d x + tailSlide α G K T d x :=
  by unfold tailSlide; ring

theorem resolved_slide_zero {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G)
    {K : ℝ → ℕ} (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ x : ℝ, |resolvedSlide α G K T d x| < ε := by
  have h := (landau_block_zero ha hg).add (joint_spectrum_zero ha hK)
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_const hε] with T ht
  intro d hd x
  exact (abs_add_le _ _).trans_lt ((add_le_add
    (slide_project_le _ _ x hd) (slide_project_le _ _ x hd)).trans_lt ht)

def TailFlat (α : ℝ) (G : ℝ → ℝ) (K : ℝ → ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ m : ℝ, ∀ x : ℝ, 0 ≤ x →
    x + c / Real.log T ≤ 1 → |tailSlide α G K T (c / Real.log T) x - m| ≤ ε

theorem flat_iff_tail {α c : ℝ} (ha : 0 < α) (hc : 0 < c) {G : ℝ → ℝ} (hg : Profile α G)
    {K : ℝ → ℕ} (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    FlatBox α G c ↔ TailFlat α G K c := by
  constructor <;> intro h ε he <;>
    filter_upwards [h (ε / 2) (by positivity),
      resolved_slide_zero ha hg hK (show 0 < ε / 2 by positivity), eventually_gt_atTop (1 : ℝ)]
      with T ht hu hT <;>
    obtain ⟨m, hm⟩ := ht <;>
    refine ⟨m, fun x hx hx' => ?_⟩ <;>
    have h₁ := abs_le.mp (hm x hx hx') <;>
    have h₂ := abs_lt.mp (hu _ (div_pos hc (Real.log_pos hT)) x) <;>
    unfold tailSlide at * <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem prime_interval_iff_tails {p a q : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q)
    (hc : a.Coprime q) {K : ℝ → ℕ}
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hi : Irrational (u / v)) :
    IntervalLaw (scale p a q) (resonant p a q) ↔
      TailFlat (scale p a q) (resonant p a q) K u ∧
      TailFlat (scale p a q) (resonant p a q) K v := by
  have hs := scale_pos hp ha hq
  have hg := prime_profile hp ha hq hc
  obtain ⟨h0, h1⟩ := prime_ends hp ha q
  rw [interval_iff_irrational_boxes (prime_smooth hp ha q) h0 h1 hu hv hi,
    flat_iff_tail hs hu hg hK, flat_iff_tail hs hv hg hK]

end RiemannResearch.Analysis.FZInterval
