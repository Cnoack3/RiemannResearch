import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSampleSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local interval counts suffice for the transfer in Mellin sampling

Source: *Mellin sampling at zeta ordinates*, p. 7. This alternative proof
allows only a fixed-width upper estimate, with no cumulative error bound.
We first keep the width fixed, tile each component with closed intervals
and then send the width to zero.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleTransfer
open AriasRodgersHeight ActualZeroOrdinate ThreePrimeFirstGap
open MellinSamplePositive UnitProbe.MellinSampling

def SmallBoxes : Prop := ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
  ((band (t - δ) (t + δ)).card : ℝ) ≤ (2*δ+ε) * intensity t

private theorem band_split (a b c : ℝ) :
    ((band a b).card : ℝ) ≤ ((band a c).card : ℝ) + ((band c b).card : ℝ) := by
  have hs : band a b ⊆ band a c ∪ band c b := by
    intro j hj
    obtain ⟨hb,ha⟩ := (mem_hits _ _ _).mp hj
    rcases le_total (ordinate j) c with hc|hc
    · exact Finset.mem_union_left _ ((mem_hits _ _ _).mpr ⟨hc,ha⟩)
    · exact Finset.mem_union_right _ ((mem_hits _ _ _).mpr ⟨hb,hc⟩)
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

private theorem tile {a b R U L δ : ℝ} (hd : 0 < δ) (hL : 0 ≤ L)
    (h : ∀ t ∈ Icc U R, ((band (t - δ) (t + δ)).card : ℝ) ≤ 2 * δ * L)
    (ha : U + δ ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    ((band a b).card : ℝ) ≤ (b-a+2*δ)*L := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(2*δ))
  have hw := (div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hn
  clear hn
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hw
    linarith
  | succ n ih =>
    have hb' := h (b-δ) ⟨by linarith,by linarith⟩
    rw [sub_add_cancel,show b-δ-δ = b-2*δ by ring] at hb'
    rcases le_total (b-2*δ) a with hle|hle
    · have hs : band a b ⊆ band (b-2*δ) b := by
        intro j hj
        obtain ⟨ht,hj'⟩ := (mem_hits _ _ _).mp hj
        exact (mem_hits _ _ _).mpr ⟨ht, hle.trans hj'⟩
      apply (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith) hL)
    · rw [Nat.cast_succ] at hw
      have hprev := ih (b := b-2*δ) hle (by linarith) (by linarith)
      refine (band_split a b (b-2*δ)).trans ((add_le_add hprev hb').trans_eq ?_)
      ring

theorem uniform_of_boxes (h : SmallBoxes) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, UniformUpper R (3*δ) ((1+δ)*intensity R) := by
  obtain ⟨u, hu⟩ := eventually_atTop.mp (h δ hd (2*δ*δ) (by positivity))
  let U := max 1 u
  let a₀ := U + δ
  have hp : 0 < U := lt_max_of_lt_left one_pos
  filter_upwards [intensity_atTop.eventually (eventually_ge_atTop
    ((Ncount 0 a₀ : ℝ) / δ)), eventually_gt_atTop (1:ℝ)] with R hn hR
  let L := (1+δ)*intensity R
  have hL : 0 < L := mul_pos (by positivity) (intensity_pos hR)
  have hh : ∀ t ∈ Icc U R, ((band (t - δ) (t + δ)).card : ℝ) ≤ 2 * δ * L := by
    intro t ht
    have hti : intensity t ≤ intensity R :=
      div_le_div_of_nonneg_right (Real.log_le_log (hp.trans_le ht.1) ht.2) (by positivity)
    apply (hu t ((le_max_right 1 u).trans ht.1)).trans
    exact (mul_le_mul_of_nonneg_left hti (by positivity : 0 ≤ 2*δ + 2*δ*δ)).trans_eq
      (by unfold L; ring)
  have he (a b : ℝ) (hb : b ≤ a₀) : ((band a b).card : ℝ) ≤ δ * L := by
    have hsub : band a b ⊆ Finset.range (Ncount 0 a₀) := by
      intro j hj
      exact Finset.mem_range.mpr ((ordinate_le_iff_count _ _).mp
        (((mem_hits _ _ _).mp hj).1.trans hb))
    apply (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))).trans
    rw [div_le_iff₀ hd,mul_comm] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (intensity_pos hR).le (by linarith)) hd.le)
  intro a b _ hab hb
  rcases le_total b a₀ with h₁ | h₁
  · exact (he a b h₁).trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  rcases le_total a a₀ with h₂ | h₂
  · apply (band_split a b a₀).trans
    apply (add_le_add (he a a₀ le_rfl) (tile hd hL.le hh le_rfl h₁ hb)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hL.le
  · exact (tile hd hL.le hh h₂ hab hb).trans
      (mul_le_mul_of_nonneg_right (by linarith) hL.le)

theorem variable_boundary_limit_of_boxes (h : SmallBoxes) (p : ℝ → ℝ → Prop)
    {C : ℝ} (hC : 0 < C)
    (hp : ∀ᶠ R : ℝ in atTop, MeasurableSet {t | p R t} ∧ Boundary (p R) R C) :
    Tendsto (fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min 1 (ε / (2 * (1 + 6*C)))
  have hd : 0 < δ := lt_min one_pos (by positivity)
  have hδ : δ ≤ 1 := min_le_left _ _
  have h' : δ * (2 * (1 + 6*C)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2 * (1 + 6*C))).mp (min_le_right _ _)
  have ht := tendsto_scale.const_mul (1+δ)
  rw [mul_one] at ht
  have hlim := (ht.sub_const 1).abs.add (ht.const_mul (C*(3*δ)))
  have hε' : |1+δ-1| + C*(3*δ)*(1+δ) < ε := by
    rw [add_sub_cancel_left,abs_of_pos hd]
    nlinarith [mul_le_mul_of_nonneg_left hδ (show 0 ≤ C * δ by positivity)]
  filter_upwards [hp,uniform_of_boxes h hd, hlim.eventually (gt_mem_nhds hε'),
    count_atTop.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1:ℝ)]
    with R hp hu hv hn hR
  rw [Real.dist_eq, sub_zero]
  have hf := deviation hR (mul_pos (by positivity) (intensity_pos hR)).le
    (by positivity) hn hu hp.1 hp.2
  rw [show R * ((1+δ)*intensity R) / (Ncount 0 R : ℝ) = (1+δ)*scale R by
    unfold scale; ring] at hf
  exact hf.trans_lt hv

theorem variable_boundary_endpoint_of_boxes (h : SmallBoxes) (p : ℝ → ℝ → Prop)
    {C : ℝ} (hC : 0 < C)
    (hp : ∀ᶠ R : ℝ in atTop, MeasurableSet {t | p R t} ∧ Boundary (p R) R C) :
    MellinSampleSmall.EndpointBudget
      (fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R) := by
  let f := fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R
  have hf : Tendsto f atTop (𝓝 0) := variable_boundary_limit_of_boxes h p hC hp
  refine ⟨0, fun _ => 0, fun R => |f R|, tendsto_const_nhds, ?_, ?_⟩
  · simpa only [abs_zero] using hf.abs
  · exact Eventually.of_forall fun R => ⟨∅, fun _ => 0, fun _ => 0, by simp [f]⟩

end RiemannResearch.Analysis.MellinSampleTransfer
