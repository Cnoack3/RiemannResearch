import RiemannResearch.Analysis.MellinDensity
import RiemannResearch.Analysis.CompositeMellinWidths
import Mathlib.Tactic.Ring

/-!
# Rapid perturbations of a Mellin density

The coefficients are scalar, the profiles may grow like a power of the
logarithm, and the frequency cutoff can vary arbitrarily.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.CompositeMellinTransfer

def FastProfile (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ B : ℕ → ℝ, Rapid B ∧ ∀ᶠ X in atTop,
    ContinuousOn (f X) (Set.Icc 0 (Real.log 2)) ∧
    ∀ v ∈ Set.Icc 0 (Real.log 2), |f X v| ≤ B X

theorem FastProfile.add {f g : ℕ → ℝ → ℝ} (hf : FastProfile f) (hg : FastProfile g) :
    FastProfile fun X v => f X v + g X v := by
  obtain ⟨B,hB,b⟩ := hf
  obtain ⟨D,hD,d⟩ := hg
  refine ⟨fun X => B X + D X, ?_, ?_⟩
  · intro a
    simpa only [mul_add, add_zero] using (hB a).add (hD a)
  filter_upwards [b,d] with X hb hd
  exact ⟨hb.1.add hd.1, fun v h => (abs_add_le _ _).trans (add_le_add (hb.2 v h) (hd.2 v h))⟩

theorem profile_of_rapid {r : ℕ → ℝ} (hr : Rapid r) {f : ℕ → ℝ → ℝ}
    (C : ℝ) (k : ℕ) (hf : ∀ᶠ X in atTop,
      ContinuousOn (f X) (Set.Icc 0 (Real.log 2)) ∧
      ∀ v ∈ Set.Icc 0 (Real.log 2), |f X v| ≤ C * |Real.log X| ^ k) :
    FastProfile fun X v => r X * f X v := by
  refine ⟨fun X => |r X| * (C * |Real.log X| ^ k), ?_, ?_⟩
  · intro a
    have ha := (hr (a+k)).abs.mul_const C
    rw [abs_zero, zero_mul] at ha
    apply ha.congr'
    filter_upwards with X
    rw [abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), pow_add]
    ring
  filter_upwards [hf] with X hX
  refine ⟨continuousOn_const.mul hX.1, fun v hv => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hX.2 v hv) (abs_nonneg _)

theorem FastProfile.transform_error {f : ℕ → ℝ → ℝ} (T : ℕ → ℝ) (S : ℝ)
    (hf : FastProfile f) :
    Rapid fun X =>
      ‖transform (T X) (fun v => density X S v + f X v) - mainTerm X S (T X)‖ := by
  obtain ⟨B,hB,h⟩ := hf
  intro a
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity)
    (norm_nonneg _)) ?_ (hB a)
  filter_upwards [h, eventually_gt_atTop 1] with X hf hx
  have hd := density_continuousOn X S (by exact_mod_cast hx)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.log 2) := ⟨le_rfl,Real.log_nonneg (by norm_num)⟩
  have hB0 : 0 ≤ B X := (abs_nonneg _).trans (hf.2 0 h0)
  have he : ContinuousOn (fun v => density X S v + f X v) (Set.Icc 0 (Real.log 2)) :=
    hd.add hf.1
  rw [mainTerm, transform_sub _ he hd]
  simpa only [add_sub_cancel_left] using transform_bound (T X) (f X) hf.1 (B X) hB0 hf.2

theorem rapid_times_ratio {r q : ℕ → ℝ} {S : ℝ} (hr : Rapid r)
    (hq : Rapid fun X => q X - S) : Rapid fun X => q X * r X := by
  have h := hq 0
  simp only [pow_zero, one_mul] at h
  have ht := h.add_const S
  simp only [sub_add_cancel, zero_add] at ht
  intro k
  have hl := ht.mul (hr k)
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun X => ?_)
  ring

end RiemannResearch.Analysis.CompositeMellinTransfer
