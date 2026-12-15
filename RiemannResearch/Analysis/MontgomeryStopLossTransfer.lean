import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import Mathlib.Tactic

/-!
# Stability of the nonlinear comparison at each prescribed width

The errors being clipped can be arbitrarily large. Only the difference
of the two readings has to tend to zero at each of the three arguments.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryWidthLoss

variable {X Y : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {k : ℝ}

theorem surplus_sub_limit {r : ℝ}
    (h : Tendsto (fun T => X T r - Y T r) atTop (𝓝 0)) :
    Tendsto (fun T => surplus X T r - surplus Y T r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp h) ε he] with T ht
  rw [Real.dist_eq, sub_zero, abs_lt] at ht ⊢
  unfold surplus
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem shortfall_sub_limit {r : ℝ}
    (h : Tendsto (fun T => X T r - Y T r) atTop (𝓝 0)) :
    Tendsto (fun T => shortfall X T r - shortfall Y T r) atTop (𝓝 0) := by
  have h' := (surplus_sub_limit h).sub h
  rw [sub_zero] at h'
  exact h'.congr (fun T => by linarith only [split_error X T r, split_error Y T r])

theorem Balance.transfer (h : Balance X b k)
    (hxy : ∀ r : ℝ, 0 < r → Tendsto (fun T => X T r - Y T r) atTop (𝓝 0)) :
    Balance Y b k := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have h0 := hxy _ hr
  have h2 := hxy (2 * q) (by positivity)
  have h4 := hxy (4 * q) (by positivity)
  have hl := (((surplus_sub_limit h0).const_mul 8).add
    ((shortfall_sub_limit h2).const_mul 2)).add (shortfall_sub_limit h4)
  have hu := ((((surplus_sub_limit h2).const_mul 2).add
    (surplus_sub_limit h4)).const_mul (b q)).add ((shortfall_sub_limit h0).const_mul k)
  have hd := hu.sub hl
  simp only [mul_zero, add_zero, sub_zero] at hd
  filter_upwards [hd.eventually_le_const (half_pos he), h q hq _ (half_pos he)] with T ht hv
  linarith only [ht, hv]

theorem balance_iff_of_sub_limit
    (hxy : ∀ r : ℝ, 0 < r → Tendsto (fun T => X T r - Y T r) atTop (𝓝 0)) :
    Balance X b k ↔ Balance Y b k := by
  refine ⟨fun h => h.transfer hxy, fun h => h.transfer (fun r hr => ?_)⟩
  simpa only [neg_sub, neg_zero] using (hxy r hr).neg

end RiemannResearch.Analysis.MontgomeryWidthLoss
