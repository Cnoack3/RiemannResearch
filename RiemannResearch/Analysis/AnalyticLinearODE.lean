import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Nonvanishing from an analytic linear differential identity

A finite-order analytic function satisfying f'=g*f locally cannot vanish.
On an open connected domain, one nonzero normalization rules out the locally
identically-zero case. The proof compares analytic orders and does not divide
by f at a hypothetical zero.

For an L-function application, the holomorphic coefficient and the differential
identity must still be supplied by an actual arithmetic or analytic argument.
-/

open Filter Set
open scoped Topology
theorem AnalyticAt.ne_zero_of_deriv_eq_mul
    {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfinite : analyticOrderAt f z ≠ ⊤)
    (hode : deriv f =ᶠ[𝓝 z] g * f) : f z ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hn0 : n ≠ 0 := by
    intro h
    have hne := hf.analyticOrderAt_ne_zero.mpr hz
    rw [← hn, h] at hne
    exact hne rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hd : analyticOrderAt (deriv f) z = (m : ℕ∞) := by
    apply analyticOrderAt_deriv_of_pos hf
    simpa only [Nat.cast_succ] using hn.symm
  have hle : (m.succ : ℕ∞) ≤ analyticOrderAt (deriv f) z := by
    rw [analyticOrderAt_congr hode, analyticOrderAt_mul hg hf, ← hn]
    exact le_add_of_nonneg_left (show (0 : ℕ∞) ≤ analyticOrderAt g z from zero_le)
  rw [hd] at hle
  have hbad : m.succ ≤ m := by exact_mod_cast hle
  omega

theorem AnalyticOnNhd.ne_zero_of_deriv_eq_mul
    {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hode : ∀ z ∈ U, deriv f z = g z * f z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hf₀ : f z₀ ≠ 0)
    {z : ℂ} (hz : z ∈ U) : f z ≠ 0 := by
  apply (hf z hz).ne_zero_of_deriv_eq_mul (hg z hz)
  · intro htop
    have he : f =ᶠ[𝓝 z] (fun _ : ℂ => 0) := analyticOrderAt_eq_top.mp htop
    have heq := hf.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hconn hz he
    exact hf₀ (heq hz₀)
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact hode w hw
