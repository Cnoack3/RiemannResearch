import RiemannResearch.Analysis.FMZArcMargin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed-shift upper bounds to bounded waiting times for a signed minor integral.
The analytic inputs are explicitly hypotheses. See FMZDyadicArcCost.md and
Lichtman arXiv:2109.02851, Corollary 2.7 and Theorem 2.10 for their motivation.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.FMZArcMargin

/-- Only the positive excess needs domination. No common rate in n is used. -/
theorem cumulative_upper {s : ℕ → ℕ → ℝ} {d b : ℕ → ℝ} {D κ : ℝ}
    (hd : HasSum d D) (hb : Summable b)
    (hs : ∀ k, Summable (s k))
    (hfixed : ∀ n, Tendsto (fun k => max (s k n - κ * d n) 0) atTop (𝓝 0))
    (hdom : ∀ᶠ k in atTop, ∀ n, max (s k n - κ * d n) 0 ≤ b n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∑' n, s k n ≤ κ * D + ε := by
  let e (k n : ℕ) := max (s k n - κ * d n) 0
  have hp (k n : ℕ) : 0 ≤ e k n := le_max_right _ _
  have he : Tendsto (fun k => ∑' n, e k n) atTop (𝓝 0) := by
    have hu : ∀ᶠ k in atTop, ∀ n, ‖e k n‖ ≤ b n := by
      filter_upwards [hdom] with k hk n
      rw [Real.norm_eq_abs, abs_of_nonneg (hp k n)]
      exact hk n
    simpa using tendsto_tsum_of_dominated_convergence (f := e)
      (g := fun _ => (0 : ℝ)) hb hfixed hu
  filter_upwards [hdom, he.eventually (gt_mem_nhds hε)] with k hk hu
  have hsum : Summable (e k) := Summable.of_nonneg_of_le (hp k) hk hb
  have hle := (hs k).tsum_le_tsum (g := fun n => κ * d n + e k n)
    (fun n => by linarith [show s k n - κ * d n ≤ e k n from le_max_left _ _])
    ((hd.mul_left κ).summable.add hsum)
  rw [((hd.mul_left κ).add hsum.hasSum).tsum_eq] at hle
  exact hle.trans (add_le_add le_rfl hu.le)

/-- If every cost exceeds T, the deficit from T at the left endpoint
dominates 2^r times the terminal deficit. -/
theorem deficit_chain (u cost : ℕ → ℝ) (T : ℝ) (k r : ℕ)
    (hstep : ∀ i ≥ k, cost i ≤ 2 * u (i+1) - u i)
    (hbad : ∀ i, k ≤ i → i < k+r → T ≤ cost i) :
    (2:ℝ)^r * (T - u (k+r)) ≤ T - u k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun i hi hi' => hbad i hi (by omega))
    have hn : 2 * (T - u (k+r+1)) ≤ T - u (k+r) := by
      linarith [hstep (k+r) (by omega), hbad (k+r) (by omega) (by omega)]
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans hprev

/-- A finite window certificate, valid even for signed costs. -/
theorem window_cost {u cost : ℕ → ℝ} {T B : ℝ} {k r : ℕ}
    (h0 : 0 ≤ u k) (hend : u (k+r) ≤ B)
    (hstep : ∀ i ≥ k, cost i ≤ 2 * u (i+1) - u i)
    (hroom : T < (2:ℝ)^r * (T-B)) :
    ∃ i, k ≤ i ∧ i < k+r ∧ cost i < T := by
  by_contra! h
  have hh := deficit_chain u cost T k r hstep h
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hend T)
    (show (0:ℝ) ≤ 2^r by positivity)]

/-- Normalization by the twin singular series. Major arc asymptotics and
the sieve for each fixed shift are inputs, not consequences of RH. -/
theorem wider_nine_blocks {s : ℕ → ℕ → ℝ} {d b : ℕ → ℝ}
    {twins cost major minor : ℕ → ℝ}
    (hd : HasSum d (penalty 19 100)) (hb : Summable b)
    (hs : ∀ k, Summable (s k))
    (hfixed : ∀ n, Tendsto (fun k => max (s k n - 24/7 * d n) 0) atTop (𝓝 0))
    (hdom : ∀ᶠ k in atTop, ∀ n, max (s k n - 24/7 * d n) 0 ≤ b n)
    (h0 : ∀ᶠ k in atTop, 0 ≤ ∑' n, s k n)
    (hstep : ∀ᶠ k in atTop,
      cost k ≤ 2 * (∑' n, s (k+1) n) - (∑' n, s k n))
    (ht : ∀ k, 0 ≤ twins k)
    (hbal : ∀ k, minor k + major k = mainGain 19 100 * twins k - cost k)
    (hm : Tendsto major atTop (𝓝 (mainGain 19 100 - penalty 19 100))) :
    ∀ᶠ k in atTop, ∃ i, k ≤ i ∧ i < k+9 ∧ -899/1000 < minor i := by
  let D := penalty 19 100
  let T := 24/7 * D + 33/100000
  have hroom : T < (2:ℝ)^9 * (T - (24/7 * D + 1/100000)) := by
    unfold T D
    linarith [wider_caps.2]
  have hc := cumulative_upper (κ := 24/7) hd hb hs hfixed hdom
    (show (0:ℝ) < 1/100000 by norm_num)
  have hu : ∀ᶠ i in atTop, major i < mainGain 19 100 - D + 1/100000 :=
    hm.eventually (gt_mem_nhds (by unfold D; linarith))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h0.and (hc.and (hstep.and hu)))
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨i,hi,hr,hc'⟩ := window_cost (u := fun j => ∑' n, s j n)
    (cost := cost) (k := k) (r := 9) (hK k hk).1 (hK (k+9) (by omega)).2.1
    (fun j hj => (hK j (by omega)).2.2.1) hroom
  refine ⟨i,hi,hr,?_⟩
  have hmaj := (hK i (by omega)).2.2.2
  unfold T D at hc'
  unfold D at hmaj
  have ha : 0 ≤ mainGain 19 100 := by unfold mainGain; positivity
  linarith [hbal i, mul_nonneg ha (ht i), wider_caps.1, wider_caps.2]

/-- Stronger endpoint version when common sieve weights apply directly
to the dyadic interval. The error can be made arbitrarily small. -/
theorem wider_every_block {s : ℕ → ℕ → ℝ} {d b : ℕ → ℝ}
    {twins major minor : ℕ → ℝ}
    (hd : HasSum d (penalty 19 100)) (hb : Summable b)
    (hs : ∀ k, Summable (s k))
    (hfixed : ∀ n, Tendsto (fun k => max (s k n - 24/7 * d n) 0) atTop (𝓝 0))
    (hdom : ∀ᶠ k in atTop, ∀ n, max (s k n - 24/7 * d n) 0 ≤ b n)
    (ht : ∀ k, 0 ≤ twins k)
    (hbal : ∀ k, minor k + major k = mainGain 19 100 * twins k - ∑' n, s k n)
    (hm : Tendsto major atTop (𝓝 (mainGain 19 100 - penalty 19 100))) :
    ∀ᶠ k in atTop, -89865/100000 < minor k := by
  have hc := cumulative_upper (κ := 24/7) hd hb hs hfixed hdom
    (show (0:ℝ) < 1/1000000 by norm_num)
  have hu : ∀ᶠ i in atTop, major i < mainGain 19 100 - penalty 19 100 + 1/1000000 :=
    hm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hc, hu] with i hi hmaj
  have ha : 0 ≤ mainGain 19 100 := by unfold mainGain; positivity
  linarith [hbal i, mul_nonneg ha (ht i), wider_caps.1, wider_caps.2]

/-- Any sharper independent estimate must overcome this fixed-gap barrier.
The left side is exactly the normalized signed excess over the target. -/
theorem wider_exact_gap {twins cost major minor : ℝ}
    (h : minor + major = mainGain 19 100 * twins - cost) :
    minor + 7365/10000 =
      mainGain 19 100 * twins - cost -
        (constantTerm 19 100 arithmetic - 7365/10000) -
        (major - constantTerm 19 100 arithmetic) := by
  linarith

end RiemannResearch.Analysis.FMZArcMargin
