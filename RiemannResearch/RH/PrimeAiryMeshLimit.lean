import RiemannResearch.RH.PrimeAiryCost
import RiemannResearch.RH.PrimeAiryGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter
open scoped Topology BigOperators

/-!
# A grid cost from limits of finite experiments

The finite concatenation inequality and one-point weak limits are enough
to compare any subsequential barrier probability at a fixed mesh. The models
need not have a joint stochastic limit. For the Brownian example see
Dauvergne, Ortmann and Virág, arXiv:1812.00309, Theorem 1.3 and Lemma 3.2.
-/
open MeasureTheory
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The approximation may be chosen separately for each mesh and duration.
Only the barrier probability and three kinds of scalar CDF converge. -/
def MeshApprox (s n : ℕ) (F : ℝ → ℝ) (p τ : ℝ) : Prop :=
  ∃ (A : ℕ → Ω → ℝ → ℝ) (B : ℕ → Ω → ℕ → ℝ) (Y : ℕ → Ω → ℝ),
    (∀ᶠ k : ℕ in atTop, ∀ ω, ∀ j ≤ n,
      A k ω ((j : ℝ) / n) - ((j : ℝ) / n) ^ 2 + B k ω j ≤ Y k ω) ∧
    Tendsto (fun k => cdf μ (A k) s n 0) atTop (𝓝 p) ∧
    (∀ j ≤ n, ∀ a, Tendsto (fun k => μ.real {ω | A k ω ((j : ℝ) / n) ≤ a})
      atTop (𝓝 (F a))) ∧
    (∀ j ≤ n, ∀ a, Tendsto (fun k => μ.real {ω | B k ω j ≤ a})
      atTop (𝓝 (F ((a + ((j : ℝ) / n) ^ 2 / τ) / τ ^ (1/3 : ℝ))))) ∧
    (∀ a, Tendsto (fun k => μ.real {ω | Y k ω ≤ a})
      atTop (𝓝 (F (a / (1+τ) ^ (1/3 : ℝ)))))

theorem mesh_bounds {s : ℕ} {F : ℝ → ℝ} {p : ℕ → ℝ} (mono : Monotone F)
    (h0 : p 0 ≤ 1)
    (h : ∀ n : ℕ, 0 < n → ∀ τ : ℝ, 0 < τ → MeshApprox μ s n F (p n) τ) :
    GridBounds s F p := by
  have hx {j n : ℕ} (hj : j ≤ n) (hn : 0 < n) : ((j : ℝ) / n) ^ 2 ≤ 1 := by
    have ha : 0 ≤ (j : ℝ) / n := by positivity
    have hb : (j : ℝ) / n ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < n)).mpr (Nat.cast_le.mpr hj)
    nlinarith
  constructor
  · intro n
    by_cases hn : n = 0
    · simpa only [hn] using h0
    obtain ⟨A, B, Y, hc, hp, _⟩ := h n (Nat.pos_of_ne_zero hn) 1 zero_lt_one
    exact le_of_tendsto hp (Eventually.of_forall fun k => measureReal_le_one)
  · intro n hn
    obtain ⟨A, B, Y, hc, hp, ha, _⟩ := h n hn 1 zero_lt_one
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => height s j / Real.sqrt n)
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine le_of_tendsto_of_tendsto hp (ha j hjn (1 - barrier s n)) ?_
    refine Eventually.of_forall fun k => measureReal_mono ?_
    intro ω hω
    have hu := (grid_le_iff s n (A k ω) 0).mp hω j hjn
    change A k ω ((j : ℝ) / n) ≤ 1 - barrier s n
    rw [barrier, he]
    linarith only [hx hjn hn, hu]
  · intro n hn r τ hτ
    obtain ⟨A, B, Y, hc, hp, ha, hb, hy⟩ := h n hn τ hτ
    let v := fun j : ℕ => F ((-r + ((j : ℝ) / n) ^ 2 / τ) / τ ^ (1/3 : ℝ))
    have hsum : Tendsto (fun k => ∑ j ∈ Finset.range (n+1), μ.real {ω | B k ω j ≤ -r})
        atTop (𝓝 (∑ j ∈ Finset.range (n+1), v j)) := by
      apply tendsto_finsetSum
      intro j hj
      exact hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (-r)
    refine le_trans ?_ (le_of_tendsto_of_tendsto
      ((hy (-(barrier s n + r))).sub hsum) hp ?_)
    · refine sub_le_sub_left ?_ _
      calc
        _ ≤ ∑ _j ∈ Finset.range (n+1), F ((-r + 1 / τ) / τ ^ (1/3 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          exact mono (div_le_div_of_nonneg_right
            (add_le_add le_rfl (div_le_div_of_nonneg_right (hx hji hn) hτ.le)) (by positivity))
        _ = _ := by simp
    · filter_upwards [hc] with k hk
      exact composition_lower μ (A k) s n (B k) (Y k) r hk

theorem mesh_cost {s : ℕ} {F : ℝ → ℝ} {p : ℕ → ℝ}
    (hs : 3 ≤ s) (tail : SharpLeft F) (h0 : p 0 ≤ 1)
    (h : ∀ n : ℕ, 0 < n → ∀ τ : ℝ, 0 < τ → MeshApprox μ s n F (p n) τ) :
    (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
    Tendsto (fun n => normalizedCost n (p n)) atTop (𝓝 (Real.log (growth s)^3)) :=
  exact_grid_rate hs tail (mesh_bounds μ tail.mono h0 h)

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.mesh_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mesh_bounds
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.mesh_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mesh_cost
end RiemannResearch.RH.Burnol.PrimeAiryGrid
