import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.FSZPair
import RiemannResearch.Analysis.FSZSmallFrequency

/-!
# Failure of the global estimate in FSZ Conjecture 11

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, pp. 17–18.
We use the zeta zeros with analytic multiplicities. The result holds without
RH, including at fixed x strictly larger than one. It concerns the global
bound only and is compatible with the moving powers of Conjecture 10.
-/

noncomputable section
open Filter Zeta23 FSZPair
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace FSZSelberg

/-- Real part of (1.8) divided by N(T), with u = log x. -/
def D (T u : ℝ) : ℝ :=
  pair Finset.univ (copyOrdinate T) u / Ncount 0 T

theorem pair_eq_F {ι : Type*} (s : Finset ι) (γ : ι → ℝ) (u : ℝ) :
    pair s γ u = F s γ u := by
  unfold pair F FSZPair.pair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul]
  field_simp
  ring

theorem D_lower {T u : ℝ} (ht : 0 ≤ T) (hu : 0 ≤ u) :
    Real.exp (-(2 * u)) * ((Ncount 0 T : ℝ) / (T + 2)) ≤ D T u := by
  have h := pair_zero Finset.univ (copyOrdinate T) ht (by
    intro i _
    exact ⟨(mem_cutoff.mp i.1.2).2.1.le,(mem_cutoff.mp i.1.2).2.2⟩)
  rw [Finset.card_univ,card_copies,pair_eq_F] at h
  unfold D
  rw [pair_eq_F]
  by_cases hn : Ncount 0 T = 0
  · simp [hn]
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine le_trans ?_ (div_le_div_of_nonneg_right (F_lower _ _ hu) hn'.le)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn']
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(2 * u))).le]

/-- Divergence is uniform in every compact log-frequency interval [0,B]. -/
theorem compact_divergence (B K : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) B, K ≤ D T u := by
  obtain ⟨c,hc,hn⟩ := exists_count_normalization
  have he := Real.exp_pos (-(2 * B))
  filter_upwards [hn,eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (2 * |K| / (Real.exp (-(2 * B)) * c))] with T hN ht hl
  intro u hu
  have ht' : 0 < T := by linarith
  refine (le_abs_self K).trans (le_trans ?_ (D_lower ht'.le hu.1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -(2 * B) ≤ -(2 * u) by linarith [hu.2]))
    (by positivity : 0 ≤ (Ncount 0 T : ℝ) / (T + 2)))
  rw [div_le_iff₀ (by positivity)] at hl
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hl ht'.le,
    mul_le_mul_of_nonneg_left hN he.le,
    mul_le_mul_of_nonneg_left ht (abs_nonneg K)]

theorem fixed_x_divergence {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun T => D T (Real.log x)) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [compact_divergence (Real.log x) K] with T h
  exact h _ ⟨Real.log_nonneg hx,le_rfl⟩

end FSZSelberg

end

section
open Filter RiemannResearch.Analysis.ActualZeroOrdinate

namespace FSZSelberg

/-- The obstruction persists uniformly throughout any growing window
1 ≤ x ≤ X(T) with log T / X(T)² → ∞. -/
theorem growing_divergence {X : ℝ → ℝ}
    (hX : Tendsto (fun T => Real.log T / (X T) ^ 2) atTop atTop) (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Set.Icc 1 (X T), K ≤ D T (Real.log x) := by
  obtain ⟨c,hc,hn⟩ := exists_count_normalization
  filter_upwards [hn,eventually_ge_atTop (2 : ℝ),hX.eventually_ge_atTop (2 * |K| / c)]
    with T hN ht hl
  intro x hx
  have ht' : 0 < T := by linarith
  have hx' : 0 < x := zero_lt_one.trans_le hx.1
  have hm : x ^ 2 ≤ (X T) ^ 2 := pow_le_pow_left₀ hx'.le hx.2 _
  have hX' : 0 < (X T) ^ 2 := (sq_pos_of_pos hx').trans_le hm
  apply (le_abs_self K).trans
  refine le_trans ?_ (D_lower ht'.le (Real.log_nonneg hx.1))
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx', ← sq,
    le_inv_mul_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  change 2 * |K| / c ≤ Real.log T / (X T) ^ 2 at hl
  rw [div_le_div_iff₀ hc hX'] at hl
  have hu : 2 * |K| * x ^ 2 ≤ Real.log T * c :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans hl
  linarith only [hN,mul_le_mul_of_nonneg_right hu ht'.le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ x ^ 2 * |K| by positivity)]

end FSZSelberg

end
