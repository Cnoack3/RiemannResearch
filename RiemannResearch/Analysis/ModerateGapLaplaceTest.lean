/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualGapLaplaceBound

/-! # From two consecutive moderate gaps to positive mixed Laplace differences

Source: the Compact Orbit neighboring-gap problem and Angón, Ross, Tang and
Zhao, arXiv:2610.22927, on two consecutive moderate gaps. The finite transfer
is unconditional. The asymptotic density estimate is an explicit external
input to the corollary. Its conclusion is positivity at every order pair,
which need not match the sine-Palm values.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open ActualInfinitePrimeTorus ActualZeroOrdinate GapBlockEquicontinuity

def gap (T : ℝ) (k : ℕ) : ℝ :=
  Real.log T / (2 * Real.pi) * cutoffGap T k

def moderate (T c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Ncount 0 T - 2)).filter fun k => c ≤ gap T k ∧ c ≤ gap T (k + 1)

private theorem gap_nonneg {T : ℝ} (ht : 1 ≤ T) (k : ℕ) : 0 ≤ gap T k :=
  mul_nonneg (div_nonneg (Real.log_nonneg ht) (by positivity)) (cutoffGap_nonneg _ _)

private theorem gap_sum {T : ℝ} (ht : 1 ≤ T) (c : ℝ) (r : ℕ) :
    ∑ k ∈ moderate T c, gap T (k + r) ≤ Real.log T / (2 * Real.pi) * T := by
  classical
  have hs : moderate T c ⊆ Finset.range (Ncount 0 T - 2) := Finset.filter_subset _ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun k _ _ => gap_nonneg ht (k + r))).trans ?_
  unfold gap
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (shifted ht _ _)
    (div_nonneg (Real.log_nonneg ht) (by positivity))

private theorem exp_cell_lower {T c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : k ∈ moderate T c) (i j : ℕ) :
    (1 - Real.exp (-c)) ^ 2 * Real.exp (-((i : ℝ) * gap T k + j * gap T (k + 1))) ≤
      cell i j (gapPairVector (gap T k) (gap T (k + 1))) := by
  classical
  obtain ⟨_, hk₀, hk₁⟩ := Finset.mem_filter.mp hk
  have he {x : ℝ} (h : c ≤ x) (n : ℕ) :
      (1 - Real.exp (-c)) * Real.exp (-((n : ℝ) * x)) ≤ decay x ^ n * (1 - decay x) := by
    rw [decay, max_eq_left (hc.trans h), ← Real.exp_nat_mul, mul_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _) (Real.exp_pos _).le
  have h0 : 0 ≤ 1 - Real.exp (-c) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc))
  rw [neg_add, Real.exp_add, sq, mul_mul_mul_comm]
  exact mul_le_mul (he hk₀ i) (he hk₁ j) (mul_nonneg h0 (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg (decay_pos _).le _) (sub_nonneg.mpr (decay_le _)))

/-- At least q times the number of valid starts are moderate. The exponential
cost is paid at the conditional mean, without a large-gap cutoff. -/
theorem moderate_test_floor {T c q : ℝ} (ht : 1 ≤ T) (hn : 0 < Ncount 0 T - 2)
    (hc : 0 ≤ c) (hq : 0 < q)
    (hd : q * ((Ncount 0 T - 2 : ℕ) : ℝ) ≤ (moderate T c).card) (i j : ℕ) :
    q * (1 - Real.exp (-c)) ^ 2 * Real.exp (-(((i : ℝ) + j) * coefficient 2 T / q)) ≤
      gapTest T i j := by
  classical
  let m := Ncount 0 T - 2
  let B := ((i : ℝ) + j) * coefficient 2 T / q
  let u (k : ℕ) := (i : ℝ) * gap T k + j * gap T (k + 1)
  have hm : 0 < (m : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log T := Real.log_nonneg ht
  have ht' := zero_le_one.trans ht
  have hb : 0 ≤ B := by unfold B coefficient; positivity
  have hu : ∑ k ∈ moderate T c, u k ≤ ((moderate T c).card : ℝ) * B := by
    unfold u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (gap_sum ht c 0) (Nat.cast_nonneg i))
      (mul_le_mul_of_nonneg_left (gap_sum ht c 1) (Nat.cast_nonneg j))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd hb)
    change _ = q * (m : ℝ) * (((i : ℝ) + j) * (Real.log T / (2 * Real.pi) * T / (m : ℝ)) / q)
    field_simp
  have hex : q * (m : ℝ) * Real.exp (-B) ≤ ∑ k ∈ moderate T c, Real.exp (-u k) := by
    calc
      _ ≤ Real.exp (-B) * ∑ k ∈ moderate T c, (B - u k + 1) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hd.trans (by linarith only [hu])
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B - u k))
          (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add, show -B + (B - u k) = -u k by ring]
  rw [gapTest, ← div_eq_inv_mul, le_div_iff₀ hm]
  have hs : moderate T c ⊆ Finset.range m := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cell_nonneg _ _ _))
  refine le_trans ?_ (Finset.sum_le_sum (fun k hk => exp_cell_lower hc hk i j))
  rw [← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hex (sq_nonneg _))
  change q * (1 - Real.exp (-c)) ^ 2 * Real.exp (-B) * (m : ℝ) = _
  ring

/-- A lower density at count normalization, in the convention of the
consecutive moderate gap theorem. -/
def ModerateDensity (c q : ℝ) : Prop :=
  ∀ b : ℝ, b < q → ∀ᶠ T : ℝ in atTop, b * (Ncount 0 T : ℝ) ≤ (moderate T c).card

/-- A paper-level density estimate can be used without any spacing-limit
assumption. For each fixed order this is a strictly positive lower bound. -/
theorem moderate_test_eventually {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hd : ModerateDensity c q) (i j : ℕ) {a : ℝ}
    (ha : a < q * (1 - Real.exp (-c)) ^ 2 * Real.exp (-(((i : ℝ) + j) / q))) :
    ∀ᶠ T : ℝ in atTop, a < gapTest T i j := by
  let F (b : ℝ) := b * (1 - Real.exp (-c)) ^ 2 * Real.exp (-(((i : ℝ) + j) / b))
  have hf : ContinuousAt F q := by unfold F; fun_prop (disch := exact hq.ne')
  have ht : Tendsto F (𝓝[<] q) (𝓝 (F q)) := hf.continuousWithinAt
  have hevent : ∀ᶠ b in 𝓝[<] q, a < F b ∧ 0 < b ∧ b < q := by
    filter_upwards [ht.eventually (lt_mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hq), self_mem_nhdsWithin] with b h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨b, hab, hb, hbq⟩ := hevent.exists
  have he := ((((coefficient_tendsto_one 2).const_mul ((i : ℝ) + j)).div_const b).neg).rexp
  rw [mul_one] at he
  have hlim := he.const_mul (b * (1 - Real.exp (-c)) ^ 2)
  filter_upwards [hlim.eventually (lt_mem_nhds hab), eventually_ge_atTop 1,
    valid_eventually (fun _ => 2) (validFraction_fixed_limit 2), hd b hbq] with T ht' hT hn hcount
  have hmn : ((Ncount 0 T - 2 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast Nat.sub_le (Ncount 0 T) 2
  exact lt_of_lt_of_le ht' (moderate_test_floor hT hn hc.le hb
    ((mul_le_mul_of_nonneg_left hmn hb.le).trans hcount) i j)

theorem moderate_test_positive {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hd : ModerateDensity c q) (i j : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a < gapTest T i j := by
  have h0 : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have h : 0 < q * (1 - Real.exp (-c)) ^ 2 * Real.exp (-(((i : ℝ) + j) / q)) := by
    positivity
  exact ⟨_, half_pos h, moderate_test_eventually hc hq hd i j (half_lt_self h)⟩

/--
info: 'RiemannResearch.Analysis.GapLaplace.moderate_test_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moderate_test_eventually

end RiemannResearch.Analysis.GapLaplace
