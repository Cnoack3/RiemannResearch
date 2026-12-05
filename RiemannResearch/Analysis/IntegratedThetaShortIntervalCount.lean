import RiemannResearch.Analysis.IntegratedThetaPrimeGrowth

/-!
# The number of ordinary primes needed to fill a positive row

The analytic short-interval input is stated at the single length x^(9/10).
Pure arithmetic on the array size and a logarithm versus power limit suffice
to turn that input into the required run of 6n³ primes.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open ActualInfinitePrimeTorus

/-- This weak form of the short-interval prime number theorem counts [x−x^0.9,x]. -/
def ShortIntervalCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c * x ^ (9 / 10 : ℝ) / Real.log x ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting' ⌈x - x^(9 / 10 : ℝ)⌉₊ : ℝ)

theorem mesh_le_cutoff_power (n : ℕ) : (n : ℝ)^3 ≤ cutoff n ^ (3 / 4 : ℝ) := by
  have hDn : n ^ 4 ≤ n * (3 * n ^ 3) := by
    rw [show n * (3 * n ^ 3) = 3 * n ^ 4 by ring]
    omega
  have hNat : n ^ 4 ≤ Nat.nth Nat.Prime (n * (3 * n^3) - 1) :=
    le_trans (by omega) (Nat.add_two_le_nth_prime _)
  have hQ : (n : ℝ)^4 ≤ cutoff n := by
    change (n : ℝ)^4 ≤ (Nat.nth Nat.Prime (n * (3 * n^3) - 1) : ℝ)
    exact_mod_cast hNat
  calc
    (n : ℝ)^3 = ((n : ℝ)^4) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n) 4]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ (by norm_num)

/-- Uniformly for every x in [Q^0.9,Q], the classical prime count lower
estimate eventually exceeds two complete row widths. -/
theorem eventually_enough_primes (hs : ShortIntervalCount) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, cutoff n ^ (9 / 10 : ℝ) ≤ x → x ≤ cutoff n →
      Nat.primeCounting' ⌈x - x^(9 / 10 : ℝ)⌉₊ + 2 * (3 * n ^ 3) ≤ Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨c, hc, hcount⟩ := hs
  obtain ⟨X, hX⟩ := eventually_atTop.mp hcount
  have hQ90 : Tendsto (fun n => cutoff n ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp cutoff_tendsto
  have hlog : Tendsto (fun n => Real.log (cutoff n) / cutoff n ^ (3 / 50 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/50)).tendsto_div_nhds_zero.comp cutoff_tendsto
  have hsmall := (tendsto_order.mp hlog).2 (c/6) (by linarith)
  filter_upwards [hQ90.eventually_ge_atTop X, hsmall] with n hn hsmall'
  intro x hx hxQ
  let Q := cutoff n
  have hQ : 1 < Q := by linarith [cutoff_two_le n]
  have hQ0 := zero_lt_one.trans hQ
  have hx1 : 1 < x := (Real.one_lt_rpow hQ (by norm_num : (0:ℝ) < 9/10)).trans_le hx
  have hprimes := hX x (hn.trans hx)
  have hsmall2 := ((div_lt_iff₀ (Real.rpow_pos_of_pos hQ0 (3/50 : ℝ))).mp hsmall').le
  have hxpow : Q^(81 / 100 : ℝ) ≤ x^(9 / 10 : ℝ) := by
    calc
      Q^(81 / 100 : ℝ) = (Q^(9 / 10 : ℝ))^(9 / 10 : ℝ) := by
        rw [← Real.rpow_mul hQ0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) hx (by norm_num)
  have hsplit : Q^(81 / 100 : ℝ) = Q^(3 / 4 : ℝ) * Q^(3 / 50 : ℝ) := by
    rw [← Real.rpow_add hQ0]; norm_num
  have hmesh := mesh_le_cutoff_power n
  have hmesh0 : 0 ≤ Q^(3/4 : ℝ) := Real.rpow_nonneg hQ0.le _
  have hlogx : Real.log x ≤ Real.log Q := Real.log_le_log (zero_lt_one.trans hx1) hxQ
  have hcountR : 6*(n : ℝ)^3 ≤ c*x^(9 / 10 : ℝ) / Real.log x := by
    apply (le_div_iff₀ (Real.log_pos hx1)).2
    calc
      6*(n : ℝ)^3 * Real.log x ≤ 6 * (Q^(3/4:ℝ) * Real.log Q) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hmesh hlogx (Real.log_pos hx1).le hmesh0) (by norm_num)
      _ ≤ 6 * (Q^(3/4:ℝ) * ((c/6) * Q^(3/50:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall2 hmesh0) (by norm_num)
      _ = c * Q^(81 / 100 : ℝ) := by rw [hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxpow hc.le
  have hreal : (Nat.primeCounting' ⌈x - x^(9 / 10 : ℝ)⌉₊ : ℝ) +
      (2 * (3 * n ^ 3) : ℕ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- Separates the analytic peak-and-continuity argument from the cited prime
number theorem. The only window location requirement is x≥Q^0.9. -/
theorem powerWindows_of_reward_windows {d : ℝ} (hs : ShortIntervalCount)
    (hpeak : ∀ q : ℝ, 0 < q → q < d → ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      cutoff n^(9/10:ℝ) ≤ x ∧ x ≤ cutoff n ∧
      ∀ y : ℝ, x - x^(9/10:ℝ) ≤ y → y ≤ x → cutoff n ^ q ≤ reward y) :
    PowerWindows d := by
  intro q hq hd
  filter_upwards [hpeak q hq hd, eventually_enough_primes hs] with n hp hc
  obtain ⟨x, hx, hQ, hy⟩ := hp
  have hQ0 : 0 ≤ cutoff n := by linarith [cutoff_two_le n]
  exact ⟨x - x^(9/10:ℝ), x, (Real.rpow_nonneg hQ0 _).trans hx, hQ, hc x hx hQ, hy⟩

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
