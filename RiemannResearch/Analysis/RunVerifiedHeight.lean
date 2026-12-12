import RiemannResearch.Analysis.RunPrefixDensity
import Mathlib.Tactic.NormNum

/-!
# Converting a finite zero check into a bound on the density of prime overshoots

The hypothesis on zeros is explicit. The numerical specialization uses
the height in Platt and Trudgian, Bull. London Math. Soc. (2021),
https://doi.org/10.1112/blms.12460. Their interval calculation is external.
The conclusion is a fixed upper bound, not a vanishing-density theorem.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

def CheckedBelow (H : ℝ) : Prop :=
  ∀ z : ℂ, IsNontrivialZero z → 0 < z.im → z.im < H → z.re = 1 / 2

/-- Above the verified height, the Gaussian alone beats the horizontal
excess over b whenever the slope meets the height budget. -/
theorem rate_lt_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b)
    (hbudget : 2 * (j : ℝ) + 3 / 4 ≤ H ^ 2 + 4 * (j : ℝ) * b)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < b := by
  obtain ⟨hzero,hi,_⟩ := mem_cutoff.mp hz
  rcases lt_or_ge z.im H with h | h
  · have hr := hv z hzero hi h
    exact (rate_lt hj hz).trans_le (by rw [hr,sub_self]; exact hb)
  · have hp : 0 < j := by omega
    have hd : 0 < 4 * (j : ℝ) := by positivity
    have ht := hbudget.trans (add_le_add (pow_le_pow_left₀ hH h 2) le_rfl)
    obtain ⟨_,hl,hu⟩ := hzero
    unfold rate
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hd]
    nlinarith only [ht, mul_pos (sub_pos.mpr hu) (show 0 < 4*(j:ℝ)+z.re+1 by positivity)]

/-- Above the verified height, the Gaussian alone beats the worst
possible horizontal displacement for every slope in the budget. -/
theorem rate_neg_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    {j : ℕ} (hj : 4 ≤ j) (hbudget : 2 * (j : ℝ) + 3 / 4 ≤ H ^ 2)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 := by
  exact rate_lt_of_checked hH hv hj le_rfl (by simpa only [mul_zero,add_zero] using hbudget) hz

theorem prime_limit_of_neg_rates {j : ℕ} (hj : 4 ≤ j)
    (hneg : ∀ z ∈ modes j, rate j z < 0) :
    Tendsto (runReading j) atTop (𝓝 (1 / 2)) := by
  have hempty : leaders j 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact (hneg z hm).ne he
  have hz := leaders_approx (j := j) (d := 0) (fun z hm => (hneg z hm).le)
  simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,leadingWave,hempty,
    Finset.sum_empty,sub_zero] at hz
  simpa only [Pi.add_def,sub_add_cancel,add_zero] using (prime_comparison j hj).add hz

theorem prime_limit_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    {j : ℕ} (hj : 4 ≤ j) (hbudget : 2 * (j : ℝ) + 3 / 4 ≤ H ^ 2) :
    Tendsto (runReading j) atTop (𝓝 (1 / 2)) := by
  exact prime_limit_of_neg_rates hj (fun _ hz => rate_neg_of_checked hH hv hj hbudget hz)

/-- This is uniform over the starting point, after an unspecified
minimum length depending on the height and the desired error. -/
theorem fraction_of_checked {H : ℝ} (hH : 0 ≤ H) (hv : CheckedBelow H)
    (e : ℕ) (he : 2 * (3 + (e : ℝ)) + 3 / 4 ≤ H ^ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ a L : ℕ, K ≤ L →
      runFraction (fun n => sampled runMain n < sampled runPrimeSum n) a L ≤
        1 / ((2 : ℝ)^(2^e-1 : ℕ)) + ε := by
  refine prefix_fraction_eventual e ?_ ε hε
  intro j hj hje
  have hj' : (j : ℝ) ≤ 3 + e := by exact_mod_cast hje
  have hh := prime_limit_of_checked hH hv hj (by linarith only [hj',he])
  filter_upwards [hh.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  exact (runReading_nonneg_iff j t).mp ht.le

/-- Leave the huge exponent symbolic. The proof checks only the quadratic
slope budget. The height premise stays visible. -/
theorem fraction_of_platt_trudgian_height (hv : CheckedBelow 3000000000000)
    (e : ℕ) (he : e = 4499999999999999999999996) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ a L : ℕ, K ≤ L →
      runFraction (fun n => sampled runMain n < sampled runPrimeSum n) a L ≤
        1 / ((2 : ℝ)^(2^e-1 : ℕ)) + ε :=
  fraction_of_checked (by norm_num) hv e (by rw [he]; norm_num) ε hε

#print axioms rate_lt_of_checked
#print axioms rate_neg_of_checked
#print axioms fraction_of_checked
#print axioms fraction_of_platt_trudgian_height

end RiemannResearch.Analysis.PrimeRuns
