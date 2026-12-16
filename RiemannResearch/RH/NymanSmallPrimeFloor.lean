import RiemannResearch.RH.NymanCompositeFloor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A rational floor for two isolated small primes

Use fifteen distinct interactions with a prime in {2,3}. This yields
an explicit improvement for prime powers and for pairwise coprime
denominators, including repeated parameters grouped at a denominator.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

open Filter Topology

/-- A rational upper bound from the telescoping tail starting at four. -/
theorem jumpZeta_bounds : 1 ≤ jumpZeta ∧ jumpZeta ≤ 33 / 20 := by
  constructor
  · have h := jumpZeta_sum.summable.le_tsum 1 (fun i _ => by positivity)
    rw [jumpZeta_sum.tsum_eq] at h
    norm_num at h
    exact h
  · have partial_bound (n : ℕ) (hn : 4 ≤ n) :
        (∑ k ∈ Finset.range n, 1 / (k : ℝ) ^ 2) + 2 / (2 * (n : ℝ) - 1) ≤ 33 / 20 := by
      induction n, hn using Nat.le_induction with
      | base => norm_num [Finset.sum_range_succ]
      | succ n hn ih =>
        have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have h0 : (0 : ℝ) < n := by linarith
        have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
        have step : 1 / (n : ℝ) ^ 2 + 2 / (2 * (n : ℝ) + 1) ≤
            2 / (2 * (n : ℝ) - 1) := by
          apply (le_div_iff₀ h1).2
          field_simp
          linarith only []
        rw [Finset.sum_range_succ, Nat.cast_succ, show 2 * ((n : ℝ) + 1) - 1 =
          2 * (n : ℝ) + 1 by ring]
        linarith only [ih, step]
    apply le_of_tendsto jumpZeta_sum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (partial_bound n hn)
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))

private def smallSets : Finset (Finset ℕ) :=
  {{2, 3}, {2, 5}, {2, 7}, {3, 5}, {2, 11},
   {3, 7}, {2, 13}, {2, 3, 5}, {2, 17}, {3, 11},
   {2, 19}, {2, 3, 7}, {3, 13}, {2, 23}, {3, 17}}

set_option maxHeartbeats 800000 in
-- Kernel reduction checks primality and all fifteen cardinality tests.
private theorem small_sets_data :
    smallSets.Nonempty ∧
      ∀ F ∈ smallSets, (∀ p ∈ F, Nat.Prime p) ∧ 2 ≤ F.card ∧ (2 ∈ F ∨ 3 ∈ F) := by
  unfold smallSets
  decide

set_option maxHeartbeats 800000 in
-- Evaluate the fifteen products and their exact rational sum.
private theorem small_sets_mass : contrastMass smallSets = 24427 / 295680 := by
  simp (disch := decide) only [contrastMass, smallSets, contrastCost, Finset.sum_insert,
    Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton]
  norm_num

variable {ι : Type*} (S : Finset ι) (b d : ι → ℕ) (c : ι → ℂ)

/-- If the prime itself is absent, a two-point contrast works even in the
presence of arbitrarily many proper multiples of this prime. -/
theorem absent_prime_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    {p : ℕ} (hprime : Nat.Prime p) (hmiss : ∀ i ∈ S, d i ≠ p) :
    1 / (B * (2 * (1 + (p : ℝ) ^ 2) - 1) + 1) ≤
      ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  let g (k : ℕ) : ℝ := if k = 1 then 1 else if k = p then -(p : ℝ) ^ 2 else 0
  have h1 : g 1 = 1 := by simp [g]
  have hg : g p = -(p : ℝ) ^ 2 := by simp [g, hprime.ne_one]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have two (f : ℕ → ℝ) (hf : ∀ k, k ≠ 1 → k ≠ p → f k = 0) :
      HasSum f (f 1 + f p) := by
    have h : HasSum f (∑ k ∈ ({1, p} : Finset ℕ), f k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.1 hk.2
    simpa [Ne.symm hprime.ne_one] using h
  apply contrast_error_floor S b d c hB hb hp hc hcap h1
  · have z := two (fun k => g k / (k : ℝ) ^ 2) (fun k h t => by simp [g, h, t])
    simp only [h1, hg, Nat.cast_one, one_pow, div_one] at z
    rwa [show 1 + -(p : ℝ) ^ 2 / (p : ℝ) ^ 2 = 0 by field_simp <;> ring] at z
  · intro i hi
    have hd : d i ≠ 1 := (lt_of_le_of_lt (hb i hi) (hp i hi) : 1 < d i).ne'
    have hn : ¬d i ∣ p := by simp [Nat.dvd_prime hprime, hd, hmiss i hi]
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
    apply hz.congr_fun
    intro k
    by_cases h : k = 1
    · simp [h, hd]
    by_cases t : k = p
    · simp [t, hn]
    simp [g, t, h]
  · have z := two (fun k => (g k) ^ 2 / (k : ℝ) ^ 2) (fun k h t => by simp [g, h, t])
    simp only [h1, hg, Nat.cast_one, one_pow, div_one] at z
    rwa [show (-(p : ℝ) ^ 2) ^ 2 / (p : ℝ) ^ 2 = (p : ℝ) ^ 2 by field_simp] at z

/-- Each of 2 and 3, if present as a denominator, only divides prime-power
denominators. There are no restrictions on the other prime factors away from them. -/
theorem small_prime_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    (hiso : ∀ j ∈ S, (d j = 2 ∨ d j = 3) → ∀ i ∈ S, d j ∣ d i →
      (d i).primeFactors.card ≤ 1) :
    1 / (39 * B + 1) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  have hpos : 0 < B := by linarith
  by_cases h2 : ∀ i ∈ S, d i ≠ 2
  · refine le_trans ?_ (absent_prime_floor S b d c hB hb hp hc hcap Nat.prime_two h2)
    apply one_div_le_one_div_of_le <;> norm_num <;> linarith
  by_cases h3 : ∀ i ∈ S, d i ≠ 3
  · refine le_trans ?_ (absent_prime_floor S b d c hB hb hp hc hcap Nat.prime_three h3)
    apply one_div_le_one_div_of_le <;> norm_num <;> linarith
  push Not at h2 h3
  obtain ⟨j, hj, hj2⟩ := h2
  obtain ⟨k, hk, hk3⟩ := h3
  have miss (F) (hF : F ∈ smallSets) (i) (hi : i ∈ S) : ∃ p ∈ F, ¬ p ∣ d i := by
    obtain ⟨hpr, hcard, hor⟩ := small_sets_data.2 F hF
    by_contra! hall
    have sub : F ⊆ (d i).primeFactors := fun p h =>
      Nat.mem_primeFactors.mpr ⟨hpr p h, hall p h, ((hb i hi).trans (hp i hi)).ne'⟩
    have hlow := hcard.trans (Finset.card_le_card sub)
    have hu : (d i).primeFactors.card ≤ 1 := by
      rcases hor with hf | hf
      · exact hiso j hj (.inl hj2) i hi (hj2.symm ▸ hall 2 hf)
      · exact hiso k hk (.inr hk3) i hi (hk3.symm ▸ hall 3 hf)
    omega
  have he := multi_contrast_floor S b d c hB hb hp hc hcap small_sets_data.1
    (fun F hf => (small_sets_data.2 F hf).1)
    (fun F hf => Finset.card_pos.mp (by have := (small_sets_data.2 F hf).2.1; omega)) miss
  rw [small_sets_mass] at he
  obtain ⟨hlo, hup⟩ := jumpZeta_bounds
  refine le_trans (one_div_le_one_div_of_le ?_ ?_) he
  · have hz : 0 < 2 * (jumpZeta / (24427 / 295680)) - 1 := by linarith
    positivity
  · have hz : 2 * (jumpZeta / (24427 / 295680)) - 1 ≤ 39 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hz hpos.le]

/-- Distinct denominators are pairwise coprime. Repeated denominators are allowed. -/
theorem coprime_all_integer_floor {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hcap : ∀ i ∈ S, (b i : ℝ) ≤ B)
    (hpair : ∀ j ∈ S, ∀ i ∈ S, d j ≠ d i → (d j).Coprime (d i)) :
    1 / (39 * B + 1) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  apply small_prime_floor S b d c hB hb hp hc hcap
  intro j hj hjp i hi hdiv
  by_cases eq : d j = d i
  · rw [← eq]
    have hpr : Nat.Prime (d j) := by
      rcases hjp with he | he
      · rw [he]; exact Nat.prime_two
      · rw [he]; exact Nat.prime_three
    have sub : (d j).primeFactors ⊆ {d j} := by
      intro p hp'
      obtain ⟨hpr', hd', _⟩ := Nat.mem_primeFactors.mp hp'
      exact Finset.mem_singleton.mpr (((Nat.dvd_prime hpr).mp hd').resolve_left hpr'.ne_one)
    simpa using Finset.card_le_card sub
  have he : Nat.gcd (d j) (d i) = 1 := hpair j hj i hi eq
  rw [Nat.gcd_eq_left hdiv] at he
  omega

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.jumpZeta_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jumpZeta_bounds

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.absent_prime_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absent_prime_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.small_prime_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms small_prime_floor

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.coprime_all_integer_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coprime_all_integer_floor

end RiemannResearch.RH.Burnol.ContinuousNyman
