import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An arithmetic obstruction to the degree in Conjecture 9

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, §3, pp. 17–18,
subtract the degree times x. Both ζ and the primitive character of conductor
four have degree one. Even simultaneous square-root bounds with that common
main term force convergence of the divergent Dirichlet sum on 3 mod 4.
This test needs neither RH nor a prime number theorem.
-/

noncomputable section

namespace FSZSelberg

open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- The coefficients Λ(n)χ₄(n), with the two unit classes written explicitly. -/
def twistFour (n : ℕ) : ℝ :=
  residueClass (1 : ZMod 4) n - residueClass (-1 : ZMod 4) n

/-- The integer, ε = 1/8, unit-constant weakening of the printed estimate
for a degree-one function with logarithmic derivative coefficients f. -/
def weakNine (f : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → y ^ 8 ≤ x ^ 7 →
    |(∑ n ∈ Ioc x (x + y), f n) - (y : ℝ)| ≤ Real.sqrt (x : ℝ)

private theorem quartic_length {k : ℕ} (hk : 225 ≤ k) :
    ((k + 1) ^ 4 - k ^ 4) ^ 8 ≤ (k ^ 4) ^ 7 := by
  have hk' : 0 < k := by omega
  have hk₂ : k ≤ k ^ 3 := by
    simpa using Nat.pow_le_pow_right hk' (by decide : 1 ≤ 3)
  have hk₃ := Nat.pow_le_pow_right hk' (by decide : 2 ≤ 3)
  have h : (k + 1) ^ 4 - k ^ 4 ≤ 15 * k ^ 3 := by
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  calc
    _ ≤ (15 * k ^ 3) ^ 8 := Nat.pow_le_pow_left h 8
    _ = 225 ^ 4 * k ^ 24 := by ring
    _ ≤ k ^ 4 * k ^ 24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 4)
    _ = _ := by ring

theorem quartic_test {f : ℕ → ℝ} (h : weakNine f) :
    ∃ K : ℕ, ∀ k ≥ K,
      |(∑ n ∈ Ioc (k ^ 4) ((k + 1) ^ 4), f n) - (((k + 1) ^ 4 - k ^ 4 : ℕ) : ℝ)| ≤
        (k : ℝ) ^ 2 := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N + 225, fun k hk => ?_⟩
  have hpow : k ≤ k ^ 4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 4)
  have hh := hN (k ^ 4) ((k + 1) ^ 4 - k ^ 4) (by omega) (quartic_length (by omega))
  rw [Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ k) 4)] at hh
  have hs : Real.sqrt ((k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rwa [hs] at hh

private def primeMass (n : ℕ) : ℝ :=
  (if n.Prime then residueClass (-1 : ZMod 4) n else 0) / (n : ℝ)

private theorem primeMass_nonneg (n : ℕ) : 0 ≤ primeMass n := by
  unfold primeMass
  split
  · exact div_nonneg (residueClass_nonneg _ _) (by positivity)
  · simp

/-- Any quartic block with small excess mass has a telescoping bound for its
Dirichlet sum. -/
private theorem primeMass_block {k : ℕ} (hk : 1 ≤ k)
    (h : (∑ n ∈ Ioc (k ^ 4) ((k + 1) ^ 4), (vonMangoldt n - twistFour n)) ≤ 2 * (k : ℝ) ^ 2) :
    (∑ n ∈ Ioc (k ^ 4) ((k + 1) ^ 4), primeMass n) ≤ 4 / (k : ℝ) - 4 / ((k : ℝ) + 1) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  calc
    _ ≤ ∑ n ∈ Ioc (k ^ 4) ((k + 1) ^ 4), (vonMangoldt n - twistFour n) / (k : ℝ) ^ 4 := by
      refine sum_le_sum fun n hn => ?_
      have hn' : (k : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1.le
      have hh : residueClass (-1 : ZMod 4) n ≤ vonMangoldt n - twistFour n := by
        unfold twistFour
        linarith [residueClass_le (1 : ZMod 4) n]
      unfold primeMass
      split
      · exact div_le_div₀ (le_trans (residueClass_nonneg _ _) hh) hh (by positivity) hn'
      · rw [zero_div]
        exact div_nonneg (le_trans (residueClass_nonneg _ _) hh) (by positivity)
    _ ≤ (2 * (k : ℝ) ^ 2) / (k : ℝ) ^ 4 := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith

/-- The two explicit degree-one estimates cannot simultaneously hold. -/
theorem not_both_weakNine : ¬ (weakNine vonMangoldt ∧ weakNine twistFour) := by
  rintro ⟨hz, hc⟩
  obtain ⟨A, hA⟩ := quartic_test hz
  obtain ⟨B, hB⟩ := quartic_test hc
  let K := A + B + 1
  let P (k : ℕ) := ∑ n ∈ range (k ^ 4 + 1), primeMass n
  have step : ∀ k ≥ K, P (k + 1) + 4 / ((k + 1 : ℕ) : ℝ) ≤ P k + 4 / (k : ℝ) := by
    intro k hk
    have h1 : 1 ≤ k := by unfold K at hk; omega
    have hblock := primeMass_block h1 (by
      rw [sum_sub_distrib]
      linarith [(abs_le.mp (hA k (by unfold K at hk; omega))).2,
        (abs_le.mp (hB k (by unfold K at hk; omega))).1])
    have hu : range ((k + 1) ^ 4 + 1) = range (k ^ 4 + 1) ∪ Ioc (k ^ 4) ((k + 1) ^ 4) := by
      have hs : k ^ 4 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ k) 4
      ext n
      simp only [mem_range, mem_union, mem_Ioc]
      omega
    have hd : Disjoint (range (k ^ 4 + 1)) (Ioc (k ^ 4) ((k + 1) ^ 4)) := by
      rw [disjoint_left]
      intro n hn hn'
      have hn₀ := mem_range.mp hn
      have hn₁ := (mem_Ioc.mp hn').1
      omega
    unfold P
    rw [hu, sum_union hd, Nat.cast_add, Nat.cast_one]
    linarith
  have bound : ∀ k ≥ K, P k + 4 / (k : ℝ) ≤ P K + 4 / (K : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (step k hk).trans ih
  have hs : Summable primeMass := by
    refine summable_of_sum_range_le (c := P K + 4 / (K : ℝ)) primeMass_nonneg ?_
    intro N
    have hk : 0 < N + K := by unfold K; omega
    have hpow : N + K ≤ (N + K) ^ 4 := by
      simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 4)
    calc
      _ ≤ P (N + K) := sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : N ≤ (N + K) ^ 4 + 1)) (fun n _ _ => primeMass_nonneg n)
      _ ≤ P (N + K) + 4 / ((N + K : ℕ) : ℝ) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := bound _ (by omega)
  exact not_summable_residueClass_prime_div (show IsUnit (-1 : ZMod 4) from isUnit_one.neg) hs

end FSZSelberg

end

noncomputable section

namespace FSZSelberg

open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

/-- One-sided lower estimate tested only at x=k⁴ and at lengths up to
the next fourth power. The tolerated shortfall is k³ = x^(3/4). -/
def quarticLower (f : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, ∀ y : ℕ, y ≤ (k + 1) ^ 4 - k ^ 4 →
    (y : ℝ) - (k : ℝ) ^ 3 ≤ ∑ n ∈ Ioc (k ^ 4) (k ^ 4 + y), f n

theorem weakNine.toQuarticLower {f : ℕ → ℝ} (h : weakNine f) : quarticLower f := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N + 225, fun k hk y hy => ?_⟩
  have hpow : k ≤ k ^ 4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 4)
  have hlen := (Nat.pow_le_pow_left hy 8).trans (quartic_length (by omega))
  have hf := (abs_le.mp (hN (k ^ 4) y (by omega) hlen)).1
  have hs : Real.sqrt ((k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [hs] at hf
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith only [hf, mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg (k : ℝ))]

/-- Any coefficients satisfying the degree-one bound have cumulative mass
at least half the length, up to one fixed additive error. -/
theorem quartic_lower_prefix {f : ℕ → ℝ} (h : quarticLower f) :
    ∃ C : ℝ, ∀ n : ℕ, 0 ≤ C + ∑ i ∈ range n, (2 * f (i + 1) - 1) := by
  obtain ⟨N,hN⟩ := h
  let K := N + 225
  let g (n : ℕ) := 2 * f n - 1
  let P (n : ℕ) := ∑ i ∈ range n, g (i + 1)
  have inc : ∀ k ≥ K, ∀ y : ℕ, y ≤ (k + 1) ^ 4 - k ^ 4 →
      P (k ^ 4) + y - 2 * (k : ℝ) ^ 3 ≤ P (k ^ 4 + y) := by
    intro k hk y hy
    have hf := hN k (by unfold K at hk; omega) y hy
    have hu : range (k ^ 4 + y + 1) = range (k ^ 4 + 1) ∪ Ioc (k ^ 4) (k ^ 4 + y) := by
      ext n
      simp only [mem_range, mem_union, mem_Ioc]
      omega
    have hd : Disjoint (range (k ^ 4 + 1)) (Ioc (k ^ 4) (k ^ 4 + y)) := by
      rw [disjoint_left]
      intro n hn hn'
      have hn₀ := mem_range.mp hn
      have hn₁ := (mem_Ioc.mp hn').1
      omega
    have he : (∑ i ∈ range (k ^ 4 + y + 1), g i) =
        (∑ i ∈ range (k ^ 4 + 1), g i) + ∑ i ∈ Ioc (k ^ 4) (k ^ 4 + y), g i := by
      rw [hu, sum_union hd]
    rw [sum_range_succ', sum_range_succ'] at he
    have hsum : (∑ i ∈ Ioc (k ^ 4) (k ^ 4 + y), g i) =
        2 * (∑ i ∈ Ioc (k ^ 4) (k ^ 4 + y), f i) - y := by
      simp [g, sum_sub_distrib, ← mul_sum, Nat.card_Ioc]
    rw [hsum] at he
    unfold P
    linarith
  let C := (∑ i ∈ range (K ^ 4), |g (i + 1)|) + 2 * (K : ℝ) ^ 3
  have small : ∀ n ≤ K ^ 4, 2 * (K : ℝ) ^ 3 ≤ C + P n := by
    intro n hn
    have hh := (abs_sum_le_sum_abs (fun i => g (i + 1)) (range n)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _))
    unfold C P
    linarith [(abs_le.mp hh).1]
  have anchor : ∀ k ≥ K, 2 * (k : ℝ) ^ 3 ≤ C + P (k ^ 4) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact small _ le_rfl
    | succ k hk ih =>
      have hx := inc k hk ((k + 1) ^ 4 - k ^ 4) le_rfl
      have hle := Nat.pow_le_pow_left (Nat.le_succ k) 4
      rw [Nat.add_sub_of_le hle, Nat.cast_sub hle] at hx
      push_cast at hx ⊢
      have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by unfold K at hk; omega)
      nlinarith only [hx, ih, hk2, mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (k : ℝ)),
        sq_nonneg ((k : ℝ) - 1)]
  have cover : ∀ k ≥ K, ∀ n ≤ k ^ 4, 0 ≤ C + P n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun n hn => (show 0 ≤ 2 * (K : ℝ) ^ 3 by positivity).trans (small n hn)
    | succ k hk ih =>
      intro n hn
      rcases le_total n (k ^ 4) with h₁|h₁
      · exact ih n h₁
      have hx := inc k hk (n - k ^ 4) (Nat.sub_le_sub_right hn _)
      rw [Nat.add_sub_of_le h₁] at hx
      linarith [anchor k hk, Nat.cast_nonneg (α := ℝ) (n - k ^ 4)]
  refine ⟨C, fun n => ?_⟩
  have hn : n + K ≤ (n + K) ^ 4 := by
    simpa using Nat.pow_le_pow_right (by unfold K; omega : 0 < n + K) (by decide : 1 ≤ 4)
  exact cover (n + K) (by omega) n (by omega)

theorem lower_prefix {f : ℕ → ℝ} (h : weakNine f) :
    ∃ C : ℝ, ∀ n : ℕ, 0 ≤ C + ∑ i ∈ range n, (2 * f (i + 1) - 1) :=
  quartic_lower_prefix h.toQuarticLower

/-- Finite Abel summation in a form that only needs a lower bound for
cumulative sums. -/
private theorem weighted_lower {g w : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, 0 ≤ C + ∑ i ∈ range n, g i)
    (hw : Antitone w) (hp : ∀ i, 0 ≤ w i) (n : ℕ) :
    0 ≤ C * w 0 + ∑ i ∈ range n, g i * w i := by
  have aux : ∀ m : ℕ, (C + ∑ i ∈ range m, g i) * w m ≤
      C * w 0 + ∑ i ∈ range m, g i * w i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      apply le_trans (mul_le_mul_of_nonneg_left (hw (Nat.le_succ m)) (h (m + 1)))
      rw [sum_range_succ, sum_range_succ, ← add_assoc, add_mul]
      linarith
  exact (mul_nonneg (h n) (hp n)).trans (aux n)

private def reg (a : ZMod 4) (x : ℝ) : ℝ := (LFunctionResidueClassAux a x).re

open Complex LSeries in
private theorem residue_limit {a : ZMod 4} (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, residueClass a (i + 1) / ((i : ℝ) + 1) ^ x)
      atTop (𝓝 (reg a x + ((4 : ℕ).totient : ℝ)⁻¹ / (x - 1))) := by
  have hs : Summable fun i : ℕ => residueClass a i / (i : ℝ) ^ x :=
    summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx))
  have he : (∑' i : ℕ, residueClass a i / (i : ℝ) ^ x) =
      reg a x + ((4 : ℕ).totient : ℝ)⁻¹ / (x - 1) := by
    apply ofReal_injective
    unfold reg
    rw [ofReal_add, ← LFunctionResidueClassAux_real ha hx, eqOn_LFunctionResidueClassAux ha hx]
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_inv, ofReal_sub, ofReal_one, sub_add_cancel, LSeries, term]
    refine tsum_congr fun n => ?_
    by_cases h : n = 0
    · simp [h]
    · simp [h]
  rw [← he]
  simpa only [Function.comp_def, sum_range_succ', residueClass_apply_zero, zero_div, add_zero,
    Nat.cast_add, Nat.cast_one] using hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem four_limit {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, twistFour (i + 1) / ((i : ℝ) + 1) ^ x)
      atTop (𝓝 (reg 1 x - reg (-1) x)) := by
  simpa only [twistFour, sub_div, sum_sub_distrib, add_sub_add_right_eq_sub] using
    (residue_limit (a := 1) isUnit_one hx).sub (residue_limit (a := -1) isUnit_one.neg hx)

private theorem harmonic_bound {C : ℝ}
    (h : ∀ n : ℕ, 0 ≤ C + ∑ i ∈ range n, (2 * twistFour (i + 1) - 1))
    (m : ℕ) {x : ℝ} (hx : 1 < x) :
    (∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ x) ≤ C + 2 * (reg 1 x - reg (-1) x) := by
  let w (i : ℕ) := 1 / ((i : ℝ) + 1) ^ x
  have hw : Antitone w := by
    intro i j hij
    unfold w
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        (by linarith))
  have hp : ∀ i, 0 ≤ w i := by intro i; unfold w; positivity
  refine ge_of_tendsto (tendsto_const_nhds.add
    (tendsto_const_nhds.mul (four_limit hx))) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have ht := weighted_lower h hw hp n
  have hstep : (∑ i ∈ range m, w i) ≤ ∑ i ∈ range n, w i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => hp i)
  have nz : w 0 = 1 := by simp [w]
  rw [nz, mul_one] at ht
  simp only [w, mul_one_div, sub_div, mul_div_assoc, sum_sub_distrib, ← mul_sum] at ht
  unfold w at hstep
  linarith

private theorem reg_cont (a : ZMod 4) :
    Tendsto (reg a) (𝓝[>] (1 : ℝ)) (𝓝 (reg a 1)) := by
  have hc : ContinuousOn (reg a) (Set.Ici 1) :=
    (Complex.continuous_re.comp_continuousOn (continuousOn_LFunctionResidueClassAux a)).comp
      Complex.continuous_ofReal.continuousOn (fun _ hx => hx)
  exact (hc 1 (by simp)).mono Set.Ioi_subset_Ici_self

/-- The estimate fails specifically for the quadratic character modulo four.
The two equal residues cancel and the remaining Dirichlet series stays bounded
at one, whereas a positive linear main term would force harmonic divergence. -/
theorem not_quarticLower_twistFour : ¬ quarticLower twistFour := by
  intro h
  obtain ⟨C, hC⟩ := quartic_lower_prefix h
  obtain ⟨m,hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (C + 2 * (reg 1 1 - reg (-1) 1)))).exists
  have hct : Continuous (fun x : ℝ => ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ x) := by
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.div (Real.continuous_const_rpow (by positivity)) (fun _ => by positivity))
  have hlim := hct.continuousAt (x := (1 : ℝ)) |>.continuousWithinAt (s := Set.Ioi 1)
  have hbound : (∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ (1 : ℝ)) ≤
      C + 2 * (reg 1 1 - reg (-1) 1) := by
    refine le_of_tendsto_of_tendsto hlim (tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((reg_cont 1).sub (reg_cont (-1))))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact harmonic_bound hC m hx
  simp only [Real.rpow_one] at hbound
  exact (not_le.mpr hm) hbound

/-- Infinitely often, the shortfall already exceeds x^(3/4) at x=k⁴.
The window belongs to the ε=1/8 range. -/
theorem quartic_shortfall (N : ℕ) :
    ∃ k ≥ N, ∃ y : ℕ, y ≤ (k + 1) ^ 4 - k ^ 4 ∧ y ^ 8 ≤ (k ^ 4) ^ 7 ∧
      (∑ n ∈ Ioc (k ^ 4) (k ^ 4 + y), twistFour n) < (y : ℝ) - (k : ℝ) ^ 3 := by
  by_contra h
  apply not_quarticLower_twistFour
  refine ⟨N + 225, fun k hk y hy => le_of_not_gt (fun hlt => ?_)⟩
  exact h ⟨k, by omega, y, hy, (Nat.pow_le_pow_left hy 8).trans
    (quartic_length (by omega)), hlt⟩

theorem not_weakNine_twistFour : ¬ weakNine twistFour :=
  fun h => not_quarticLower_twistFour h.toQuarticLower

end FSZSelberg

end

noncomputable section
namespace FSZSelberg

open Finset Filter

/-- The degree-one specialization of the displayed G_F on page 17. -/
def degreeOneG (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) - x

/-- The real, uniform, degree-one version of FSZ Conjecture 9 as printed. -/
def printedNine (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, 0 ≤ y → y ≤ x ^ (1 - ε) →
      |degreeOneG f (x + y) - degreeOneG f x| ≤ δ * (Real.sqrt x / Real.log (Real.log x))

theorem printedNine.toWeak {f : ℕ → ℝ} (h : printedNine f) : weakNine f := by
  have htest := tendsto_natCast_atTop_atTop.eventually
    (h (1 / 8) (by norm_num) 1 (by norm_num))
  have hlog := tendsto_natCast_atTop_atTop.eventually
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (htest.and hlog)
  refine ⟨N, fun x y hx hy => ?_⟩
  have len : (y : ℝ) ≤ (x : ℝ) ^ (1 - (1 : ℝ) / 8) := by
    calc
      (y : ℝ) = ((y : ℝ) ^ 8) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg y)]
        norm_num
      _ ≤ ((x : ℝ) ^ 7) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg x)]
        congr 1
        norm_num
  have hd : Disjoint (Ioc 0 x) (Ioc x (x + y)) := by
    rw [disjoint_left]
    exact fun _ hi hj => (not_lt.mpr (mem_Ioc.mp hi).2) (mem_Ioc.mp hj).1
  have hu : Ioc 0 (x + y) = Ioc 0 x ∪ Ioc x (x + y) := by
    ext i
    simp only [mem_union, mem_Ioc]
    omega
  have he : degreeOneG f ((x : ℝ) + y) - degreeOneG f x =
      (∑ n ∈ Ioc x (x + y), f n) - (y : ℝ) := by
    unfold degreeOneG
    rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, hu, sum_union hd, Nat.cast_add]
    ring
  rw [← he]
  apply le_trans ((hN x hx).1 y (by positivity) len)
  rw [one_mul]
  exact div_le_self (Real.sqrt_nonneg _) (hN x hx).2

theorem not_printedNine_twistFour : ¬ printedNine twistFour :=
  fun h => not_weakNine_twistFour h.toWeak

end FSZSelberg

end

noncomputable section
namespace FSZSelberg
open DirichletCharacter ArithmeticFunction

theorem chiFour_primitive : DirichletCharacter.IsPrimitive (R := ℤ) (n := 4) ZMod.χ₄ := by
  let χ : DirichletCharacter ℤ 4 := ZMod.χ₄
  have h2 : ¬ FactorsThrough χ 2 := by
    rintro ⟨hd, ψ, he⟩
    have hv : χ ((-1 : ℤ) : ZMod 4) = -1 := by unfold χ; decide
    have hc : IsCoprime (-1 : ℤ) ((4 : ℕ) : ℤ) := ⟨-1, 0, by norm_num⟩
    rw [he, changeLevel_eq_cast_of_dvd' ψ hd hc,
      show ((-1 : ℤ) : ZMod 2) = 1 by decide, map_one] at hv
    norm_num at hv
  have hdiv := conductor_dvd_level χ
  have hclass (n : ℕ) (h : n ∣ 4) : n = 4 ∨ n ∣ 2 := by
    have hn := Nat.le_of_dvd (by decide : 0 < 4) h
    exact (show ∀ m : Fin 5, m.val ∣ 4 → m.val = 4 ∨ m.val ∣ 2 by decide) ⟨n,by omega⟩ h
  rcases hclass _ hdiv with h|h
  · exact h
  · exact False.elim (h2 ((factorsThrough_conductor χ).mono χ h (by decide)))

theorem twistFour_eq (n : ℕ) :
    twistFour n = (ZMod.χ₄ n : ℝ) * vonMangoldt n := by
  have he : ∀ x : ZMod 4, ZMod.χ₄ x =
      (if x = 1 then (1 : ℤ) else 0) - (if x = -1 then (1 : ℤ) else 0) := by decide
  rw [he]
  simp only [twistFour, vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> norm_num

theorem primitive_mod_four_counterexample :
    DirichletCharacter.IsPrimitive (R := ℤ) (n := 4) ZMod.χ₄ ∧
      ¬ printedNine (fun n => (ZMod.χ₄ n : ℝ) * vonMangoldt n) := by
  refine ⟨chiFour_primitive, ?_⟩
  simpa only [← twistFour_eq] using not_printedNine_twistFour

end FSZSelberg

end

noncomputable section
namespace FSZSelberg
open Finset

/-- Even a unit-constant version of the proposed conclusion of Theorem 8
fails at degree one with the displayed centering. This asserts nothing
about whether the other hypotheses of that implication hold. -/
theorem no_converse_estimate :
    ¬ ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → y ^ 8 ≤ x ^ 7 →
      |(∑ n ∈ Ioc x (x + y), twistFour n) - (y : ℝ)| ≤ Real.sqrt (x : ℝ) * Real.log x := by
  rintro ⟨N,h⟩
  obtain ⟨k,hk,y,_,hy,hs⟩ := quartic_shortfall (N + 64)
  have hk64 : 64 ≤ (k : ℝ) := by exact_mod_cast (show 64 ≤ k by omega)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hr := Real.sq_sqrt hk0.le
  have hr8 : 8 ≤ Real.sqrt (k : ℝ) := by
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
  rw [Real.log_sqrt hk0.le] at hl
  have hb : 4 * Real.log (k : ℝ) ≤ k := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr8) (Real.sqrt_nonneg (k : ℝ))]
  have hpow : k ≤ k ^ 4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 4)
  have hh := (abs_le.mp (h (k ^ 4) y (by omega) hy)).1
  have he : Real.sqrt ((k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [he, Nat.cast_pow, Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hs, hh, mul_le_mul_of_nonneg_left hb (sq_nonneg (k : ℝ))]

end FSZSelberg

end
