import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import RiemannResearch.Analysis.MellinSmooth
import RiemannResearch.Analysis.MellinMobiusMean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.CompositeMellinWidths

/-!
# The signed coefficients of a rough divisor sum

Source: Note 487, the coefficient identity for the weight 1/d.
We work with finite sums, first using the identity on prime powers
and then Möbius inversion. No exchange of infinite series is needed.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def roughAF (W : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Coprime W then moebius n else 0, by simp⟩

theorem roughAF_apply (n W : ℕ) :
    roughAF W n = if n.Coprime W then moebius n else 0 := rfl

theorem roughAF_mult (W : ℕ) : IsMultiplicative (roughAF W) := by
  constructor
  · simp [roughAF_apply]
  · intro m n h
    simp only [roughAF_apply, Nat.coprime_mul_iff_left,
      isMultiplicative_moebius.map_mul_of_coprime h]
    split_ifs <;> simp_all

theorem smooth_mul_iff (P : Finset ℕ) (a b : ℕ) :
    smooth P (a*b) ↔ smooth P a ∧ smooth P b := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

theorem smooth_pow_iff (P : Finset ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    smooth P (p^k) ↔ p ∈ P := by
  refine ⟨fun h => h p hp (dvd_pow_self _ hk.ne'), fun h q hq hd => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

theorem wheel_mem {P : Finset ℕ} (h : ∀ q ∈ P, Nat.Prime q) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ P, q) ↔ p ∈ P := by
  refine ⟨fun hd => ?_, fun h => dvd_prod_of_mem (fun x => x) h⟩
  obtain ⟨q,hq,d⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp d]

open Classical in
def smoothInt (P : Finset ℕ) (n : ℕ) : ℤ := if smooth P n then 1 else 0

theorem rough_antiderivative (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, roughAF (∏ q ∈ P, q) d = smoothInt P n := by
  let W := ∏ q ∈ P, q
  have hmult := (roughAF_mult W).mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have hs : smooth P 1 := fun p hp hd => False.elim (hp.not_dvd_one hd)
    simp [smoothInt, hs, roughAF_apply]
  | prime_pow p k hp hk =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, smoothInt, smooth_pow_iff P hp hk]
    by_cases hm : p ∈ P
    · rw [if_pos hm, sum_range_succ']
      have h' (j : ℕ) : ¬ (p ^ (j + 1)).Coprime W := by
        intro h
        have hcp : p.Coprime W := h.of_dvd_left (dvd_pow_self _ (by omega))
        exact hp.coprime_iff_not_dvd.mp hcp ((wheel_mem hP hp).mpr hm)
      change (∑ j ∈ range k, roughAF W (p ^ (j + 1))) + roughAF W (p ^ 0) = 1
      simp [roughAF_apply, h']
    · rw [if_neg hm]
      have hcp : p.Coprime W := hp.coprime_iff_not_dvd.mpr (mt (wheel_mem hP hp).mp hm)
      have h' (j : ℕ) : (p^j).Coprime W := hcp.pow_left j
      change ∑ j ∈ range (k+1), roughAF W (p^j) = 0
      have he : ∀ j : ℕ, roughAF W (p ^ j) = moebius (p ^ j) := by
        intro j
        rw [roughAF_apply, if_pos (h' j)]
      simp only [he]
      rw [← Nat.sum_divisors_prime_pow hp, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
      have hne : p ^ k ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt hk.ne')
      exact ArithmeticFunction.one_apply_ne hne
  | coprime a b ha hb hab ha' hb' =>
    rw [hmult.map_mul_of_coprime hab, ha' (by omega), hb' (by omega)]
    have hiff := smooth_mul_iff P a b
    simp only [smoothInt]
    split_ifs <;> simp_all

/-- Regroup the Dirichlet convolution along the smooth coordinate. -/
theorem hyperbola (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ z ∈ n.divisorsAntidiagonal, f z) =
    ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / a), f (k,a) := by
  let I := Icc 1 N
  let A (a : ℕ) := (Icc 1 (N / a)).image fun k => (k,a)
  have dis : (↑I : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj =>
      h ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have dis' : (↑I : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨m,_,e⟩ := mem_image.mp hj
    exact h (congrArg Prod.snd e.symm)
  have eq : I.biUnion Nat.divisorsAntidiagonal = I.biUnion A := by
    ext ⟨k,a⟩
    constructor
    · intro h
      obtain ⟨n,hn,hd⟩ := mem_biUnion.mp h
      have hp : 0 < a := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)
      have hk : 0 < k := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
      have he : k*a ≤ N := (Nat.mem_divisorsAntidiagonal.mp hd).1.trans_le (mem_Icc.mp hn).2
      exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨hp, (Nat.le_mul_of_pos_left a hk).trans he⟩,
        mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,(Nat.le_div_iff_mul_le hp).mpr he⟩,rfl⟩⟩
    · intro h
      obtain ⟨b,hb,hA⟩ := mem_biUnion.mp h
      obtain ⟨m,hm,hma⟩ := mem_image.mp hA
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hma
      have hp : 0 < b := (mem_Icc.mp hb).1
      have hk : 0 < m := (mem_Icc.mp hm).1
      exact mem_biUnion.mpr ⟨m*b,mem_Icc.mpr ⟨Nat.mul_pos hk hp,
        (Nat.le_div_iff_mul_le hp).mp (mem_Icc.mp hm).2⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos hk hp).ne'⟩⟩
  rw [← sum_biUnion dis, eq, sum_biUnion dis']
  apply sum_congr rfl
  intro a _
  exact sum_image (f := f) (g := fun k => (k,a)) (fun _ _ _ _ h => (Prod.mk.inj h).1)

def ordinaryMean (N : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 N, (moebius k : ℝ) / k

def roughMean (P : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 N).filter (fun d => d.Coprime (∏ p ∈ P, p)), (moebius d : ℝ) / d

open Classical in
theorem rough_convolution (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q) (N : ℕ) :
    roughMean P N = ∑ a ∈ (Icc 1 N).filter (smooth P), ordinaryMean (N/a) / a := by
  let W := ∏ p ∈ P, p
  let f (z : ℕ × ℕ) : ℝ := ((moebius z.1 : ℝ) * (smoothInt P z.2 : ℝ)) / (z.1*z.2 : ℝ)
  have inv := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => roughAF W d) (g := smoothInt P)).mp (rough_antiderivative P hP)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ z ∈ n.divisorsAntidiagonal, f z := by
      rw [roughMean, sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have he := congrArg (fun u : ℤ => (u : ℝ)) (inv n (mem_Icc.mp hn).1)
      push_cast at he
      have hd : ∀ z ∈ n.divisorsAntidiagonal, f z =
          ((moebius z.1 : ℝ) * (smoothInt P z.2 : ℝ)) / n := by
        intro z hz
        unfold f
        rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hz).1]
      rw [sum_congr rfl hd, ← sum_div, he, roughAF_apply]
      unfold W
      split <;> simp_all
    _ = _ := by
      rw [hyperbola, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : smooth P a
      · rw [if_pos ha, ordinaryMean, sum_div]
        refine sum_congr rfl fun k _ => ?_
        simp only [f, smoothInt, if_pos ha, Int.cast_one, mul_one]
        ring
      · simp [f,smoothInt,ha]

open Filter
open scoped Topology

theorem cutoff_split {X a : ℕ} {Y : ℝ}
    (hY : Real.exp (Real.log X / 4) ≤ Y) (ha : a ∈ Icc 1 ⌊Y⌋₊) :
    Real.log X ≤ 8 * (6 + Real.log (⌊Y⌋₊ / a : ℕ)) ∨
      Real.log X / 8 ≤ Real.log a := by
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have haN := (mem_Icc.mp ha).2
  let u := ⌊Y⌋₊ / a
  have hu : 0 < u := Nat.div_pos haN ha0
  have hn : ⌊Y⌋₊ < (u+1)*a := by
    by_contra! h
    have h' := (Nat.le_div_iff_mul_le ha0).mpr h
    exact Nat.not_succ_le_self _ h'
  have hm : (⌊Y⌋₊ : ℝ) + 1 ≤ ((u : ℝ) + 1) * a := by exact_mod_cast hn
  have hpos : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hu1 : 1 ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u from hu)
  have he : Real.exp (Real.log X / 4) ≤ 2 * (u : ℝ) * a := by
    refine hY.trans ((Nat.lt_floor_add_one Y).le.trans (hm.trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have hl := Real.log_le_log (Real.exp_pos _) he
  have hpos' : 0 < (u : ℝ) := by linarith
  rw [Real.log_exp, Real.log_mul (by positivity) hpos.ne',
    Real.log_mul (by norm_num) hpos'.ne'] at hl
  change Real.log X ≤ 8 * (6 + Real.log u) ∨ _
  by_cases h : Real.log X ≤ 8 * (6 + Real.log u)
  · exact Or.inl h
  · right
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem tail_gain {X a k : ℕ} (hx : 0 < Real.log X)
    (hs : 8 * (k : ℝ) ≤ small X) (hs' : 1 ≤ small X)
    (ha : Real.log X / 8 ≤ Real.log a) :
    |Real.log X| ^ k ≤ Real.exp (Real.log a / (Real.log X / small X ^ 2)) := by
  have hp : 0 < small X := by linarith
  rw [abs_of_pos hx, ← Real.exp_log hx, ← Real.exp_nat_mul, Real.exp_le_exp]
  rw [Real.exp_log hx]
  change (k : ℝ) * small X ≤ _
  rw [div_div_eq_mul_div, le_div_iff₀ hx]
  calc
    _ ≤ (small X ^ 2 / 8) * Real.log X := by
      apply mul_le_mul_of_nonneg_right _ hx.le
      nlinarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (small X))]

theorem coefficient_control (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Y : ℝ, Real.exp (Real.log X / 4) ≤ Y →
    ∀ a ∈ Icc 1 ⌊Y⌋₊, |ordinaryMean (⌊Y⌋₊ / a) / a| * |Real.log X| ^ k ≤
      C * smoothWeight (Real.log X / small X ^ 2) a := by
  obtain ⟨B,hB,h⟩ := mobius_mean_shifted k
  obtain ⟨D,hD,d⟩ := mobius_mean_bound 0
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  filter_upwards [small_atTop.eventually (eventually_ge_atTop (8 * (k : ℝ))),
    small_atTop.eventually (eventually_ge_atTop 1),
    log_atTop_nat.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1]
    with X hs hs' hx h1
  intro Y hy a ha
  change 0 < Real.log X at hx
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have hu : 1 ≤ ⌊Y⌋₊ / a := Nat.div_pos (mem_Icc.mp ha).2 ha0
  have hz : 0 ≤ Real.log a / (Real.log X / small X ^ 2) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp ha).1)) (by positivity)
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a), div_mul_eq_mul_div,
    smoothWeight, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases cutoff_split hy ha with hsmall | hlarge
  · exact ((h X _ h1 hu hsmall).trans (le_add_of_nonneg_right hD)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hz))
  · have hD' : |ordinaryMean (⌊Y⌋₊ / a)| ≤ D := by
      simpa only [ordinaryMean, pow_zero, mul_one] using d _ hu
    exact mul_le_mul (hD'.trans (le_add_of_nonneg_left hB)) (tail_gain hx hs hs' hlarge)
      (by positivity) (by positivity)

open Classical in
theorem rough_uniform (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, Real.exp (Real.log X / 4) ≤ Y →
      |roughMean (wheelPrimes X) ⌊Y⌋₊| * |Real.log X| ^ k ≤ C * Real.log X := by
  obtain ⟨C,hC,h⟩ := coefficient_control k
  refine ⟨C * Real.exp 96, by positivity, ?_⟩
  filter_upwards [h, smooth_estimate] with X hv he
  intro Y hy
  rw [rough_convolution _ (fun p hp => (mem_filter.mp hp).2.1)]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he ⌊Y⌋₊) hC)
  rw [mul_sum]
  exact sum_le_sum fun a ha => hv Y hy a (mem_filter.mp ha).1

theorem rough_rapid {Y : ℕ → ℝ} (hy : ∀ᶠ X : ℕ in atTop,
    Real.exp (Real.log X / 4) ≤ Y X) :
    Rapid fun X => roughMean (wheelPrimes X) ⌊Y X⌋₊ := by
  intro k
  obtain ⟨C,_,h⟩ := rough_uniform (k+2)
  have hz : Tendsto (fun X : ℕ => C / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop_nat
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [hy,h,log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hyX hX hx
  change 0 < Real.log X at hx
  have h₁ := hX (Y X) hyX
  rw [abs_of_pos hx, pow_add] at h₁
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Real.log X| ^ k),
    abs_of_pos hx, le_div_iff₀ hx]
  apply le_of_mul_le_mul_right _ hx
  calc
    _ = |roughMean (wheelPrimes X) ⌊Y X⌋₊| * (Real.log X ^ k * Real.log X ^ 2) := by ring
    _ ≤ C * Real.log X := h₁

end RiemannResearch.Analysis.CompositeMellinTransfer
