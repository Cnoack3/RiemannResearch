import RiemannResearch.Analysis.FMZSignedDivisor
import RiemannResearch.Analysis.FMZPrimeFilter
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.IsPrimePow

/-!
# Cancellation on partners with separated divisors

Use the actual prime starts in (X,2X]. A nontrivial low part u collects all
divisors up to exp b and itself lies below exp a. On this class the full signed
proper-divisor sum collapses to a difference of two von Mangoldt values.
-/
noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
open RiemannResearch.Analysis.FMZPrimeBlocks
namespace RiemannResearch.Analysis.FMZArcMargin.Divisor

def LowPart (a b : ℝ) (m u : ℕ) : Prop :=
  1 < u ∧ u ∣ m ∧ Real.log u ≤ a ∧
    ∀ d : ℕ, d ∣ m → Real.log d ≤ b → d ∣ u

theorem mu_total {u : ℕ} (hu : 1 < u) : ∑ d ∈ u.divisors, (μ d : ℝ) = 0 := by
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta]
  simp [ne_of_gt hu]

theorem short_full {u : ℕ} {s : ℝ} (hu : 1 < u) (hs : Real.log u ≤ s) :
    shortSum s u = Λ u := by
  have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := u)
  simp only [ArithmeticFunction.log_apply] at hlog
  calc
    _ = ∑ d ∈ u.divisors, (μ d : ℝ) * (s - Real.log d) := by
      refine sum_congr rfl fun d hd => ?_
      have hd' : Real.log d ≤ Real.log u := Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
        (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)))
      unfold ramp
      rw [max_eq_left (sub_nonneg.mpr (hd'.trans hs))]
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, mu_total hu, hlog]
      ring

theorem low_short {a b s : ℝ} {m u : ℕ} (hm : 1 < m) (hu : LowPart a b m u)
    (ha : a ≤ s) (hb : s ≤ b) : shortSum s m = Λ u := by
  rw [← short_full hu.1 (hu.2.2.1.trans ha)]
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd (by omega) hu.2.1) ?_
  intro d hd hn
  have hlt : b < Real.log d := lt_of_not_ge fun hl =>
    hn (Nat.mem_divisors.mpr ⟨hu.2.2.2 d (Nat.dvd_of_mem_divisors hd) hl,ne_of_gt
      (show 0 < u from Nat.zero_lt_of_lt hu.1)⟩)
  unfold ramp
  rw [max_eq_right (by linarith : s - Real.log d ≤ 0),mul_zero]

theorem low_exact {a b : ℝ} {m u : ℕ} (hm : 1 < m) (hu : LowPart a b m u)
    (hab : a ≤ b) : residual a b m = Λ m - Λ u := by
  have h := decompose a b hm
  unfold model at h
  rw [low_short hm hu hab le_rfl, low_short hm hu le_rfl hab] at h
  simpa using (eq_sub_iff_add_eq.mpr (show residual a b m + Λ u = Λ m by simpa using h))

theorem mixed_zero {a b : ℝ} {m u : ℕ} (hm : 1 < m) (hu : LowPart a b m u)
    (hab : a ≤ b) (hmix : ¬ IsPrimePow u) : residual a b m = 0 := by
  have hn : ¬ IsPrimePow m := fun h => hmix (h.dvd hu.2.1 hu.1.ne')
  rw [low_exact hm hu hab,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hmix,sub_self]

theorem prime_power_value {q u : ℕ} (hq : q.Prime) (hd : q ∣ u) (hp : IsPrimePow u) :
    Λ u = Real.log q := by
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff u).mp hp
  have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp (hq.dvd_of_dvd_pow hd)
  rw [he,ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp']

/-- Both signs have already been combined before this bound is taken. -/
theorem low_range {a b : ℝ} {m u : ℕ} (hm : 1 < m) (hu : LowPart a b m u)
    (hab : a ≤ b) : -Λ u ≤ residual a b m ∧ residual a b m ≤ 0 := by
  rw [low_exact hm hu hab]
  have hm0 := ArithmeticFunction.vonMangoldt_nonneg (n := m)
  constructor
  · linarith
  by_cases hp : IsPrimePow m
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hu.1.ne'
    rw [prime_power_value hq (hd.trans hu.2.1) hp,
      prime_power_value hq hd (hp.dvd hu.2.1 hu.1.ne'),sub_self]
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
  linarith [ArithmeticFunction.vonMangoldt_nonneg (n := u)]

def Peel (a b : ℝ) (K m : ℕ) : Prop :=
  ∃ u, LowPart a b m u ∧ Λ u ≤ Real.log (K+1:ℕ)

open Classical in
def removed (a b : ℝ) (K m : ℕ) : ℝ :=
  if Peel a b K m then residual a b m else 0

theorem removed_le {a b : ℝ} {m : ℕ} (hm : 1 < m) (hab : a ≤ b) (K : ℕ) :
    |removed a b K m| ≤ Real.log (K+1:ℕ) := by
  unfold removed
  split
  · next hp =>
      obtain ⟨u,hu,hk⟩ := hp
      obtain ⟨h1,h2⟩ := low_range hm hu hab
      rw [abs_of_nonpos h2]
      linarith
  rw [abs_zero]
  exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos K)

theorem removed_zero {a b : ℝ} {m K q : ℕ} (hm : 1 < m) (hab : a ≤ b)
    (hq : q.Prime) (hd : q ∣ m) (hk : K + 1 < q) (hb : Real.log q ≤ b) :
    removed a b K m = 0 := by
  unfold removed
  split
  · next hp =>
      obtain ⟨u,hu,hl⟩ := hp
      apply mixed_zero hm hu hab
      intro h
      rw [prime_power_value hq (hu.2.2.2 q hd hb) h] at hl
      exact (Real.log_lt_log (by positivity : 0 < ((K+1:ℕ):ℝ)) (by exact_mod_cast hk)).not_ge hl
  rfl

open Classical in
def supportRows (A B : ℕ → ℝ) (K X h : ℕ) :=
  (P X).filter fun p => removed (A X) (B X) K (p+h) ≠ 0

def supportMass (A B : ℕ → ℝ) (K X h : ℕ) :=
  scale X * ((supportRows A B K X h).card : ℝ)

theorem support_bound (A B : ℕ → ℝ) (K X h : ℕ) :
    supportMass A B K X h ≤ FMZPrimeBlocks.mass X (fun _ => 1) := by
  unfold supportMass FMZPrimeBlocks.mass
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (scale_nonneg _)

theorem sparse_support {A B : ℕ → ℝ} (ha : ∀ X, A X ≤ B X)
    (hb : Tendsto B atTop atTop) (K : ℕ) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X => supportMass A B K X h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,hB⟩ := large_sieve_set (max h (K+1)) (1/ε)
  let D := ∑ q ∈ T, density q
  have hD : 0 < D := lt_trans (by positivity : 0 < 1/ε) hB
  have hv : (∑ q ∈ T, density q * (1-density q)) < ε * D^2 := by
    have hd : 1 < ε * D := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hB
    refine lt_of_le_of_lt (show _ ≤ D from sum_le_sum fun q _ => by
      nlinarith [sq_nonneg (density q)]) ?_
    nlinarith [mul_lt_mul_of_pos_right hd hD]
  have ht (q) (hq : q ∈ T) : h < q ∧ q.Prime :=
    ⟨lt_of_le_of_lt (le_max_left _ _) (hT q hq).1,(hT q hq).2⟩
  filter_upwards [(score_variance hh T ht).eventually (gt_mem_nhds hv),
      hb.eventually (eventually_ge_atTop (Real.log (T.sup id : ℕ)))] with X hx hu
  have hs : supportMass A B K X h * D^2 ≤ FMZPrimeBlocks.mass X (fun p => score T h p ^ 2) := by
    unfold supportMass FMZPrimeBlocks.mass
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine mul_le_mul_of_nonneg_left ?_ (scale_nonneg X)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show supportRows A B K X h ⊆ P X from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    have hpm := (mem_filter.mp hp).2.one_lt
    have he (q) (hq : q ∈ T) : centered h q p = -density q := by
      have hl : Real.log q ≤ B X := le_trans (Real.log_le_log
        (Nat.cast_pos.mpr (ht q hq).2.pos) (Nat.cast_le.mpr (le_sup (f := id) hq))) hu
      have hd : ¬q ∣ p+h := fun d => hn (removed_zero (by omega) (ha X)
        (ht q hq).2 d (lt_of_le_of_lt (le_max_right _ _) (hT q hq).1) hl)
      simp [centered,hit,hd]
    unfold score D
    rw [sum_congr rfl he,sum_neg_distrib,neg_sq]
  have hp : 0 ≤ supportMass A B K X h := mul_nonneg (scale_nonneg X) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact lt_of_mul_lt_mul_right (hs.trans_lt hx) (sq_nonneg D)

/-- The paper normalization before dividing by the twin singular series. -/
def block (X h : ℕ) (f : ℕ → ℝ) :=
  (∑ p ∈ P X, if p+h ≤ 2*X+2 then Real.log p * f (p+h) else 0) / (X:ℝ)

def part (A B : ℕ → ℝ) (K X h : ℕ) := block X h (removed (A X) (B X) K)

theorem part_bound {A B : ℕ → ℝ} (ha : ∀ X, A X ≤ B X) (K : ℕ)
    {X : ℕ} (hX : 2 ≤ X) (h : ℕ) :
    |part A B K X h| ≤ supportMass A B K X h * (2 * Real.log (K+1:ℕ)) := by
  let f (p : ℕ) := if p+h ≤ 2*X+2 then Real.log p * removed (A X) (B X) K (p+h) else 0
  have he : ∑ p ∈ P X, f p = ∑ p ∈ supportRows A B K X h, f p := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    have hz : removed (A X) (B X) K (p+h) = 0 :=
      Classical.byContradiction fun hne => hn (mem_filter.mpr ⟨hp,hne⟩)
    simp [f,hz]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hk : 0 ≤ Real.log (K+1:ℕ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos K)
  have hu : |∑ p ∈ P X, f p| ≤ ∑ _p ∈ supportRows A B K X h, 2 * Real.log X * Real.log (K+1:ℕ) := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hp,hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hx := (mem_Ioc.mp hp).2
    have hpp := hpr.one_lt
    have hb : Real.log p ≤ 2 * Real.log X := by
      rw [two_mul,← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ X*X by nlinarith))
    unfold f
    split
    · rw [abs_mul,abs_of_nonneg (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hpp.le))]
      exact mul_le_mul hb (removed_le (by omega) (ha X) K) (abs_nonneg _) (by positivity)
    rw [abs_zero]
    positivity
  change |(∑ p ∈ P X, f p) / (X:ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (show 0 ≤ (X:ℝ) from Nat.cast_nonneg X)]
  refine (div_le_div_of_nonneg_right hu (Nat.cast_nonneg X)).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  unfold supportMass scale
  ring

theorem part_limit {A B : ℕ → ℝ} (ha : ∀ X, A X ≤ B X)
    (hb : Tendsto B atTop atTop) (K : ℕ) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X => part A B K X h) atTop (𝓝 0) := by
  have ht := (sparse_support ha hb K hh).mul_const (2 * Real.log (K+1:ℕ))
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 2] with X hx
  rw [Real.norm_eq_abs]
  exact part_bound ha K hx h

/-- The cutoff H on the competing modes may move arbitrarily. -/
def signedPart (A B : ℕ → ℝ) (H : ℕ → ℕ) (K X : ℕ) :=
  mainGain 19 100 * part A B K X 2 -
    ∑' n, if n < H X then ell n * part A B K X (gap n) else 0

theorem signedPart_limit {A B : ℕ → ℝ} (ha : ∀ X, A X ≤ B X)
    (hb : Tendsto B atTop atTop) (H : ℕ → ℕ) (K : ℕ) :
    Tendsto (signedPart A B H K) atTop (𝓝 0) := by
  let v (X n : ℕ) := if n < H X then ell n * part A B K X (gap n) else 0
  have hv : Tendsto (fun X => ∑' n, v X n) atTop (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((arith_sum.div_const denom).mul_right (2 * (2 * Real.log (K+1:ℕ)))) ?_ ?_
    · intro n
      have ht := (part_limit ha hb K (show 0 < gap n by unfold gap; omega)).const_mul (ell n)
      rw [mul_zero] at ht
      refine squeeze_zero_norm (fun X => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp ht)
      unfold v
      split
      · exact le_rfl
      rw [norm_zero]
      exact _root_.norm_nonneg _
    · filter_upwards [eventually_ge_atTop 2,
        mass_one.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with X hx hp n
      have hn := (ell_nonneg n).trans (ell_le n)
      have hk := Real.log_nonneg (show 1 ≤ ((K+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos K)
      unfold v
      rw [Real.norm_eq_abs]
      split
      · rw [abs_mul,abs_of_nonneg (ell_nonneg _)]
        apply mul_le_mul (ell_le n) _ (abs_nonneg _) hn
        exact (part_bound ha K hx _).trans
          (mul_le_mul_of_nonneg_right ((support_bound A B K X _).trans hp.le) (by positivity))
      rw [abs_zero]
      exact mul_nonneg hn (by positivity)
  unfold signedPart
  simpa [v] using
    ((part_limit ha hb K (show 0 < 2 by decide)).const_mul (mainGain 19 100)).sub hv

/-- A diverging cutoff is possible, without claiming an explicit rate. -/
theorem moving_peel {A B : ℕ → ℝ} (ha : ∀ X, A X ≤ B X)
    (hb : Tendsto B atTop atTop) (H : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun X => signedPart A B H (r X) X) atTop (𝓝 0) := by
  simpa using slow_exhaustion (signedPart A B H) (fun _ => 0)
    (signedPart_limit ha hb H)

end RiemannResearch.Analysis.FMZArcMargin.Divisor
