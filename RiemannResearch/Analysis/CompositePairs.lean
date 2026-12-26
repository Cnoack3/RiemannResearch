import RiemannResearch.Analysis.AlternatingPairResidual
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Composite pairs in the alternating Gram test

The Vaughan identity is the one in TwinVaughanFibers, following Tao,
254A Notes 3, Lemma 18. The analytic estimates are separate from these
finite decompositions and support restrictions. See GUE_COMPOSITE_PAIRS.md.
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.CompositePairs
open AlternatingPairResidual OneOrdinate.RoughVaughan

/-- A retained label factors as a * p with both factors above the cutoffs. -/
def Label (U V n a p : ℕ) : Prop :=
  a * p = n ∧ U < a ∧ V < p ∧ p.Prime

def entry (U V a p : ℕ) : ℝ :=
  if U < a ∧ V < p ∧ p.Prime then coeff U a * vonMangoldt p else 0

def primePart (U V n : ℕ) : ℝ :=
  ∑ ab ∈ n.divisorsAntidiagonal, entry U V ab.1 ab.2

def powers (U V n : ℕ) : ℝ :=
  ∑ ab ∈ n.divisorsAntidiagonal,
    if U < ab.1 ∧ V < ab.2 ∧ ¬ab.2.Prime then coeff U ab.1 * vonMangoldt ab.2 else 0

theorem split_tail (U V n : ℕ) :
    tail U V n = primePart U V n + powers U V n := by
  unfold tail primePart powers
  rw [ArithmeticFunction.mul_apply, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨a,p⟩ _
  change coeff U a * ((vonMangoldt - cut V vonMangoldt) p) =
    entry U V a p + (if U < a ∧ V < p ∧ ¬p.Prime then coeff U a * vonMangoldt p else 0)
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  change coeff U a * (vonMangoldt p + -(if p ≤ V then vonMangoldt p else 0)) = _
  by_cases ha : U < a
  · by_cases hp : V < p
    · by_cases hpr : p.Prime <;> simp [entry, ha, hp, not_le.mpr hp, hpr]
    · simp [entry, hp, le_of_not_gt hp]
  · simp [entry, ha, coeff_zero (le_of_not_gt ha)]

theorem label_of_ne {U V n : ℕ} (h : primePart U V n ≠ 0) :
    ∃ a p, Label U V n a p := by
  obtain ⟨⟨a,p⟩,hmem,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨a,p,(Nat.mem_divisorsAntidiagonal.mp hmem).1,?_⟩
  by_contra hneg
  exact hne (if_neg hneg)

theorem vanishes_on_primes {U V n : ℕ} (hu : 1 ≤ U) (hn : n.Prime) :
    primePart U V n = 0 := by
  by_contra h
  obtain ⟨a,p,he,ha,_,hp⟩ := label_of_ne h
  have hd : p ∣ n := he ▸ dvd_mul_left p a
  have hpn : p = n := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
  rw [← hpn] at he
  exact (show a ≠ 1 by omega) (mul_right_cancel₀ hp.ne_zero (he.trans (one_mul p).symm))

/-- Distinct nearby products cannot share a large factor. -/
theorem no_common_divisor {m n H d : ℕ} (hlt : m < n) (hgap : n - m ≤ H)
    (hd : H < d) (hm : d ∣ m) (hn : d ∣ n) : False := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hn hm)
  omega

theorem separate {U V m n a p b q H : ℕ}
    (hm : Label U V m a p) (hn : Label U V n b q)
    (hu : H ≤ U) (hv : H ≤ V) (hlt : m < n) (hgap : n - m ≤ H) :
    a ≠ b ∧ p ≠ q ∧ ¬p ∣ b ∧ ¬q ∣ a ∧ Nat.gcd a b ∣ n - m := by
  obtain ⟨he,ha,hp,_⟩ := hm
  obtain ⟨hf,hb,hq,_⟩ := hn
  have ham : a ∣ m := ⟨p,he.symm⟩
  have hbn : b ∣ n := ⟨q,hf.symm⟩
  have hpm : p ∣ m := he ▸ dvd_mul_left p a
  have hqn : q ∣ n := hf ▸ dvd_mul_left q b
  refine ⟨fun h => no_common_divisor hlt hgap (hu.trans_lt ha) ham (h.symm ▸ hbn),
    fun h => no_common_divisor hlt hgap (hv.trans_lt hp) hpm (h.symm ▸ hqn),
    fun h => no_common_divisor hlt hgap (hv.trans_lt hp) hpm (dvd_trans h hbn),
    fun h => no_common_divisor hlt hgap (hv.trans_lt hq) (dvd_trans h ham) hqn, ?_⟩
  exact Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right a b) hbn)
    (dvd_trans (Nat.gcd_dvd_left a b) ham)

theorem at_most_two {n V p q r : ℕ} (hn : 0 < n) (hsize : n < (V + 1) ^ 3)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpv : V < p) (hqv : V < q) (hrv : V < r)
    (hpn : p ∣ n) (hqn : q ∣ n) (hrn : r ∣ n) :
    p = q ∨ p = r ∨ q = r := by
  by_contra! h
  have hpq := (Nat.coprime_primes hp hq).mpr h.1
  have hpr := (Nat.coprime_primes hp hr).mpr h.2.1
  have hqr := (Nat.coprime_primes hq hr).mpr h.2.2
  have hd := (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
    (hpq.mul_dvd_of_dvd_of_dvd hpn hqn) hrn
  have hle : (V+1)^3 ≤ p*q*r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpv hqv) hrv
  exact hsize.not_ge (hle.trans (Nat.le_of_dvd hn hd))

/-- Inclusion-exclusion at one pair. -/
theorem coprime_weight (m n : ℕ) :
    (∑ d ∈ (Nat.gcd m n).divisors, (moebius : AF) d) =
    if Nat.Coprime m n then (1 : ℝ) else 0 := by
  rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta]
  simp [ArithmeticFunction.one_apply, Nat.Coprime]

def corr (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, ∑ n ∈ s.erase m, K m n * x m * y n

def low (U V R n : ℕ) : ℝ := shortPart U V n - approxLambda R n

theorem residual_split {m U V R : ℕ} (hm : V < m) :
    residual R m = low U V R m + primePart U V m + powers U V m := by
  unfold AlternatingPairResidual.residual low
  rw [split_at (A := U) hm, split_tail]
  ring

/-- Remove the short divisor sum while keeping the two signed cross terms.
No symmetry or positivity is required of K. -/
theorem remove_low (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U V R : ℕ)
    (hs : ∀ m ∈ s, V < m) :
    corr s K (residual R) (residual R) - corr s K (tail U V) (tail U V) =
      corr s K (residual R) (low U V R) + corr s K (low U V R) (residual R) -
      corr s K (low U V R) (low U V R) := by
  have hspl (m : ℕ) (h : m ∈ s) : tail U V m = residual R m - low U V R m := by
    unfold AlternatingPairResidual.residual low
    rw [split_at (A := U) (hs m h)]
    ring
  unfold corr
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [hspl m hm, hspl n (mem_of_mem_erase hn)]
  ring

theorem remove_powers (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U V : ℕ) :
    corr s K (tail U V) (tail U V) - corr s K (primePart U V) (primePart U V) =
      corr s K (tail U V) (powers U V) + corr s K (powers U V) (primePart U V) := by
  unfold corr
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [split_tail, split_tail]
  ring

def keep (H : ℕ) (K : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m ≤ n + H ∧ n ≤ m + H ∧ Nat.Coprime m n then K m n else 0

def far (H : ℕ) (K : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m ≤ n + H ∧ n ≤ m + H then 0 else K m n

def shared (H : ℕ) (K : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m ≤ n + H ∧ n ≤ m + H ∧ ¬Nat.Coprime m n then K m n else 0

theorem partition (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (H : ℕ) (x y : ℕ → ℝ) :
    corr s K x y = corr s (keep H K) x y + corr s (far H K) x y +
      corr s (shared H K) x y := by
  unfold corr
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold keep far shared
  split_ifs <;> first | ring1 | tauto

def kernel (T : ℝ) (χ : ℝ → ℝ) (j : ℕ) (m n : ℕ) : ℝ :=
  (-1 : ℝ)^j * weight T χ j m * weight T χ j n *
    window (T * (Real.log m - Real.log n))

theorem original (s : Finset ℕ) (T : ℝ) (χ : ℝ → ℝ) (R j : ℕ) :
    arithmeticTest s T χ R j = corr s (kernel T χ j) (residual R) (residual R) := by
  unfold arithmeticTest AlternatingPairResidual.offDiag corr kernel
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => by ring

/-- The common divisor correction, expressed by the Möbius function
on the divisors of the gcd. -/
theorem shared_formula (H : ℕ) (K : ℕ → ℕ → ℝ) (m n : ℕ) :
    shared H K m n =
    (if m ≤ n + H ∧ n ≤ m + H then K m n else 0) *
      (1 - ∑ d ∈ (Nat.gcd m n).divisors, (moebius : AF) d) := by
  rw [coprime_weight]
  unfold shared
  by_cases h : Nat.Coprime m n
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-- The four signed errors are kept separate. P is the smoothed kernel.
It includes the weights, alternating sign and both orders of a pair. -/
def lowError (s : Finset ℕ) (P : ℕ → ℕ → ℝ) (U V R : ℕ) : ℝ :=
  corr s P (residual R) (low U V R) + corr s P (low U V R) (residual R) -
    corr s P (low U V R) (low U V R)

def powerCost (s : Finset ℕ) (P : ℕ → ℕ → ℝ) (U V : ℕ) : ℝ :=
  corr s P (tail U V) (powers U V) + corr s P (powers U V) (primePart U V)

def target (s : Finset ℕ) (P : ℕ → ℕ → ℝ) (U V H : ℕ) : ℝ :=
  corr s (keep H P) (primePart U V) (primePart U V)

def changeKernel (s : Finset ℕ) (K P : ℕ → ℕ → ℝ) (R : ℕ) : ℝ :=
  corr s K (residual R) (residual R) - corr s P (residual R) (residual R)

theorem decomposition (s : Finset ℕ) (T : ℝ) (χ : ℝ → ℝ) (R j U V H : ℕ)
    (P : ℕ → ℕ → ℝ) (hs : ∀ m ∈ s, V < m) :
    arithmeticTest s T χ R j - target s P U V H =
      changeKernel s (kernel T χ j) P R + lowError s P U V R + powerCost s P U V +
      corr s (far H P) (primePart U V) (primePart U V) +
      corr s (shared H P) (primePart U V) (primePart U V) := by
  rw [original]
  unfold changeKernel lowError powerCost target
  linarith only [remove_low s P U V R hs, remove_powers s P U V,
    partition s P H (primePart U V) (primePart U V)]

/-- With a finite frequency cutoff the far term vanishes identically. -/
theorem comparison (s : Finset ℕ) (T : ℝ) (χ : ℝ → ℝ) (R j U V H : ℕ)
    (P : ℕ → ℕ → ℝ) (hs : ∀ m ∈ s, V < m)
    (hcut : ∀ m ∈ s, ∀ n ∈ s, ¬(m ≤ n + H ∧ n ≤ m + H) → P m n = 0)
    (a b c d : ℝ)
    (h₁ : |changeKernel s (kernel T χ j) P R| ≤ a)
    (h₂ : |lowError s P U V R| ≤ b)
    (h₃ : |powerCost s P U V| ≤ c)
    (h₄ : |corr s (shared H P) (primePart U V) (primePart U V)| ≤ d) :
    |arithmeticTest s T χ R j - target s P U V H| ≤ a + b + c + d := by
  have hf : corr s (far H P) (primePart U V) (primePart U V) = 0 := by
    refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
    unfold far
    split_ifs with h
    · ring
    · rw [hcut m hm n (mem_of_mem_erase hn) h]
      ring
  rw [decomposition s T χ R j U V H P hs, hf, add_zero]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

/-- Certificate for tapering below 9/8 at each fixed width. The variable
t represents 1/(32j), with j at least 32. -/
theorem parameters {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 1024) :
    let β : ℝ := 9 / 8 - 32 * t
    let u : ℝ := 1 / 8
    let v : ℝ := 3 / 8 - 8 * t
    let z : ℝ := 1 / 8 - 16 * t
    1 < β ∧ β < 3*v ∧ β - 1 + t < z ∧ z < u ∧ u < v ∧
      u + v - 1/2 + 3*t/2 ≤ -t ∧
      (u + v + β)/2 - 1 + 2*t ≤ -t ∧
      2*(u+v) - 1 + 2*t ≤ -t ∧
      β - 1 + t - u ≤ -t ∧ β - 1 + t - v/2 ≤ -t := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The second cutoff can also be one. This gives a purely Möbius sum
over large divisors, with the complementary logarithm kept exactly. -/
theorem tail_one (U n : ℕ) :
    tail U 1 n = ∑ ab ∈ n.divisorsAntidiagonal,
      if U < ab.1 then (moebius : AF) ab.1 * ArithmeticFunction.log ab.2 else 0 := by
  have hz : cut 1 vonMangoldt = 0 := by
    ext m
    change (if m ≤ 1 then vonMangoldt m else 0) = 0
    split_ifs with hm
    · interval_cases m <;> simp [vonMangoldt_apply_one]
    · rfl
  have ht : tail U 1 = ((moebius : AF) - cut U (moebius : AF)) * ArithmeticFunction.log := by
    rw [tail, coeff_eq, hz, sub_zero, mul_assoc, mul_comm (zeta : AF), vonMangoldt_mul_zeta]
  rw [ht, ArithmeticFunction.mul_apply]
  refine sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  change ((moebius : AF) a + -(if a ≤ U then (moebius : AF) a else 0)) *
    ArithmeticFunction.log b = (if U < a then (moebius : AF) a * ArithmeticFunction.log b else 0)
  by_cases ha : a ≤ U
  · simp [ha, not_lt.mpr ha]
  · simp [ha, lt_of_not_ge ha]

theorem large_lcm {U m n d e : ℕ} (h : Nat.Coprime m n) (hd : d ∣ m) (he : e ∣ n)
    (hu : U < d) (hv : U < e) : (U + 1) ^ 2 ≤ Nat.lcm d e := by
  rw [((h.of_dvd_left hd).of_dvd_right he).lcm_eq_mul, pow_two]
  exact Nat.mul_le_mul hu hv

/-- The Euler coefficient at one vanishes for every q greater than one.
The result accounts for the pole of the truncated Ramanujan series. -/
theorem pole_cancellation (R : ℕ) (hR : 1 ≤ R) :
    (∑ q ∈ Icc 1 R, (moebius : AF) q / (Nat.totient q : ℝ) *
      ∑ d ∈ q.divisors, (moebius : AF) d) = 1 := by
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hR⟩)]
  · simp [moebius_apply_one]
  · intro q _ hq
    rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta]
    simp [ArithmeticFunction.one_apply, hq]

end RiemannResearch.Analysis.CompositePairs
