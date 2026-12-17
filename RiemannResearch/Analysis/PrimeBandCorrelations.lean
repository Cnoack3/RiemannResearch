import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime pairs and triples from separate zero bands

The RH specialization uses real linear readings of positive zeta ordinates.
Here the spectral approximation is an explicit hypothesis. Möbius inversion
is on exponents. It separates primes from proper powers before multiplying
the readings, so the pair and triple tests have fixed degrees two and three.
-/

noncomputable section
open ArithmeticFunction Finset
namespace RiemannResearch.Analysis.PrimeBandCorrelations
open RiemannResearch.Analysis.PrimeWordSampling

/-- On a short shell this logarithmic window selects exactly one additive
gap. The constants work simultaneously for all gaps up to seven. -/
theorem log_window {X p q h : ℕ} (hX : 0 < X) (hp : X ≤ p) (hq : p ≤ q)
    (hsize : 8 * q ≤ 9 * X) (hh : h ≤ 7) :
    ((h : ℝ) - 1 < X * Real.log ((q : ℝ) / p) ∧
      X * Real.log ((q : ℝ) / p) ≤ h) ↔ q = p + h := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hp' : (X : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℝ) ≤ q := by exact_mod_cast hq
  have pp := hx.trans_le hp'
  have pq := pp.trans_le hq'
  have hr : (0 : ℝ) < (q : ℝ) / p := by positivity
  have hl := Real.log_le_sub_one_of_pos hr
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv, inv_div] at hu
  have hn := Real.log_nonneg ((one_le_div pp).mpr hq')
  have h₁ := mul_le_mul_of_nonneg_right hp' hn
  have h₂ := mul_le_mul_of_nonneg_left hl pp.le
  have h₃ := mul_le_mul_of_nonneg_left hu pq.le
  rw [mul_sub, mul_div_cancel₀ _ pp.ne', mul_one] at h₂
  rw [mul_sub, mul_div_cancel₀ _ pq.ne', mul_one] at h₃
  have hv : 8 * (q : ℝ) ≤ 9 * X := by exact_mod_cast hsize
  have h₄ := mul_le_mul_of_nonneg_right hv hn
  have hb : (h : ℝ) ≤ 7 := by exact_mod_cast hh
  constructor
  · rintro ⟨ha, hb'⟩
    have lo : p + h < q + 1 := by
      exact_mod_cast (show (p : ℝ) + h < q + 1 by linarith)
    have hi : q < p + h + 1 := by
      exact_mod_cast (show (q : ℝ) < p + h + 1 by linarith)
    omega
  · intro he
    have he' : (q : ℝ) = p + (h : ℝ) := by exact_mod_cast he
    constructor <;> linarith

/-- Retrieve one integer root if it exists. The exponent will be positive. -/
def rootValue (L : ℕ → ℝ) (n k : ℕ) : ℝ := by
  classical
  exact if H : ∃ m : ℕ, m ^ k = n then L (Classical.choose H) else 0

theorem rootValue_eq (L : ℕ → ℝ) {n m k : ℕ} (hk : 0 < k) (he : m ^ k = n) :
    rootValue L n k = L m := by
  classical
  have H : ∃ a : ℕ, a ^ k = n := ⟨m, he⟩
  rw [rootValue, dif_pos H]
  exact congrArg L (Nat.pow_left_injective hk.ne' ((Classical.choose_spec H).trans he.symm))

theorem rootValue_zero {n k : ℕ}
    (hn : ¬ ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ p ^ (a * k) = n) :
    rootValue (fun m => Λ m) n k = 0 := by
  classical
  rw [rootValue]
  split
  next h =>
    rw [vonMangoldt_apply, if_neg]
    intro hp
    obtain ⟨p,a,hp,ha,he⟩ := (isPrimePow_nat_iff _).mp hp
    exact hn ⟨p,a,hp,ha,by rw [pow_mul, he, Classical.choose_spec h]⟩
  next => rfl

theorem rootValue_pow {p a k : ℕ} (hp : p.Prime) (ha : 0 < a) (hk : 0 < k) :
    rootValue (fun m => Λ m) (p ^ a) k = if k ∣ a then Real.log p else 0 := by
  split
  next hd =>
    have he := Nat.div_mul_cancel hd
    have hn : a / k ≠ 0 := by
      intro h
      rw [h, zero_mul] at he
      omega
    rw [rootValue_eq _ hk (show (p ^ (a/k)) ^ k = p ^ a by rw [← pow_mul, he]),
      vonMangoldt_apply_pow hn, vonMangoldt_apply_prime hp]
  next hd =>
    apply rootValue_zero
    rintro ⟨q,b,hq,hb,he⟩
    have heq : q = p := by
      have hf := congrArg Nat.minFac he
      rwa [hq.pow_minFac (by positivity), hp.pow_minFac ha.ne'] at hf
    subst q
    have he' : b * k = a := Nat.pow_right_injective hp.two_le he
    exact hd (he' ▸ dvd_mul_left k b)

/-- Möbius inversion on the exponent of an integer power. -/
def dePower (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (moebius k : ℝ) * rootValue L n k

def readPrime (L : ℕ → ℝ) (n : ℕ) : ℝ := dePower L n / Real.log n

theorem dePower_exact (n : ℕ) :
    dePower (fun m => Λ m) n = if n.Prime then Real.log n else 0 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    have hs := range_divisors (K := p ^ a) (e := a)
      (mem_Icc.mpr ⟨ha, (Nat.lt_pow_self hp.one_lt).le⟩)
    have hmu := exponent_sum a
    calc
      _ = ∑ k ∈ Icc 1 (p ^ a), if k ∣ a then (moebius k : ℝ) * Real.log p else 0 := by
        apply sum_congr rfl
        intro k hk
        rw [rootValue_pow hp ha (mem_Icc.mp hk).1]
        split <;> simp
      _ = _ := by
        rw [← sum_filter, hs, ← sum_mul, hmu]
        by_cases he : a = 1
        · simp [he, hp]
        · simp [he, Nat.Prime.not_prime_pow (show 2 ≤ a by omega) (x := p)]
  · have hnp : ¬ n.Prime := fun hp =>
      hn ((isPrimePow_nat_iff n).mpr ⟨n,1,hp,by decide,pow_one n⟩)
    rw [if_neg hnp, dePower]
    apply sum_eq_zero
    intro k hk
    have hk' : 0 < k := (mem_Icc.mp hk).1
    rw [rootValue_zero, mul_zero]
    rintro ⟨p,a,hp,ha,he⟩
    exact hn ((isPrimePow_nat_iff n).mpr ⟨p,a * k,hp,by positivity,he⟩)

theorem readPrime_exact (n : ℕ) : readPrime (fun m => Λ m) n = primeBit n := by
  rw [readPrime, dePower_exact, primeBit]
  split
  next hp =>
    exact div_self (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hp.one_lt)).ne'
  next => exact zero_div _

theorem readPrime_error {n : ℕ} (hn : 1 < n) (L : ℕ → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ m : ℕ, 1 < m → m ≤ n → |L m - Λ m| ≤ δ) :
    |readPrime L n - primeBit n| ≤ n * δ / Real.log n := by
  classical
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  rw [← readPrime_exact, readPrime, readPrime, ← sub_div, abs_div, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  rw [dePower, dePower, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hc : (Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  apply (sum_le_card_nsmul _ _ δ ?_).trans
  · rw [nsmul_eq_mul, hc]
  intro k hk
  rw [← mul_sub, abs_mul]
  have hmu : |(moebius k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hmu)
  have hk' : 0 < k := (mem_Icc.mp hk).1
  by_cases H : ∃ m : ℕ, m ^ k = n
  · obtain ⟨m,he⟩ := H
    rw [rootValue_eq _ hk' he, rootValue_eq _ hk' he]
    have hm : 1 < m := by
      by_contra hle
      have ht := Nat.pow_le_pow_left (le_of_not_gt hle) k
      rw [one_pow, he] at ht
      omega
    exact h m hm ((Nat.le_self_pow hk'.ne' m).trans_eq he)
  · simpa [rootValue, H] using hd

def pair (I : Finset ℕ) (h : ℕ) (A B : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, A n * B (n + h)

def triple (I : Finset ℕ) (h k : ℕ) (A B C : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, A n * B (n + h) * C (n + k)

theorem pair_count (I : Finset ℕ) (h : ℕ) :
    pair I h primeBit primeBit = ((I.filter fun n => n.Prime ∧ (n + h).Prime).card : ℝ) := by
  rw [pair, ← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases ha : n.Prime <;> by_cases hb : (n + h).Prime <;> simp [primeBit, ha, hb]

theorem triple_count (I : Finset ℕ) (h k : ℕ) :
    triple I h k primeBit primeBit primeBit =
      ((I.filter fun n => n.Prime ∧ (n + h).Prime ∧ (n + k).Prime).card : ℝ) := by
  rw [triple, ← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases ha : n.Prime <;> by_cases hb : (n + h).Prime <;>
    by_cases hc : (n + k).Prime <;> simp [primeBit, ha, hb, hc]

theorem mul_error {x y a b e f : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x - a| ≤ e) (hy : |y - b| ≤ f) :
    |x * y - a * b| ≤ e + f + e * f := by
  have he := (abs_nonneg _).trans hx
  have hf := (abs_nonneg _).trans hy
  have t : |x| ≤ e + 1 := by
    calc
      _ = |x - a + a| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx ha)
  rw [show x * y - a * b = (x - a) * b + x * (y - b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hx hb (abs_nonneg _) he
  have h₂ := mul_le_mul t hy (abs_nonneg _) (by positivity)
  linarith

theorem pair_error (I : Finset ℕ) (h : ℕ) (A B : ℕ → ℝ) {e : ℝ}
    (hs : ∀ n ∈ I, |A n - primeBit n| ≤ e ∧ |B (n + h) - primeBit (n + h)| ≤ e) :
    |pair I h A B - pair I h primeBit primeBit| ≤ (I.card : ℝ) * (2 * e + e ^ 2) := by
  rw [pair, pair, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨ha,hb⟩ := hs n hn
  exact (mul_error (primeBit_abs _) (primeBit_abs _) ha hb).trans (by linarith)

theorem triple_error (I : Finset ℕ) (h k : ℕ) (A B C : ℕ → ℝ) {e : ℝ}
    (hs : ∀ n ∈ I, |A n - primeBit n| ≤ e ∧ |B (n + h) - primeBit (n + h)| ≤ e ∧
      |C (n + k) - primeBit (n + k)| ≤ e) :
    |triple I h k A B C - triple I h k primeBit primeBit primeBit| ≤
      (I.card : ℝ) * (3 * e + 3 * e ^ 2 + e ^ 3) := by
  rw [triple, triple, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨ha,hb,hc⟩ := hs n hn
  have hm : |primeBit n * primeBit (n + h)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (primeBit_abs n) (primeBit_abs (n + h)) (abs_nonneg _) zero_le_one
  exact (mul_error hm (primeBit_abs _) (mul_error (primeBit_abs _) (primeBit_abs _) ha hb) hc).trans
    (by linarith)

/-- At every starting site above 3 the third prime is forbidden. -/
theorem forbidden {n : ℕ} (hn : 3 < n) : ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 4).Prime) := by
  rintro ⟨h₁,h₂,h₃⟩
  have ha : ¬ 3 ∣ n := by
    intro h
    rcases (Nat.dvd_prime h₁).mp h with h | h <;> omega
  have hb : ¬ 3 ∣ n + 2 := by
    intro h
    rcases (Nat.dvd_prime h₂).mp h with h | h <;> omega
  have hc : ¬ 3 ∣ n + 4 := by
    intro h
    rcases (Nat.dvd_prime h₃).mp h with h | h <;> omega
  omega

theorem forbidden_complement (I : Finset ℕ) (hs : ∀ n ∈ I, 3 < n) :
    triple I 2 4 primeBit primeBit (fun m => 1 - primeBit m) = pair I 2 primeBit primeBit := by
  apply sum_congr rfl
  intro n hn
  have hx := forbidden (hs n hn)
  by_cases ha : n.Prime <;> by_cases hb : (n + 2).Prime <;>
    by_cases hc : (n + 4).Prime <;> simp_all only [primeBit, if_true, if_false, and_self,
      not_true_eq_false, zero_mul, mul_zero, mul_one, sub_zero]

/-- The two sets of labels can be disjoint. -/
theorem pair_expand {ι κ : Type*} (I : Finset ℕ) (h : ℕ) (J : Finset ι) (K : Finset κ)
    (a : ι → ℕ → ℝ) (b : κ → ℕ → ℝ) :
    pair I h (fun n => ∑ j ∈ J, a j n) (fun n => ∑ k ∈ K, b k n) =
      ∑ j ∈ J, ∑ k ∈ K, pair I h (a j) (b k) := by
  unfold pair
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

def crosses (Q : ℕ → ℝ) : Prop := ∀ N : ℕ, ∃ X ≥ N, 1 / 2 < Q X

/-- Enough precision to distinguish zero from a single pair. -/
theorem twins_iff_crosses (Q : ℕ → ℝ) (X₀ : ℕ)
    (hs : ∀ X ≥ X₀, |Q X - pair (Ioc X (2 * X)) 2 primeBit primeBit| < 1 / 2) :
    Twins ↔ crosses Q := by
  constructor
  · intro ht N
    obtain ⟨p,hp,ha,hb⟩ := ht (N + X₀ + 2)
    have h := hs (p - 1) (by omega)
    rw [pair_count] at h
    have hm : p ∈ (Ioc (p - 1) (2 * (p - 1))).filter
        (fun n => n.Prime ∧ (n + 2).Prime) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha,hb⟩
    have hpos := card_pos.mpr ⟨p,hm⟩
    have h1 : (1 : ℝ) ≤ (((Ioc (p - 1) (2 * (p - 1))).filter
        (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ) := by exact_mod_cast hpos
    exact ⟨p - 1,by omega,by linarith [(abs_lt.mp h).1]⟩
  · intro ht N
    obtain ⟨X,hX,hq⟩ := ht (N + X₀)
    have h := hs X (by omega)
    rw [pair_count] at h
    have hpos : (0 : ℝ) < (((Ioc X (2 * X)).filter
        (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ) := by linarith [(abs_lt.mp h).2]
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hp
    exact ⟨p, by have := (mem_Ioc.mp hm).1; omega, ha, hb⟩

/-- Inversion commutes with finite superposition of zero labels. -/
theorem readPrime_sum {ι : Type*} (J : Finset ι) (a : ι → ℕ → ℝ) (n : ℕ) :
    readPrime (fun m => ∑ j ∈ J, a j m) n = ∑ j ∈ J, readPrime (a j) n := by
  classical
  unfold readPrime dePower
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_comm (s := J)]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  by_cases H : ∃ m : ℕ, m ^ k = n <;> simp [rootValue, H]

/-- Each input may come from a different band. Only the errors in the
individual readings are hypotheses. -/
theorem twins_iff_bands (L R : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (X₀ : ℕ)
    (hsmall : ∀ X ≥ X₀, (X : ℝ) * (2 * e X + (e X) ^ 2) < 1 / 2)
    (hread : ∀ X ≥ X₀, ∀ n ∈ Ioc X (2 * X),
      |readPrime (L X) n - primeBit n| ≤ e X ∧
      |readPrime (R X) (n + 2) - primeBit (n + 2)| ≤ e X) :
    Twins ↔ crosses (fun X => pair (Ioc X (2 * X)) 2 (readPrime (L X)) (readPrime (R X))) := by
  apply twins_iff_crosses _ X₀
  intro X hX
  apply (pair_error _ _ _ _ (hread X hX)).trans_lt
  rw [Nat.card_Ioc, show 2 * X - X = X by omega]
  exact hsmall X hX

/-- Expansion for three independent lists of labels. -/
theorem triple_expand {ι κ τ : Type*} (I : Finset ℕ) (h k : ℕ)
    (J : Finset ι) (K : Finset κ) (T : Finset τ)
    (a : ι → ℕ → ℝ) (b : κ → ℕ → ℝ) (c : τ → ℕ → ℝ) :
    triple I h k (fun n => ∑ j ∈ J, a j n) (fun n => ∑ l ∈ K, b l n)
      (fun n => ∑ t ∈ T, c t n) =
      ∑ j ∈ J, ∑ l ∈ K, ∑ t ∈ T, triple I h k (a j) (b l) (c t) := by
  unfold triple
  have step (n : ℕ) :
      (∑ j ∈ J, a j n) * (∑ l ∈ K, b l (n + h)) * (∑ t ∈ T, c t (n + k)) =
        ∑ j ∈ J, ∑ l ∈ K, ∑ t ∈ T, a j n * b l (n + h) * c t (n + k) := by
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum (s := K), sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
  simp only [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]

/-- Supplied with ordinary von Mangoldt approximation bounds at integer
sites, the double sum tests infinitude. It requires no positive density. -/
theorem twins_iff_double_sum {ι κ : Type*} (J : ℕ → Finset ι) (K : ℕ → Finset κ)
    (a : ℕ → ι → ℕ → ℝ) (b : ℕ → κ → ℕ → ℝ)
    (δ e : ℕ → ℝ) (X₀ : ℕ) (hX : 2 ≤ X₀)
    (hd : ∀ X ≥ X₀, 0 ≤ δ X)
    (hsmall : ∀ X ≥ X₀, (X : ℝ) * (2 * e X + (e X) ^ 2) < 1 / 2)
    (hscale : ∀ X ≥ X₀, ∀ n ∈ Ioc X (2 * X + 2), n * δ X / Real.log n ≤ e X)
    (ha : ∀ X ≥ X₀, ∀ m : ℕ, 1 < m → m ≤ 2 * X + 2 →
      |(∑ j ∈ J X, a X j m) - Λ m| ≤ δ X)
    (hb : ∀ X ≥ X₀, ∀ m : ℕ, 1 < m → m ≤ 2 * X + 2 →
      |(∑ l ∈ K X, b X l m) - Λ m| ≤ δ X) :
    Twins ↔ crosses (fun X => ∑ j ∈ J X, ∑ l ∈ K X,
       pair (Ioc X (2 * X)) 2 (readPrime (a X j)) (readPrime (b X l))) := by
  let L := fun X m => ∑ j ∈ J X, a X j m
  let R := fun X m => ∑ l ∈ K X, b X l m
  have hread : ∀ X ≥ X₀, ∀ n ∈ Ioc X (2 * X),
      |readPrime (L X) n - primeBit n| ≤ e X ∧
      |readPrime (R X) (n + 2) - primeBit (n + 2)| ≤ e X := by
    intro X hx n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    constructor
    · exact (readPrime_error (by omega : 1 < n) (L X) (hd X hx)
        (fun m hm hmn => ha X hx m hm (by omega))).trans
          (hscale X hx n (mem_Ioc.mpr ⟨h₁,by omega⟩))
    · exact (readPrime_error (by omega : 1 < n + 2) (R X) (hd X hx)
        (fun m hm hmn => hb X hx m hm (by omega))).trans
          (hscale X hx (n + 2) (mem_Ioc.mpr ⟨by omega,by omega⟩))
  rw [twins_iff_bands L R e X₀ hsmall hread]
  have he : (fun X => pair (Ioc X (2 * X)) 2 (readPrime (L X)) (readPrime (R X))) =
      (fun X => ∑ j ∈ J X, ∑ l ∈ K X,
        pair (Ioc X (2 * X)) 2 (readPrime (a X j)) (readPrime (b X l))) := by
    funext X
    rw [← pair_expand (Ioc X (2 * X)) 2 (J X) (K X)
      (fun j => readPrime (a X j)) (fun l => readPrime (b X l))]
    have hl : readPrime (L X) = fun n => ∑ j ∈ J X, readPrime (a X j) n :=
      funext (readPrime_sum (J X) (a X))
    have hr : readPrime (R X) = fun n => ∑ l ∈ K X, readPrime (b X l) n :=
      funext (readPrime_sum (K X) (b X))
    rw [hl,hr]
  rw [he]

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.log_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_window

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.dePower_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dePower_exact

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.readPrime_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readPrime_error

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.pair_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_error

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.triple_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triple_error

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.forbidden_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forbidden_complement

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.triple_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triple_expand

/-- info: 'RiemannResearch.Analysis.PrimeBandCorrelations.twins_iff_double_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_double_sum

end RiemannResearch.Analysis.PrimeBandCorrelations
