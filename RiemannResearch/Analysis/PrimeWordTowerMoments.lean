import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Log

/-!
# Möbius inversion for the prime-word sampler

Two possible RH inputs are finite cosine sums, either at height k A
for the kth power channel or at height A for every integer root. Inversion is on exponents, not on prime residues.
The arithmetic cancellation is exact. The approximation of the individual
channels by zeta zeros is an explicit analytic hypothesis.
-/

noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.PrimeWordSampling

def primeBit (n : ℕ) : ℝ := if n.Prime then 1 else 0

/-- The exponent Möbius sum, including the inactive zero exponent. -/
theorem exponent_sum (e : ℕ) :
    (∑ k ∈ e.divisors, (μ k : ℝ)) = if e = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f e) (coe_moebius_mul_coe_zeta (R := ℝ))
  change (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) e = (1 : ArithmeticFunction ℝ) e at h
  rw [coe_mul_zeta_apply, one_apply] at h
  simpa only [intCoe_apply] using h

/-- At a power site A = p^e the k-channel has weight Λ(A) when k divides e. -/
def towerCenter (K A k : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 K, if A.minFac ^ e = A ∧ k ∣ e then Λ A else 0

def towerSum (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 K, (μ k : ℝ) * f k

theorem range_divisors {K e : ℕ} (he : e ∈ Icc 1 K) :
    ((Icc 1 K).filter fun k => k ∣ e) = e.divisors := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · rintro ⟨hd,hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd h₁,(Nat.le_of_dvd h₁ hd).trans h₂⟩,hd⟩

theorem towerCenter_exact {K A : ℕ} (hK : 1 ≤ K) (hA : 1 < A) :
    towerSum K (towerCenter K A) = primeBit A * Real.log A := by
  unfold towerSum towerCenter
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle (e : ℕ) (he : e ∈ Icc 1 K) :
      (∑ k ∈ Icc 1 K, (μ k : ℝ) * (if A.minFac ^ e = A ∧ k ∣ e then Λ A else 0)) =
      if e = 1 then (if A.minFac = A then Λ A else 0) else 0 := by
    by_cases hp : A.minFac ^ e = A
    · simp only [hp, true_and, mul_ite, mul_zero]
      rw [← Finset.sum_filter, range_divisors he, ← Finset.sum_mul, exponent_sum]
      by_cases h : e = 1
      · subst e
        rw [pow_one] at hp
        simp [hp]
      · simp [h]
    · by_cases h : e = 1
      · subst e
        rw [pow_one] at hp
        simp [hp]
      · simp [hp,h]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' _ 1]
  have hmem : 1 ∈ Icc 1 K := mem_Icc.mpr ⟨le_rfl,hK⟩
  rw [if_pos hmem]
  by_cases hp : A.Prime
  · simp [primeBit, hp, vonMangoldt_apply_prime hp]
  · have hne : A.minFac ≠ A := by
      intro he
      have h := Nat.minFac_prime (by omega : A ≠ 1)
      exact hp (he ▸ h)
    simp [primeBit, hp, hne]

/-- Exact signed reconstruction error, before the triangle inequality. -/
theorem towerResidual {K A : ℕ} (hK : 1 ≤ K) (hA : 1 < A) (f : ℕ → ℝ) :
    towerSum K f - primeBit A * Real.log A =
    ∑ k ∈ Icc 1 K, (μ k : ℝ) * (f k - towerCenter K A k) := by
  rw [← towerCenter_exact hK hA]
  simp only [towerSum, mul_sub, Finset.sum_sub_distrib]

theorem towerError {K A : ℕ} (hK : 1 ≤ K) (hA : 1 < A) (f : ℕ → ℝ) {e : ℝ}
    (h : (∑ k ∈ Icc 1 K, |f k - towerCenter K A k|) ≤ e * Real.log A) :
    |towerSum K f / Real.log A - primeBit A| ≤ e := by
  have hl := Real.log_pos (show (1:ℝ) < A by exact_mod_cast hA)
  rw [div_sub' hl.ne', mul_comm (Real.log A), abs_div, abs_of_pos hl]
  apply (div_le_iff₀ hl).2
  rw [towerResidual hK hA]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact_mod_cast (abs_moebius_le_one (n := k))

def pairMoment (S : ℕ → ℝ) (I : Finset ℕ) := ∑ n ∈ I, S n * S (n+2)

def twinCount (I : Finset ℕ) := (I.filter fun n => n.Prime ∧ (n+2).Prime).card

theorem primeBit_abs (n : ℕ) : |primeBit n| ≤ 1 := by
  unfold primeBit
  split <;> simp

theorem pairError {p q : ℕ} {u v e : ℝ} (hu : |u - primeBit p| ≤ e)
    (hv : |v - primeBit q| ≤ e) :
    |u*v - primeBit p * primeBit q| ≤ 2*e + e^2 := by
  let a := primeBit p
  let b := primeBit q
  have he := (abs_nonneg _).trans hu
  have h₁ : |(u-a)*(v-b)| ≤ e*e := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) he
  have h₂ : |(u-a)*b| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (primeBit_abs q)).trans hu
  have h₃ : |a*(v-b)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (primeBit_abs p)).trans hv
  rw [show u*v - primeBit p * primeBit q = (u-a)*(v-b) + (u-a)*b + a*(v-b) by
    dsimp [a,b]; ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (by linarith))

theorem count_bits (I : Finset ℕ) : (twinCount I : ℝ) = ∑ p ∈ I, primeBit p * primeBit (p + 2) := by
  unfold twinCount
  have h' : ((I.filter fun p => p.Prime ∧ (p + 2).Prime).card : ℝ) =
      ∑ p ∈ I, if p.Prime ∧ (p + 2).Prime then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [h']
  apply sum_congr rfl
  intro p _
  by_cases h₁ : p.Prime <;> by_cases h₂ : (p + 2).Prime <;> simp [primeBit,h₁,h₂]

theorem momentError (S : ℕ → ℝ) (I : Finset ℕ) {e : ℝ}
    (h : ∀ p ∈ I, |S p - primeBit p| ≤ e ∧ |S (p + 2) - primeBit (p + 2)| ≤ e) :
    |pairMoment S I - twinCount I| ≤ (I.card : ℝ) * (2*e + e^2) := by
  rw [count_bits, pairMoment, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun p hp => pairError (h p hp).1 (h p hp).2

def dyadic (j : ℕ) : Finset ℕ := Ioc (2^j) (2^j*2)

theorem half_iff {I : Finset ℕ} {z : ℝ} (h : |z - twinCount I| < 1 / 2) :
    1 / 2 < z ↔ ∃ p ∈ I, p.Prime ∧ (p + 2).Prime := by
  rw [← Finset.filter_nonempty_iff, ← Finset.card_pos]
  change 1 / 2 < z ↔ 0 < twinCount I
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor
  · intro hz
    by_contra hn
    have he : twinCount I = 0 := by omega
    rw [he, Nat.cast_zero] at h₂
    linarith
  · intro ht
    have ho : (1:ℝ) ≤ twinCount I := by exact_mod_cast (show 1 ≤ twinCount I from ht)
    linarith

theorem twins_iff_moments {z : ℕ → ℝ} {M : ℕ}
    (h : ∀ j ≥ M, |z j - twinCount (dyadic j)| < 1 / 2) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1 / 2 < z j := by
  constructor
  · intro ht N
    obtain ⟨p,hp,h₁,h₂⟩ := ht (2^(N+M)+1)
    let j := Nat.log 2 (p-1)
    have hl : N+M ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
    have hpow : 0 < (2:ℕ)^(N+M) := by positivity
    have lo : 2^j ≤ p-1 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
    have hi : p-1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (p-1)
    rw [pow_succ] at hi
    exact ⟨j,by omega,(half_iff (h j (by omega))).2 ⟨p,mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩⟩
  · intro h' N
    obtain ⟨j,hj,hz⟩ := h' (N+M)
    obtain ⟨p,hp,h₁,h₂⟩ := (half_iff (h j (by omega))).1 hz
    have hl := (mem_Ioc.mp hp).1
    have hg : j < 2^j := Nat.lt_two_pow_self
    exact ⟨p,by omega,h₁,h₂⟩

open Classical in
/-- A channel is the weight of the integer root, or zero if it is absent. -/
theorem towerCenter_root {A k : ℕ} (ha : 1 < A) (hk : 0 < k) :
    towerCenter (Nat.log 2 (2*A)) A k =
      (if ∃ m : ℕ, m^k = A then Λ A else (0:ℝ)) := by
  classical
  by_cases hpow : IsPrimePow A
  · obtain ⟨p,e,hp,he,hA⟩ := (isPrimePow_nat_iff _).1 hpow
    have hmf : A.minFac = p := by rw [← hA, Nat.pow_minFac he.ne', hp.minFac_eq]
    have heq (b : ℕ) : A.minFac ^ b = A ↔ b = e := by
      rw [hmf, ← hA]
      exact (Nat.pow_right_injective hp.two_le).eq_iff
    have hr : (∃ m : ℕ, m^k = A) ↔ k ∣ e := by
      constructor
      · rintro ⟨m,hm⟩
        have hpm : IsPrimePow m := (isPrimePow_pow_iff hk.ne').mp (hm.symm ▸ hpow)
        obtain ⟨q,b,hq,hb,rfl⟩ := (isPrimePow_nat_iff _).1 hpm
        have hq' : A.minFac = q := by
          rw [← hm, Nat.pow_minFac hk.ne', Nat.pow_minFac hb.ne', hq.minFac_eq]
        have hbk : b*k = e := (heq _).mp (by rw [hq',pow_mul,hm])
        exact ⟨b,by rw [mul_comm, hbk]⟩
      · rintro ⟨b,hb⟩
        exact ⟨p^b,by rw [← pow_mul,mul_comm,← hb,hA]⟩
    have hmem : e ∈ Icc 1 (Nat.log 2 (2*A)) := by
      refine mem_Icc.mpr ⟨he,Nat.le_log_of_pow_le (by decide) ?_⟩
      have ht : 2^e ≤ A := hA ▸ (Nat.pow_le_pow_left hp.two_le e)
      omega
    unfold towerCenter
    rw [Finset.sum_eq_single_of_mem e hmem]
    · simp only [heq, true_and, hr]
    · intro b _ hb
      simp [heq,hb]
  · have hz : Λ A = 0 := vonMangoldt_eq_zero_iff.mpr hpow
    simp [towerCenter,hz]

def towerDepth (A : ℕ) := Nat.log 2 (2*A)

def towerReading (f : ℕ → ℕ → ℝ) (A : ℕ) :=
  towerSum (towerDepth A) (f A) / Real.log A

/-- Summed channel allowance. All actual zero estimates must be supplied separately. -/
def TowerBudget (f : ℕ → ℕ → ℝ) (M : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ j ≥ M, ∀ A : ℕ, 2^j < A → A ≤ 2^j*2+2 →
    (∑ k ∈ Icc 1 (towerDepth A), |f A k - towerCenter (towerDepth A) A k|) ≤
      e j * Real.log A

theorem TowerBudget.moment {f : ℕ → ℕ → ℝ} {M : ℕ} {e : ℕ → ℝ}
    (h : TowerBudget f M e) (j : ℕ) (hj : M ≤ j) :
    |pairMoment (towerReading f) (dyadic j) - twinCount (dyadic j)| ≤
      (2:ℝ)^j * (2*e j + (e j)^2) := by
  have hcard : (dyadic j).card = 2^j := by
    rw [dyadic, Nat.card_Ioc]
    omega
  have herr (A : ℕ) (hl : 2^j < A) (hu : A ≤ 2^j*2+2) :
      |towerReading f A - primeBit A| ≤ e j := by
    have hpow : 0 < (2:ℕ)^j := by positivity
    have hk : 1 ≤ towerDepth A := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
    exact towerError hk (by omega) _ (h j hj A hl hu)
  have hm := momentError (towerReading f) (dyadic j) (e := e j) (by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    exact ⟨herr p hl (by omega),herr (p + 2) (by omega) (by omega)⟩)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hm
  exact hm

theorem twins_iff_tower {f : ℕ → ℕ → ℝ} {M : ℕ} {e : ℕ → ℝ}
    (h : TowerBudget f M e)
    (hsmall : ∀ j ≥ M, (2:ℝ)^j * (2*e j + (e j)^2) < 1 / 2) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1 / 2 < pairMoment (towerReading f) (dyadic j) :=
  twins_iff_moments (z := fun j => pairMoment (towerReading f) (dyadic j))
    (M := M) fun j hj => (h.moment j hj).trans_lt (hsmall j hj)

/-- A signed sum for the kth power channel under the critical-line specialization.
The index set consists of labels so that repeated heights can be retained. -/
def cosineChannel (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → ℕ → Finset ℕ) (A k : ℕ) :=
  -(Real.exp (Real.log A / (2*k)) / ((k:ℝ)*A)) *
    ∑ j ∈ J A k, g (γ j / ((k:ℝ)*A)) * Real.cos (γ j * Real.log A / k)

theorem twins_iff_cosine_tower {g : ℝ → ℝ} {γ : ℕ → ℝ} {J : ℕ → ℕ → Finset ℕ}
    {M : ℕ} (h : TowerBudget (cosineChannel g γ J) M (fun j => 1 / (8 * (2:ℝ)^j))) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N,
      1 / 2 < pairMoment (towerReading (cosineChannel g γ J)) (dyadic j) := by
  apply twins_iff_tower h
  intro j _
  have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  generalize (2:ℝ)^j = x at *
  have hx : 0 < x := by linarith
  field_simp
  nlinarith

/-- Integer prime words only. For each k the finite sum has at most one summand. -/
def rootChannel (V : ℕ → ℕ → ℝ) (A k : ℕ) :=
  ∑ m ∈ (Icc 2 A).filter (fun m => m^k = A), V A m

theorem rootChannel_center {A k : ℕ} (ha : 1 < A) (hk : 0 < k) :
    rootChannel (fun _ m => Λ m) A k = towerCenter (towerDepth A) A k := by
  classical
  rw [towerDepth, towerCenter_root ha hk,rootChannel]
  split
  · rename_i h
    obtain ⟨m,hm⟩ := h
    have hml : 2 ≤ m := by
      by_contra h
      have hl : m ≤ 1 := by omega
      have hf : m^k ≤ 1^k := Nat.pow_le_pow_left hl k
      rw [hm,one_pow] at hf
      omega
    have hmu : m ≤ A := by
      rw [← hm]
      exact Nat.le_self_pow hk.ne' m
    have hmem : m ∈ (Icc 2 A).filter (fun m => m^k = A) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hml,hmu⟩,hm⟩
    rw [sum_eq_single_of_mem m hmem]
    · exact (vonMangoldt_apply_pow (n := m) hk.ne').symm.trans (congrArg (fun n => Λ n) hm)
    · intro b hb hne
      exact (hne (Nat.pow_left_injective hk.ne' ((mem_filter.mp hb).2.trans hm.symm))).elim
  · rename_i h
    apply sum_eq_zero
    intro m hm
    exact (h ⟨m,(mem_filter.mp hm).2⟩).elim

/-- Exact aggregate over the same integer words used in the cosine formula. -/
theorem rootInversion {A : ℕ} (ha : 1 < A) :
    towerSum (towerDepth A) (rootChannel (fun _ m => Λ m) A) =
      primeBit A * Real.log A := by
  have hk : 1 ≤ towerDepth A := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  rw [← towerCenter_exact hk ha]
  apply sum_congr rfl
  intro k h
  rw [rootChannel_center ha (mem_Icc.mp h).1]

def integerBand (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → Finset ℕ) (A m : ℕ) :=
  -(Real.sqrt m / A) * ∑ j ∈ J A, g (γ j / A) * Real.cos (γ j * Real.log m)

theorem twins_iff_integer_band {g : ℝ → ℝ} {γ : ℕ → ℝ} {J : ℕ → Finset ℕ}
    {M : ℕ} (h : TowerBudget (rootChannel (integerBand g γ J)) M (fun j => 1 / (8 * (2:ℝ)^j))) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N,
      1 / 2 < pairMoment (towerReading (rootChannel (integerBand g γ J))) (dyadic j) := by
  apply twins_iff_tower h
  intro j _
  have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  generalize (2:ℝ)^j = x at *
  have hx : 0 < x := by linarith
  field_simp
  nlinarith

/-- This third degree combination is evaluated on the original two scores. -/
def cubic (x y : ℝ) := x*y*(x+y-1)

def charge (n : ℕ) := (score n - primeBit n)^2

theorem cubicError {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    |cubic (score p) (score q) - primeBit p * primeBit q| ≤ charge p + charge q := by
  have hh (n : ℕ) (hn : 1 < n) (hn' : ¬ n.Prime) :
      0 ≤ score n ∧ score n ≤ 1 / 2 := by
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact ⟨div_nonneg vonMangoldt_nonneg hl.le,
      (div_le_iff₀ hl).2 (by linarith [nonprime_half hn hn'])⟩
  have hs (n : ℕ) (hn : 1 < n) (hn' : n.Prime) : score n = 1 := by
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    rw [score,vonMangoldt_apply_prime hn',div_self hl.ne']
  unfold charge cubic primeBit
  by_cases h₁ : p.Prime
  · rw [if_pos h₁, hs p hp h₁]
    by_cases h₂ : q.Prime
    · rw [if_pos h₂,hs q hq h₂]
      norm_num
    · rw [if_neg h₂, abs_le]
      constructor <;> nlinarith [sq_nonneg (score q)]
  · rw [if_neg h₁]
    by_cases h₂ : q.Prime
    · rw [if_pos h₂,hs q hq h₂,abs_le]
      constructor <;> nlinarith [sq_nonneg (score p)]
    · obtain ⟨a,b⟩ := hh p hp h₁
      obtain ⟨c,d⟩ := hh q hq h₂
      have he : |score p + score q - 1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [if_neg h₂,zero_mul,sub_zero,abs_mul,sub_zero,sub_zero]
      apply (mul_le_of_le_one_right (abs_nonneg _) he).trans
      rw [abs_of_nonneg (mul_nonneg a c)]
      nlinarith [sq_nonneg (score p - score q)]

theorem cubicBlock (I : Finset ℕ) (h : ∀ p ∈ I, 1 < p) :
    |(∑ p ∈ I, cubic (score p) (score (p + 2))) - twinCount I| ≤
      ∑ p ∈ I, (charge p + charge (p + 2)) := by
  rw [count_bits, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have hl := h p hp
  exact cubicError hl (by omega)

/-- The height A may be any positive integer multiple of the word m. -/
theorem sampling_multiple {A m n : ℕ} (hA : 0 < A) (hm : 0 < m) (hn : 0 < n)
    (hd : m ∣ A) (hne : n ≠ m) (r : ℕ) :
    |sample (Real.pi * A * Real.log ((n : ℝ) / m)) ^ r| ≤
      (|(n : ℝ) - m| / m) ^ r := by
  have ha : (0:ℝ) < A := by exact_mod_cast hA
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hx : (0:ℝ) < (n:ℝ) / m := by positivity
  have hnx : (n:ℝ) / m ≠ 1 := by
    rw [Ne,div_eq_one_iff_eq hmp.ne']
    exact_mod_cast hne
  have he : (n:ℝ) / m - 1 = ((n:ℝ) - m) / m := by field_simp
  obtain ⟨d,hd⟩ := hd
  have hj : (((d:ℤ) * ((n:ℤ) - m) : ℤ) : ℝ) = (A:ℝ) * ((n:ℝ) / m - 1) := by
    rw [hd,he]
    push_cast
    field_simp <;> ring
  have h := log_sample ha hx hnx _ hj
  rw [he,abs_div,abs_of_pos hmp] at h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h r

/-- A sufficient signed comparison with an auxiliary contribution, e.g. the
semiprime moment. Only a strict surplus above one half is required. -/
theorem twins_iff_surplus {f : ℕ → ℕ → ℝ} {M : ℕ} {e : ℕ → ℝ}
    (h : TowerBudget f M e)
    (hsmall : ∀ j ≥ M, (2:ℝ)^j * (2*e j + (e j)^2) < 1 / 2)
    {U C : ℕ → ℝ}
    (hs : ∀ j, U j = pairMoment (towerReading f) (dyadic j) + C j) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, C j + 1 / 2 < U j := by
  rw [twins_iff_tower h hsmall]
  apply forall_congr'
  intro N
  apply exists_congr
  intro j
  have he : C j + 1 / 2 < U j ↔ 1 / 2 < pairMoment (towerReading f) (dyadic j) := by
    rw [hs j]
    constructor <;> intro ht <;> linarith
  rw [he]


/-- Keep the two linear terms signed, as well as the quadratic remainder. -/
theorem signedExpansion (S : ℕ → ℝ) (I : Finset ℕ) :
    pairMoment S I - twinCount I =
      ∑ p ∈ I, ((S p - primeBit p) * primeBit (p + 2) +
        primeBit p * (S (p + 2) - primeBit (p + 2)) +
        (S p - primeBit p) * (S (p + 2) - primeBit (p + 2))) := by
  rw [count_bits, pairMoment, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem sparseError (S : ℕ → ℝ) (I : Finset ℕ) {e : ℝ}
    (h : ∀ p ∈ I, |S p - primeBit p| ≤ e ∧ |S (p + 2) - primeBit (p + 2)| ≤ e) :
    |pairMoment S I - twinCount I| ≤
      e * (∑ p ∈ I, (primeBit p + primeBit (p + 2))) + (I.card : ℝ) * e^2 := by
  rw [signedExpansion]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu,hv⟩ := h p hp
  have he := (abs_nonneg _).trans hu
  have hb (q : ℕ) : 0 ≤ primeBit q := by unfold primeBit; split <;> simp
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (hb p),abs_of_nonneg (hb (p + 2)),
      add_comm (primeBit p),mul_add,mul_comm e (primeBit p)]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (hb _)) (mul_le_mul_of_nonneg_left hv (hb _))
  · rw [abs_mul, sq]
    exact mul_le_mul hu hv (abs_nonneg _) he

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.exponent_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponent_sum

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.towerCenter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms towerCenter_exact

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.towerResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms towerResidual

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.towerError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms towerError

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.momentError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms momentError

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.half_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_iff

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_moments

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.towerCenter_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms towerCenter_root

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.TowerBudget.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TowerBudget.moment

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_tower

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_cosine_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_cosine_tower

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.rootChannel_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootChannel_center

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.rootInversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootInversion

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_integer_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_integer_band

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.cubicError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubicError

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.cubicBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubicBlock

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.sampling_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampling_multiple

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_surplus

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.signedExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedExpansion

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.sparseError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseError

end RiemannResearch.Analysis.PrimeWordSampling
