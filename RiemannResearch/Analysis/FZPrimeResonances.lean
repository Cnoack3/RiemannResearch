import RiemannResearch.Analysis.FZGroupedGram
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Exact prime resonances in the signed Gaussian criterion

Source: user-provided argument. For n = p^e r, the key is (r,q*e+a*j).
The integer p^(q*e+a*j) * r^q certifies injectivity even for q > 1.
No rational approximations to logarithms and no reducedness assumption on a/q.
-/

noncomputable section
open scoped Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

def primeKey (p a q : ℕ) (i : ℕ × ℕ) : ℕ × ℕ :=
  (i.2 / p ^ i.2.factorization p, q * i.2.factorization p + a * i.1)

def primeFrequency (α : ℝ) (p q : ℕ) (z : ℕ × ℕ) : ℝ :=
  -Real.log (↑(p ^ z.2 * z.1 ^ q : ℕ) : ℝ) / (q * α)

variable {α : ℝ} {p a q : ℕ}

theorem primeKey_valid (hp : p.Prime) {i : ℕ × ℕ} (hn : 0 < i.2) :
    0 < (primeKey p a q i).1 ∧ ¬ p ∣ (primeKey p a q i).1 :=
  ⟨Nat.ordCompl_pos p hn.ne', Nat.not_dvd_ordCompl hp hn.ne'⟩

theorem primeFrequency_inj (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    {z w : ℕ × ℕ} (hz : 0 < z.1 ∧ ¬p ∣ z.1) (hw : 0 < w.1 ∧ ¬p ∣ w.1)
    (he : primeFrequency α p q z = primeFrequency α p q w) : z = w := by
  have hp' := hp.pos
  have hz' := hz.1
  have hw' := hw.1
  unfold primeFrequency at he
  have hd := congrArg (fun t => t * ((q:ℝ) * α)) he
  simp only [div_mul_cancel₀ _ (by positivity : (q:ℝ) * α ≠ 0), neg_inj] at hd
  have h : p ^ z.2 * z.1 ^ q = p ^ w.2 * w.1 ^ q := by
    exact_mod_cast Real.log_injOn_pos (show 0 < (↑(p ^ z.2 * z.1 ^ q : ℕ) : ℝ) by positivity)
      (show 0 < (↑(p ^ w.2 * w.1 ^ q : ℕ) : ℝ) by positivity) hd
  have hr : z.1 ^ q = w.1 ^ q := by
    have e := congrArg (fun n : ℕ => n / p ^ n.factorization p) h
    exact (Nat.ordCompl_pow_mul_of_not_dvd z.2 hp
      (fun h => hz.2 (hp.dvd_of_dvd_pow h))).symm.trans
        (e.trans (Nat.ordCompl_pow_mul_of_not_dvd w.2 hp (fun h => hw.2 (hp.dvd_of_dvd_pow h))))
  rw [hr] at h
  have hk : p ^ z.2 = p ^ w.2 := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < w.1 ^ q) h
  exact Prod.ext ((Nat.pow_left_inj hq.ne').mp hr) ((pow_right_strictMono₀ hp.one_lt).injective hk)

theorem primeFrequency_key (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (hr : (q:ℝ) * (2*π*α) = a * Real.log p) (j n : ℕ) (hn : 0 < n) :
    -2 * π * j + -Real.log n / α = primeFrequency α p q (primeKey p a q (j,n)) := by
  have hp' := hp.pos
  have hcode : p ^ (q * n.factorization p + a*j) * (n / p ^ n.factorization p) ^ q =
      p^(a*j) * n^q := by
    conv_rhs => rhs; lhs; rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n.factorization p) q, pow_add]
    ac_rfl
  simp only [primeFrequency, primeKey, hcode, Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_mul]
  field_simp
  linear_combination -(j:ℝ) * hr

theorem prime_collision_iff (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (hr : (q:ℝ) * (2*π*α) = a * Real.log p) {j n k m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    -2 * π * j + -Real.log n / α = -2 * π * k + -Real.log m / α ↔
      primeKey p a q (j,n) = primeKey p a q (k,m) := by
  rw [primeFrequency_key ha hp hq hr j n hn, primeFrequency_key ha hp hq hr k m hm]
  exact ⟨primeFrequency_inj ha hp hq (primeKey_valid hp hn) (primeKey_valid hp hm),
    congrArg (primeFrequency α p q)⟩

/-- The normalized dyadic step turns coincidences into literal integer equalities. -/
theorem dyadic_collision_iff (ha : 0 < α) (hr : 2*π*α = Real.log 2)
    {j n k m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    -2 * π * j + -Real.log n / α = -2 * π * k + -Real.log m / α ↔
      2^j * n = 2^k * m := by
  have h (u v : ℕ) (hv : 0 < v) :
      -2 * π * u + -Real.log v / α = -Real.log (↑(2^u * v : ℕ) : ℝ) / α := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    field_simp
    linear_combination -(u:ℝ) * hr
  rw [h j n hn, h k m hm]
  constructor
  · intro e
    have hl := congrArg (fun t => t * α) e
    simp only [div_mul_cancel₀ _ ha.ne', neg_inj] at hl
    exact_mod_cast Real.log_injOn_pos (show 0 < (↑(2^j * n : ℕ) : ℝ) by positivity)
      (show 0 < (↑(2^k * m : ℕ) : ℝ) by positivity) hl
  · intro e
    rw [e]

def primeSpectrum (α : ℝ) (p a q X N : ℕ) (v : ℝ) (M : ℕ) :=
  (productSpectrum α X N v M).grouped (primeKey p a q) (primeFrequency α p q)

theorem prime_spectrum (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (hr : (q:ℝ) * (2*π*α) = a * Real.log p) (X N : ℕ) (v : ℝ) (M : ℕ) :
    (retainedSpectrum α X N v M).SameSpectrum (primeSpectrum α p a q X N v M) := by
  intro F
  rw [product_spectrum α X N v M F]
  refine FrequencyList.same_grouped _ _ _ ?_ F
  intro i hi
  exact primeFrequency_key ha hp hq hr _ _ (Finset.mem_Icc.mp (Finset.mem_product.mp hi).2).1

theorem prime_spectrum_injective (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (a X N : ℕ) (v : ℝ) (M : ℕ) :
    let P := primeSpectrum α p a q X N v M
    Set.InjOn P.freq (P.support : Set (ℕ × ℕ)) := by
  intro P z hz w hw e
  have hv (x : ℕ × ℕ) (hx : x ∈ P.support) : 0 < x.1 ∧ ¬p ∣ x.1 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact primeKey_valid hp (Finset.mem_Icc.mp (Finset.mem_product.mp hi).2).1
  exact primeFrequency_inj ha hp hq (hv z hz) (hv w hw) e

theorem prime_gram (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (hr : (q:ℝ) * (2*π*α) = a * Real.log p) (S : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :
    signedGram α S X N v M = (primeSpectrum α p a q X N v M).gram (1 / (α*S)^2) :=
  (prime_spectrum ha hp hq hr X N v M).gram_eq _

/-- Every off-diagonal pair now has strictly different frequencies. -/
theorem prime_near_split (ha : 0 < α) (hp : p.Prime) (hq : 0 < q)
    (hr : (q:ℝ) * (2*π*α) = a * Real.log p) {S : ℝ} (hs : 1 ≤ S) (δ : ℝ) (X : ℕ) (v : ℝ) :
    let P := primeSpectrum α p a q X (sectionLength S) v ⌈δ * Real.log S⌉₊
    nearTrace α S δ X v = P.rawDiagonal + P.nearOffDiagonal (1 / (α*S)^2) S := by
  dsimp only
  rw [nearTrace, (prime_spectrum ha hp hq hr _ _ _ _).near_eq, FrequencyList.near_split _ _ hs]

#print axioms prime_collision_iff
#print axioms dyadic_collision_iff
#print axioms prime_spectrum_injective
#print axioms prime_near_split

end RiemannResearch.Analysis.FZInterval
