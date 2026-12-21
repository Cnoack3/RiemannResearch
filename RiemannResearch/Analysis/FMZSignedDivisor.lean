import RiemannResearch.Analysis.FMZPairedArcTail
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
Signed divisor residual for the FMZ filter. The two levels are logarithms.
No distribution estimate for shifted primes is assumed by the finite identities.
-/
noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology
namespace RiemannResearch.Analysis.FMZArcMargin.Divisor

def ramp (b r : ℝ) : ℝ := max (b-r) 0

def slope (a b t : ℝ) : ℝ := (t-b)/(b-a)

def kernel (a b t r : ℝ) : ℝ :=
  t-r - ramp b r - slope a b t * (ramp b r - ramp a r)

theorem small {a b t r : ℝ} (hab : a < b) (hr : r ≤ a) :
    kernel a b t r = 0 := by
  unfold kernel slope ramp
  rw [max_eq_left (by linarith : 0 ≤ b-r), max_eq_left (by linarith : 0 ≤ a-r)]
  have hne := (sub_pos.mpr hab).ne'
  field_simp [hne]
  <;> ring

theorem middle {a b t r : ℝ} (hab : a < b) (ha : a ≤ r) (hb : r ≤ b) :
    kernel a b t r = slope a b t * (r-a) := by
  unfold kernel slope ramp
  rw [max_eq_left (by linarith : 0 ≤ b-r), max_eq_right (by linarith : a-r ≤ 0)]
  have hne := (sub_pos.mpr hab).ne'
  field_simp [hne]
  <;> ring

theorem high {a b t r : ℝ} (hab : a < b) (hr : b ≤ r) :
    kernel a b t r = t-r := by
  unfold kernel ramp
  rw [max_eq_right (by linarith : b-r ≤ 0), max_eq_right (by linarith : a-r ≤ 0)]
  ring

theorem kernel_nonneg {a b t r : ℝ} (hab : a < b) (hb : b ≤ t) (hr : r ≤ t) :
    0 ≤ kernel a b t r := by
  rcases le_total r a with h|h
  · rw [small hab h]
  rcases le_total r b with g|g
  · rw [middle hab h g]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hab.le))
      (sub_nonneg.mpr h)
  rw [high hab g]
  exact sub_nonneg.mpr hr

def shortSum (b : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * ramp b (Real.log d)

def model (a b : ℝ) (m : ℕ) : ℝ :=
  shortSum b m + slope a b (Real.log m) * (shortSum b m - shortSum a m)

def residual (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * kernel a b (Real.log m) (Real.log d)

theorem support {a b : ℝ} {m : ℕ} (hab : a < b) (hb : b ≤ Real.log m) :
    residual a b m =
      ∑ d ∈ m.divisors.filter (fun d : ℕ => a < Real.log d ∧ d ≠ m),
        (μ d : ℝ) * kernel a b (Real.log m) (Real.log d) := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hn
  by_cases h : d = m
  · subst d
    rw [high hab hb, sub_self, mul_zero]
  have he : Real.log d ≤ a := le_of_not_gt fun h' => hn (mem_filter.mpr ⟨hd,h',h⟩)
  rw [small hab he, mul_zero]

theorem prime_zero {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ Real.log m) (hp : m.Prime) : residual a b m = 0 := by
  rw [support hab hb]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hl,hn⟩ := mem_filter.mp hd
  rcases (Nat.dvd_prime hp).mp (Nat.mem_divisors.mp hd).1 with h|h
  · subst d
    simp at hl
    exact False.elim ((not_lt.mpr ha) hl)
  exact False.elim (hn h)

theorem decompose (a b : ℝ) {m : ℕ} (hm : 1 < m) :
    residual a b m + model a b m = Λ m := by
  have hz : ∑ d ∈ m.divisors, (μ d : ℝ) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ne_of_gt hm]
  have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := m)
  simp only [ArithmeticFunction.log_apply] at hlog
  calc
    _ = ∑ d ∈ m.divisors, (μ d : ℝ) * (Real.log m - Real.log d) := by
      unfold residual model shortSum
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      unfold kernel
      ring
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hz, hlog]
      ring

/-- The extrapolation term is controlled by prefix discrepancies, without
taking absolute values inside the signed short sum. -/
theorem tilt_bound (f w : ℕ → ℝ) (n : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hw : Monotone w) (h0 : 0 ≤ w 0)
    (hf : ∀ k ≤ n, |∑ i ∈ range k, f i| ≤ E) :
    |∑ i ∈ range n, w i * f i| ≤ 2 * w n * E := by
  have aux (k : ℕ) (hk : k ≤ n) :
      |w k * (∑ i ∈ range k, f i) - ∑ i ∈ range k, w i * f i| ≤ w k * E := by
    induction k with
    | zero => simpa using mul_nonneg h0 hE
    | succ k ih =>
      have hl := Nat.le_of_succ_le hk
      rw [sum_range_succ, sum_range_succ]
      rw [show w (k+1) * ((∑ i ∈ range k, f i) + f k) -
          ((∑ i ∈ range k, w i * f i) + w k * f k) =
          (w k * (∑ i ∈ range k, f i) - ∑ i ∈ range k, w i * f i) +
          (w (k+1)-w k) * ((∑ i ∈ range k, f i) + f k) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ k))), ← sum_range_succ]
      nlinarith [ih hl, mul_le_mul_of_nonneg_left (hf (k+1) hk)
        (sub_nonneg.mpr (hw (Nat.le_succ k)))]
  have hn := h0.trans (hw (Nat.zero_le n))
  have ha := abs_sub (w n * (∑ i ∈ range n, f i))
    (w n * (∑ i ∈ range n, f i) - ∑ i ∈ range n, w i * f i)
  rw [sub_sub_cancel, abs_mul, abs_of_nonneg hn] at ha
  linarith [aux n le_rfl, mul_le_mul_of_nonneg_left (hf n le_rfl) hn]

/-- One signed sum over all rows. Weights can include normalization and the
negative competing modes. The partner in row i is p i + h i. -/
def rows {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p h : ι → ℕ)
    (f : ℕ → ℝ) : ℝ := ∑ i ∈ s, w i * f (p i + h i)

theorem signed_split {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p h : ι → ℕ)
    (a b : ℝ) (hp : ∀ i ∈ s, (p i).Prime) :
    rows s w p h (residual a b) + rows s w p h (model a b) =
      rows s w p h (fun n => Λ n) := by
  unfold rows
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add, decompose a b ((hp i hi).one_lt.trans_le (Nat.le_add_right _ _))]

/-- Transfer a frequent lower bound with no fixed loss of margin. The error
includes the model minus the major arc and any prime-power or truncation errors. -/
theorem transfer {minor balance err : ℕ → ℝ} {c : ℝ}
    (he : Tendsto err atTop (𝓝 0))
    (hid : ∀ᶠ k in atTop, minor k = balance k + err k)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, c - ε ≤ balance k) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, c - ε ≤ minor k := by
  intro ε hε
  have hu : ∀ᶠ k in atTop, -ε/2 < err k :=
    he.eventually (lt_mem_nhds (by linarith))
  apply ((hc (ε/2) (by linarith)).and_eventually (hid.and hu)).mono
  intro k hk
  linarith [hk.1, hk.2.1, hk.2.2]

end RiemannResearch.Analysis.FMZArcMargin.Divisor
