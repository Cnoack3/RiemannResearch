import RiemannResearch.Analysis.HankelMobiusBound
import RiemannResearch.Analysis.HankelMobiusDiagonal
import RiemannResearch.Analysis.HankelMobiusGrid
import RiemannResearch.Analysis.HankelMobiusEnergy
import RiemannResearch.Analysis.HankelMobiusProfile
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp

/-!
# The gcd-six signed energy and a compensated divisibility test

Source: the user's continuous Möbius energy note and follow-up question,
21 December 2026. Use its exact Gaussian support, both orders of each pair
and the continuous kernel including the diagonal. The finite identities
are unconditional. The contour input for the simplicity criterion is
stated explicitly and remains to be formalized. The arithmetic saving
is a separate open problem.
-/

noncomputable section
open MeasureTheory Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

/-- Contribution from one ordered pair. -/
def pairTerm (H : ℝ) (k n m : ℕ) : ℝ :=
  weight k n * weight k m * kernel H (Real.log n - Real.log m)

/-- Contribution of all pairs with gcd exactly d. -/
def gcdEnergy (d : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  k * ∑ n ∈ support k, ∑ m ∈ support k,
    if n.gcd m = d then pairTerm H k n m else 0

/-- A quadratic sum on a subset of the original support. -/
def blockEnergy (H : ℝ) (k : ℕ) (S : Finset ℕ) : ℝ :=
  k * ∑ n ∈ S, ∑ m ∈ S, pairTerm H k n m

theorem block_integral (H : ℝ) (k : ℕ) (S : Finset ℕ) :
    blockEnergy H k S = k * ∫ t in (0 : ℝ)..H,
      ((∑ n ∈ S, weight k n * Real.cos (t * Real.log n))^2 +
       (∑ n ∈ S, weight k n * Real.sin (t * Real.log n))^2) := by
  have inner (t : ℝ) :
      (∑ n ∈ S, weight k n * Real.cos (t * Real.log n))^2 +
      (∑ n ∈ S, weight k n * Real.sin (t * Real.log n))^2 =
      ∑ n ∈ S, ∑ m ∈ S,
        weight k n * weight k m * Real.cos (t * (Real.log n - Real.log m)) := by
    rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_sub, Real.cos_sub]
    ring
  simp_rw [inner]
  unfold blockEnergy
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, kernel_eq, pairTerm]
    · intro m _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem block_nonneg {H : ℝ} (hH : 0 ≤ H) (k : ℕ) (S : Finset ℕ) :
    0 ≤ blockEnergy H k S := by
  rw [block_integral]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply intervalIntegral.integral_nonneg hH
  intro t _
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Both entries are multiples of q, with no coprimality restriction. -/
def multiples (q : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  blockEnergy H k ((support k).filter fun n => q ∣ n)

theorem multiples_eq (q : ℕ) (H : ℝ) (k : ℕ) :
    multiples q H k = k * ∑ n ∈ support k, ∑ m ∈ support k,
      if q ∣ n.gcd m then pairTerm H k n m else 0 := by
  unfold multiples blockEnergy
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : q ∣ n
  · simp only [hn, if_true, Finset.sum_filter, Nat.dvd_gcd_iff, true_and]
  · simp [hn, Nat.dvd_gcd_iff]

private theorem pair_inversion {d g N : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hle : g ≤ N) (x : ℝ) :
    (if g = d then x else 0) =
      ∑ j ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius j : ℝ) *
        (if d*j ∣ g then x else 0) := by
  by_cases h : d ∣ g
  · have hp : 0 < g / d := Nat.div_pos (Nat.le_of_dvd hg h) hd
    have he : ((Finset.Icc 1 N).filter fun j => d*j ∣ g) = (g/d).divisors := by
      ext j
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors,
        Nat.dvd_div_iff_mul_dvd h]
      constructor
      · exact fun hj => ⟨hj.2, hp.ne'⟩
      · intro hj
        have hj' := (Nat.dvd_div_iff_mul_dvd h).mpr hj.1
        exact ⟨⟨Nat.pos_of_dvd_of_pos hj' hp,
          (Nat.le_of_dvd hp hj').trans ((Nat.div_le_self _ _).trans hle)⟩,hj.1⟩
    have hsum : (∑ j ∈ (g/d).divisors, ArithmeticFunction.moebius j) =
        (if g/d = 1 then (1 : ℤ) else 0) := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
      rfl
    have h1 : g/d = 1 ↔ g = d := by
      rw [Nat.div_eq_iff_eq_mul_left hd h, one_mul]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, he, ← Finset.sum_mul, ← Int.cast_sum, hsum]
    simp [h1]
  · have hne : g ≠ d := by rintro rfl; exact h (dvd_refl _)
    have hn (j : ℕ) : ¬d*j ∣ g := fun hj => h (dvd_trans (dvd_mul_right d j) hj)
    simp [hne, hn]

/-- Möbius inversion up to any cutoff covering every index in the support. -/
theorem gcd_inversion {d N : ℕ} (hd : 0 < d) (H : ℝ) (k : ℕ)
    (hN : ∀ n ∈ support k, n ≤ N) :
    gcdEnergy d H k = ∑ j ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius j : ℝ) * multiples (d*j) H k := by
  unfold gcdEnergy
  simp_rw [multiples_eq, mul_left_comm (ArithmeticFunction.moebius _ : ℝ) (k : ℝ)]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
  have hg := Nat.gcd_pos_of_pos_left m hn'
  have hl := (Nat.le_of_dvd hn' (Nat.gcd_dvd_left n m)).trans (hN n hn)
  exact pair_inversion hd hg hl _

/-- The complementary block uses multiples of 6 coprime to the index j. -/
def excluded (j : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  blockEnergy H k ((support k).filter fun n => 6 ∣ n ∧ Nat.Coprime n j)

/-- A signed difference with no gcd condition between the two entries. -/
def compensated (D : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius j : ℝ) *
    (multiples (6*j) H k - excluded j H k / j)

/-- Use only indices coprime to 6. The center term is zero for the others. -/
def centered (D : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius j : ℝ) * (excluded j H k / j)

/-- Exact remainder of the compensated truncation. -/
theorem compensation_exact {D N : ℕ} (hD : D ≤ N) (H : ℝ) (k : ℕ)
    (hN : ∀ n ∈ support k, n ≤ N) :
    gcdEnergy 6 H k - compensated D H k =
      centered D H k + ∑ j ∈ Finset.Ioc D N,
        (ArithmeticFunction.moebius j : ℝ) * multiples (6*j) H k := by
  have he : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
  rw [gcd_inversion (by decide : 0 < 6) H k hN, he, Finset.sum_union hd]
  unfold compensated centered
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The first nontrivial compensated term, using only divisibility by 6 and 5. -/
def fiveContrast (H : ℝ) (k : ℕ) : ℝ := excluded 5 H k / 5 - multiples 30 H k

/-- The liminf test in a form valid even when the quotient is unbounded. -/
def QuadraticSaving (F : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ᶠ k : ℕ in atTop, F k ≤ c * (k : ℝ)^2

/-- The normalized leading-term input. For the empty or simple case it
only asks for o(k²). For the other case, the contour proof gives a
positive constant times k^(4(M-1)-2). -/
def DivisorProfile (H : ℝ) (F : ℕ → ℝ) : Prop :=
  (exponent H = 0 → Tendsto (fun k : ℕ => F k / (k : ℝ)^2) atTop (𝓝 0)) ∧
  (exponent H ≠ 0 → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun k : ℕ => F k / (k : ℝ)^(exponent H - 2)) atTop (𝓝 c))

theorem quadratic_iff_of_profile {H : ℝ} {F : ℕ → ℝ} (hp : DivisorProfile H F) :
    QuadraticSaving F ↔ ∀ z ∈ cutoff H, zeroMult z = 1 := by
  rw [← exponent_zero_iff]
  constructor
  · intro hs
    by_contra he
    obtain ⟨c,hc,ht⟩ := hp.2 he
    obtain ⟨k,hlo,hhi,hk⟩ := ((hs _ (half_pos hc)).and_eventually
      ((ht.eventually (Ioi_mem_nhds (half_lt_self hc))).and
        (eventually_ge_atTop (1 : ℕ)))).exists
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
    have hh : 2 ≤ exponent H - 2 := by unfold exponent at *; omega
    exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk1 hh) (half_pos hc).le)))
      ((lt_div_iff₀ (pow_pos hk0 _)).mp hhi)
  · intro he c hc
    apply Eventually.frequently
    filter_upwards [(hp.1 he).eventually (Iio_mem_nhds hc),
      eventually_gt_atTop (0 : ℕ)] with k hlt hk
    exact ((div_lt_iff₀ (show 0 < (k : ℝ)^2 by positivity)).mp hlt).le

/-- One-sided transfer, keeping the signed difference. -/
theorem quadratic_transfer {F G : ℕ → ℝ} (h : QuadraticSaving G)
    (err : ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop, F k - G k ≤ c * (k : ℝ)^2) :
    QuadraticSaving F := by
  intro c hc
  apply ((h _ (half_pos hc)).and_eventually (err _ (half_pos hc))).mono
  rintro k ⟨h1,h2⟩
  linarith

/-- Conditional transfer to all actual nontrivial zeros. -/
theorem simple_iff_quadratic (rh : RiemannHypothesis) (F : ℝ → ℕ → ℝ)
    (hp : ∀ H, Regular H → DivisorProfile H (F H)) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
      ∀ A : ℝ, ∃ H : ℝ, A < H ∧ Regular H ∧ QuadraticSaving (F H) := by
  constructor
  · intro hs A
    obtain ⟨H,hA,hH⟩ := regular_above A
    exact ⟨H,hA,hH,(quadratic_iff_of_profile (hp H hH)).mpr
      fun z hz => hs z (mem_cutoff.mp hz).1⟩
  · intro h
    apply (simple_iff_saturated rh).mpr
    intro A
    obtain ⟨H,hA,hH,hs⟩ := h A
    exact ⟨H,hA.le,hH.1.le,(saturated_iff rh hH.1.le).mpr
      ((quadratic_iff_of_profile (hp H hH)).mp hs)⟩

/-- For the two concrete tests the positive constants need not agree. -/
theorem five_iff_six {H : ℝ} (h5 : DivisorProfile H (fiveContrast H))
    (h6 : DivisorProfile H (gcdEnergy 6 H)) :
    QuadraticSaving (fiveContrast H) ↔ QuadraticSaving (gcdEnergy 6 H) :=
  (quadratic_iff_of_profile h5).trans (quadratic_iff_of_profile h6).symm

/-- A relative remainder is enough even if the signed main term diverges
after division by k². No global bound on F or G is assumed. -/
theorem relative_iff {F G : ℕ → ℝ}
    (err : ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop,
      |F k - G k| ≤ |F k| / 2 + c * (k : ℝ)^2) :
    QuadraticSaving G ↔ QuadraticSaving F := by
  constructor
  · intro h c hc
    have h4 : 0 < c / 4 := by positivity
    apply ((h _ h4).and_eventually (err _ h4)).mono
    rintro k ⟨hg, hdiff⟩
    rcases le_total (F k) 0 with hneg | hpos
    · exact hneg.trans (by positivity)
    · rw [abs_of_nonneg hpos] at hdiff
      linarith [(abs_le.mp hdiff).2]
  · intro h c hc
    have h4 : 0 < c / 4 := by positivity
    apply ((h _ h4).and_eventually (err _ h4)).mono
    rintro k ⟨hf, hdiff⟩
    have hc' : 0 ≤ c * (k : ℝ)^2 := by positivity
    rcases le_total (F k) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hdiff
      linarith [(abs_le.mp hdiff).1]
    · rw [abs_of_nonneg hpos] at hdiff
      linarith [(abs_le.mp hdiff).1]

/-- The moving cutoff is allowed to vary with k. The displayed estimate
is for the *sum* of the centering term and the signed tail. -/
theorem compensated_iff_six (D N : ℕ → ℕ) (H : ℝ)
    (size : ∀ᶠ k : ℕ in atTop, D k ≤ N k ∧ ∀ n ∈ support k, n ≤ N k)
    (err : ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop,
      |centered (D k) H k + ∑ j ∈ Finset.Ioc (D k) (N k),
        (ArithmeticFunction.moebius j : ℝ) * multiples (6*j) H k| ≤
        |gcdEnergy 6 H k| / 2 + c * (k : ℝ)^2) :
    QuadraticSaving (fun k => compensated (D k) H k) ↔
      QuadraticSaving (gcdEnergy 6 H) := by
  apply relative_iff
  intro c hc
  filter_upwards [size, err c hc] with k hk h
  rw [compensation_exact hk.1 H k hk.2]
  exact h

/-- The closed additive strip. Diagonal terms are kept if they are present. -/
def closeSix (B n m : ℕ) : Prop :=
  n.gcd m = 6 ∧ n ≤ m + B ∧ m ≤ n + B

instance (B n m : ℕ) : Decidable (closeSix B n m) := by
  unfold closeSix
  infer_instance

def nearSix (B : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  k * ∑ n ∈ support k, ∑ m ∈ support k,
    if closeSix B n m then pairTerm H k n m else 0

theorem kernel_abs {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |kernel H x| ≤ H := by
  rw [← kernel_eq, ← Real.norm_eq_abs]
  have h : ∀ t ∈ Set.uIoc 0 H, ‖Real.cos (t*x)‖ ≤ (1 : ℝ) :=
    fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  simpa only [sub_zero, abs_of_nonneg hH, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

private theorem near_row (B k n : ℕ) :
    (∑ m ∈ support k, if closeSix B n m then weight k n ^ 2 else 0) ≤
      ((2*B+1 : ℕ) : ℝ) * weight k n ^ 2 := by
  have hs : ((support k).filter (closeSix B n)) ⊆ Finset.Icc (n-B) (n+B) := by
    intro m hm
    obtain ⟨_,_,h₁,h₂⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega,h₂⟩
  have hc : ((support k).filter (closeSix B n)).card ≤ 2*B+1 := by
    apply (Finset.card_le_card hs).trans
    rw [Nat.card_Icc]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

/-- This estimate uses no analytic profile, RH, or simplicity input. -/
theorem near_bound (B : ℕ) {H : ℝ} (hH : 0 ≤ H) (k : ℕ) :
    |nearSix B H k| ≤ H * ((2*B+1 : ℕ) : ℝ) * (k * diag k) := by
  let f : ℕ → ℕ → ℝ := fun n m => if closeSix B n m then weight k n ^ 2 else 0
  have hf : (∑ n ∈ support k, ∑ m ∈ support k, f n m) ≤
      ((2*B+1 : ℕ) : ℝ) * diag k := by
    unfold diag
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => near_row B k n
  have hs : (∑ n ∈ support k, ∑ m ∈ support k, f m n) =
      ∑ n ∈ support k, ∑ m ∈ support k, f n m := Finset.sum_comm
  have hp (n m : ℕ) :
      |if closeSix B n m then pairTerm H k n m else 0| ≤ H / 2 * (f n m + f m n) := by
    have he : closeSix B m n ↔ closeSix B n m := by
      unfold closeSix
      rw [Nat.gcd_comm m n]
      exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩, fun h => ⟨h.1,h.2.2,h.2.1⟩⟩
    unfold f
    by_cases hn : closeSix B n m
    · simp only [he, hn, if_true, pairTerm, abs_mul]
      apply (mul_le_mul_of_nonneg_left (kernel_abs hH _) (mul_nonneg (abs_nonneg _)
        (abs_nonneg _))).trans
      have hab : |weight k n| * |weight k m| ≤ (weight k n ^ 2 + weight k m ^ 2) / 2 := by
        nlinarith [sq_nonneg (|weight k n| - |weight k m|), sq_abs (weight k n),
          sq_abs (weight k m)]
      linarith [mul_le_mul_of_nonneg_right hab hH]
    · simp [he, hn]
  unfold nearSix
  rw [abs_mul, Nat.abs_cast]
  calc
    _ ≤ (k : ℝ) * ∑ n ∈ support k, ∑ m ∈ support k,
        H / 2 * (f n m + f m n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun n _ => ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hp n m)
    _ = (k : ℝ) * H * (∑ n ∈ support k, ∑ m ∈ support k, f n m) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hs]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ (k : ℝ) * H by positivity)).trans ?_
      exact le_of_eq (by ring)

/-- The signed strip is negligible on the quadratic scale for every B=o(k²). -/
theorem near_limit (B : ℕ → ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hb : Tendsto (fun k : ℕ => ((B k : ℝ) / (k : ℝ)^2)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => nearSix (B k) H k / (k : ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hd : Tendsto (fun k : ℕ => (k : ℝ) * diag k) atTop (𝓝 diagonalConstant) :=
    sharp_diagonal
  have hu := (((hb.const_mul 2).add hi).const_mul H).mul hd
  simp only [mul_zero, zero_add, zero_mul] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards with k
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
  refine (div_le_div_of_nonneg_right (near_bound (B k) hH k) (sq_nonneg _)).trans ?_
  push_cast
  exact le_of_eq (by ring)

/-- Removing an additive strip of subquadratic width preserves the
one-sided test, with no hypothesis on the growth of the rest. -/
theorem far_iff_six (B : ℕ → ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hb : Tendsto (fun k : ℕ => ((B k : ℝ) / (k : ℝ)^2)) atTop (𝓝 0)) :
    QuadraticSaving (fun k => gcdEnergy 6 H k - nearSix (B k) H k) ↔
      QuadraticSaving (gcdEnergy 6 H) := by
  apply relative_iff
  intro c hc
  filter_upwards [(near_limit B hH hb).abs.eventually
    (Iio_mem_nhds (by simpa only [abs_zero] using hc : |(0 : ℝ)| < c)),
    eventually_gt_atTop (0 : ℕ)] with k hs hk
  change |nearSix (B k) H k / (k : ℝ)^2| < c at hs
  rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))] at hs
  rw [sub_sub_cancel]
  exact ((div_lt_iff₀ (show 0 < (k : ℝ)^2 by positivity)).mp hs).le.trans
    (le_add_of_nonneg_left (by positivity))

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.gcd_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gcd_inversion

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.block_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_integral

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.compensation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compensation_exact

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.simple_iff_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_quadratic

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.five_iff_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_iff_six

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.compensated_iff_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compensated_iff_six

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.near_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_limit

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.far_iff_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_iff_six

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
