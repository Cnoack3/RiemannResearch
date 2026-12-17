import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # The critical logarithmic moment bound for a one-sided pair residual

Source: RH and the dyadic two-point law, p. 3, (6)–(8).
Compare M. de Jeu, https://arxiv.org/abs/math/0111019, Theorem 2.3
for the moment criterion. Here we prove uniqueness directly by propagation
of derivative bounds and characteristic functions, without invoking that theorem.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.DyadicLogMoments

/-- Propagate a small bound on the whole jet one step. Downward induction
only visits the finitely many orders where the global bound is too weak. -/
private theorem propagate {F : ℕ → ℝ → ℂ} {M : ℕ → ℝ}
    (hd : ∀ n x, HasDerivAt (F n) (F (n + 1) x) x)
    (hm : ∀ n, 0 < M n) (hb : ∀ n x, ‖F n x‖ ≤ M n)
    (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ i, i ≤ k → 4 * M (i + 1) * δ ≤ M i)
    {x : ℝ} (hx : ∀ i, ‖F i x‖ ≤ M i * 2 ^ i / 2 ^ (k + 1)) :
    ∀ i y, |y-x| ≤ δ → ‖F i y‖ ≤ M i * 2 ^ i / 2^k := by
  have hi (i : ℕ) (hi : k ≤ i) (y : ℝ) : ‖F i y‖ ≤ M i * 2 ^ i / 2^k := by
    apply (hb i y).trans
    exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (hm i).le)
  have step (i : ℕ) (hik : i < k)
      (next : ∀ y, |y-x| ≤ δ → ‖F (i + 1) y‖ ≤ M (i + 1) * 2 ^ (i + 1) / 2^k)
      (y : ℝ) (hy : |y-x| ≤ δ) : ‖F i y‖ ≤ M i * 2 ^ i / 2^k := by
    have H := (convex_closedBall x δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F i) (f' := F (i + 1)) (fun z _ => (hd i z).hasDerivWithinAt)
      (fun z hz => next z (by simpa [Metric.mem_closedBall, Real.dist_eq] using hz))
      (Metric.mem_closedBall_self hδ) (show y ∈ Metric.closedBall x δ by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hy)
    rw [Real.norm_eq_abs] at H
    have H' := H.trans (mul_le_mul_of_nonneg_left hy (by have := hm (i + 1); positivity))
    have hq := mul_le_mul_of_nonneg_right (hs i hik.le)
      (by positivity : 0 ≤ (2:ℝ)^i / 2 ^ (k + 1))
    have h := norm_sub_le (F i y - F i x) (-F i x)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    rw [pow_succ (2:ℝ) i] at H'
    rw [pow_succ (2:ℝ) k] at hq
    have he : M (i + 1) * (2 ^ i * 2) / 2^k * δ ≤ M i * 2 ^ i / 2 ^ (k + 1) := by
      rw [pow_succ (2:ℝ) k]
      ring_nf at hq ⊢
      exact hq
    have he' : M i * 2 ^ i / 2^k = M i * 2 ^ i / 2 ^ (k + 1) + M i * 2 ^ i / 2 ^ (k + 1) := by
      rw [pow_succ (2:ℝ) k]; ring
    rw [he']
    exact h.trans (add_le_add (H'.trans he) (hx i))
  intro i
  by_cases hi' : k ≤ i
  · exact fun y _ => hi i hi' y
  exact Nat.decreasingInduction (n := k) (motive := fun j _ => ∀ y, |y-x| ≤ δ →
      ‖F j y‖ ≤ M j * 2^j / 2^k) (fun j h ih => step j h ih)
    (fun y _ => hi k le_rfl y) (by omega : i ≤ k)


/-- An unbounded increasing reach function is enough for determinacy. -/
theorem jet_vanish {F : ℕ → ℝ → ℂ} {M : ℕ → ℝ} {P : ℕ → ℝ}
    (hd : ∀ n x, HasDerivAt (F n) (F (n + 1) x) x)
    (hm : ∀ n, 0 < M n) (hb : ∀ n x, ‖F n x‖ ≤ M n)
    (hz : ∀ n, F n 0 = 0) (hp : Monotone P) (ht : Tendsto P atTop atTop)
    (hs : ∀ k i, i ≤ k → 4 * M (i + 1) * (P (k + 1) - P k) ≤ M i)
    (y : ℝ) : F 0 y = 0 := by
  have reach (d n : ℕ) : ∀ t : ℝ, |t| ≤ P (n + d) - P n →
      ∀ i, ‖F i t‖ ≤ M i * 2 ^ i / 2^n := by
    induction d generalizing n with
    | zero =>
      intro t h i
      have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa using h)
      rw [ht0, hz, norm_zero]
      have := hm i
      positivity
    | succ d ih =>
      intro t h
      rw [show n + d.succ=n + 1+d by omega] at h
      let δ := P (n + 1) - P n
      have hd₀ : 0 ≤ δ := sub_nonneg.mpr (hp (by omega))
      have hn := hp (show n + 1 ≤ n + 1+d by omega)
      have aux : ∃ x : ℝ, |x| ≤ P (n + 1+d) - P (n + 1) ∧ |t-x| ≤ δ := by
        refine ⟨if 0 ≤ t then max 0 (t-δ) else min 0 (t+δ), ?_⟩
        obtain ⟨hl, hu⟩ := abs_le.mp h
        simp only [abs_le, max_def, min_def]
        unfold δ at *
        split_ifs <;> constructor <;> constructor <;> linarith
      obtain ⟨x,hx,he⟩ := aux
      exact fun i => propagate hd hm hb n hd₀ (hs n) (ih (n + 1) x hx) i t he
  have b (k : ℕ) : ‖F 0 y‖ ≤ M 0 * (1 / 2:ℝ)^k := by
    obtain ⟨N,hN⟩ := (eventually_atTop.1 (ht.eventually (eventually_ge_atTop (|y| + P k))))
    have h := reach N k y (by linarith [hN (k + N) (by omega)]) 0
    simpa [div_pow, div_eq_mul_inv] using h
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (M 0)
  rw [mul_zero] at ht'
  exact norm_le_zero_iff.mp (ge_of_tendsto ht' (Eventually.of_forall b))


open Real (log exp)

def offset : ℝ := exp (exp 1)
def size (k : ℕ) := offset + k
def gauge (x : ℝ) := x * log x * log (log x)
def level (x : ℝ) := log (log (log x))

theorem domain {x : ℝ} (hx : offset ≤ x) :
    1 ≤ x ∧ 1 ≤ log x ∧ 1 ≤ log (log x) := by
  have ha : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have hb : 1 ≤ offset := Real.one_le_exp (Real.exp_pos _).le
  have hc : exp 1 ≤ log x := by
    simpa [offset] using Real.log_le_log (show 0 < offset from Real.exp_pos _) hx
  exact ⟨hb.trans hx, ha.trans hc, by simpa using Real.log_le_log (Real.exp_pos _) hc⟩

theorem size_ge (n : ℕ) : offset ≤ size n := by simp [size]

theorem size_succ (n : ℕ) : size (n + 1) = size n + 1 := by simp [size, add_assoc]

theorem size_mono : Monotone size := fun _ _ hij =>
  add_le_add le_rfl (Nat.cast_le.mpr hij)

theorem gauge_pos {x : ℝ} (hx : offset ≤ x) : 0 < gauge x := by
  obtain ⟨h,g,u⟩ := domain hx
  unfold gauge
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem gauge_mono {x y : ℝ} (hx : offset ≤ x) (h : x ≤ y) :
    gauge x ≤ gauge y := by
  obtain ⟨a,b,c⟩ := domain hx
  have h₁ := Real.log_le_log (by linarith : 0 < x) h
  have h₂ := Real.log_le_log (by linarith : 0 < log x) h₁
  unfold gauge
  have hx' : 0 < x := by linarith
  have hl : 0 < log x := by linarith
  have hll : 0 < log (log x) := by linarith
  exact mul_le_mul (mul_le_mul h h₁ hl.le (hx'.le.trans h)) h₂ hll.le
    (mul_nonneg (hx'.le.trans h) (hl.le.trans h₁))

private theorem log_inc {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

theorem increments (n : ℕ) :
    log (gauge (size (n + 1))) - log (gauge (size n)) ≤ 3 / size n ∧
    0 ≤ level (size (n + 1)) - level (size n) ∧
    level (size (n + 1)) - level (size n) ≤ 1 / gauge (size n) := by
  let x := size n
  let y := size (n + 1)
  have he : y = x+1 := size_succ n
  obtain ⟨a,b,c⟩ := domain (show offset ≤ x from size_ge n)
  obtain ⟨d,e,f⟩ := domain (show offset ≤ y from size_ge _)
  have ax : 0 < x := by linarith
  have bx : 0 < log x := by linarith
  have cx : 0 < log (log x) := by linarith
  have ay : 0 < y := by linarith
  have by' : 0 < log y := by linarith
  have cy : 0 < log (log y) := by linarith
  have h := Real.log_le_log ax (show x ≤ y by linarith)
  have i := Real.log_le_log bx h
  have j := Real.log_le_log cx i
  have u : log y - log x ≤ 1 / x := by
    simpa [show y-x = 1 by linarith] using log_inc ax ay
  have v := log_inc bx by'
  have w := log_inc cx cy
  have v' : log (log y) - log (log x) ≤ log y - log x :=
    v.trans (div_le_self (sub_nonneg.mpr h) b)
  have w' : level y - level x ≤ log (log y) - log (log x) :=
    w.trans (div_le_self (sub_nonneg.mpr i) c)
  refine ⟨?_, sub_nonneg.mpr j, ?_⟩
  · change log (gauge y) - log (gauge x) ≤ 3 / x
    unfold gauge
    rw [Real.log_mul (mul_pos ay by').ne' cy.ne', Real.log_mul ay.ne' by'.ne',
      Real.log_mul (mul_pos ax bx).ne' cx.ne', Real.log_mul ax.ne' bx.ne']
    unfold level at w'
    linarith [show 3 / x = 3 * (1 / x) by ring]
  · change level y - level x ≤ 1 / (x * log x * log (log x))
    rw [show 1 / (x * log x * log (log x)) = 1 / x / log x / log (log x) by ring]
    exact w.trans (div_le_div_of_nonneg_right
      (v.trans (div_le_div_of_nonneg_right u bx.le)) cx.le)


private theorem growth (n : ℕ) :
    gauge (size (n + 1)) ^ n ≤ exp 3 * gauge (size n) ^ n := by
  have a := gauge_pos (size_ge n)
  have b := gauge_pos (size_ge (n + 1))
  have c : 0 < size n := lt_of_lt_of_le zero_lt_one (domain (size_ge n)).1
  apply (Real.log_le_log_iff (pow_pos b _) (mul_pos (Real.exp_pos _) (pow_pos a _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos a _).ne', Real.log_exp,
    Real.log_pow, Real.log_pow]
  have h := mul_le_mul_of_nonneg_left (increments n).1 (Nat.cast_nonneg n)
  have e : (n:ℝ) * (3 / size n) ≤ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ c]
    have u : (n:ℝ) ≤ size n := le_add_of_nonneg_left (show 0 ≤ offset from (Real.exp_pos _).le)
    linarith
  linarith

theorem critical_jet {F : ℕ → ℝ → ℂ} {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hd : ∀ n x, HasDerivAt (F n) (F (n + 1) x) x)
    (hb : ∀ n x, ‖F n x‖ ≤ B * (C * gauge (size n)) ^ n)
    (hz : ∀ n, F n 0 = 0) (y : ℝ) : F 0 y = 0 := by
  let K := 4 * C * exp 3
  have kp : 0 < K := by unfold K; positivity
  let P := fun n : ℕ => level (size (n + 1)) / K
  let M := fun n : ℕ => B * (C * gauge (size n)) ^ n
  have mp : ∀ n, 0 < M n := fun n => mul_pos hB (pow_pos (mul_pos hC (gauge_pos (size_ge n))) _)
  have pm : Monotone P := monotone_nat_of_le_succ fun n =>
    div_le_div_of_nonneg_right (sub_nonneg.mp (increments (n + 1)).2.1) kp.le
  have T : Tendsto (fun n : ℕ => size (n + 1)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    dsimp only [size]
    push_cast
    have h : 0 < offset := Real.exp_pos _
    linarith
  have pt : Tendsto P atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp T))).atTop_div_const kp
  refine jet_vanish hd mp hb hz pm pt ?_ y
  intro k i hik
  have hi := gauge_pos (size_ge (i + 1))
  have hk := gauge_pos (size_ge (k + 1))
  have hg := gauge_mono (size_ge (i + 1)) (size_mono (Nat.succ_le_succ hik))
  have h₁ : 4 * M (i + 1) ≤ M i * (K * gauge (size (k + 1))) := by
    dsimp only [M, K]
    rw [pow_succ, mul_pow, mul_pow]
    have h₂ := mul_le_mul (growth i) hg hi.le
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (gauge_pos (size_ge i)).le _))
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * B * C^i * C by positivity)
    ring_nf at h₃ ⊢
    simpa only [show k.succ = 1+k by omega] using h₃
  have h₂ : P (k + 1) - P k ≤ 1 / (K * gauge (size (k + 1))) := by
    unfold P
    rw [← sub_div, show 1 / (K * gauge (size (k + 1))) = 1 / gauge (size (k + 1)) / K by ring]
    exact div_le_div_of_nonneg_right (increments (k + 1)).2.2 kp.le
  apply (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num) (mp _).le)).trans
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos kp hk)]
  exact h₁


private theorem deriv_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ)
    (hint : MemLp id n μ) (t : ℝ) :
    ‖iteratedDeriv n (charFun μ) t‖ ≤ ∫ x : ℝ, |x|^n ∂μ := by
  rw [iteratedDeriv_charFun hint, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [← Complex.ofReal_mul]

private theorem deriv_next {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ k : ℕ, MemLp id k μ) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n (charFun μ)) (iteratedDeriv (n + 1) (charFun μ) x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_charFun (hμ (n + 1))).differentiable_iteratedDeriv n
    (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt

/-- Turn a bound on the even moments alone into a bound on the absolute moments. -/
private theorem absolute_moment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ k : ℕ, MemLp id k μ) (n : ℕ) {A B : ℝ} (ha : 0 < A)
    (he : (∫ x : ℝ, x^(2 * n) ∂μ) ≤ B * A^(2 * n)) :
    (∫ x : ℝ, |x|^n ∂μ) ≤ (μ.real univ + B) * A^n := by
  have ha' := pow_pos ha n
  have h₁ : Integrable (fun x : ℝ => |x|^n) μ := by
    simpa [Real.norm_eq_abs] using (hμ n).integrable_norm_pow'
  have h₂ : Integrable (fun x : ℝ => x^(2 * n)) μ := by
    simpa [Real.norm_eq_abs, pow_mul, sq_abs] using (hμ (2 * n)).integrable_norm_pow'
  have h := integral_mono (h₁.mul_const (A^n)) ((integrable_const (μ := μ) (A^(2 * n))).add h₂)
    (show (fun x : ℝ => |x|^n * A^n) ≤ fun x => A^(2 * n) + x^(2 * n) from by
      intro x
      dsimp only
      rw [mul_comm 2 n, pow_mul, pow_mul x, ← sq_abs (x^n), abs_pow]
      nlinarith [sq_nonneg (|x|^n - A^n), sq_nonneg (A^n), sq_nonneg (|x|^n)])
  simp only [Pi.add_apply] at h
  rw [integral_mul_const, integral_add (integrable_const _) h₂, integral_const, smul_eq_mul] at h
  apply le_of_mul_le_mul_right _ ha'
  apply h.trans
  rw [mul_assoc, ← pow_add, ← two_mul, add_mul (μ.real univ)]
  exact add_le_add le_rfl he

/-- Only the first measure requires a growth bound. The second inherits
the needed even moments through equality. Neither measure must have mass one. -/
theorem determinate {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k : ℕ, MemLp id k μ) (hν : ∀ k : ℕ, MemLp id k ν)
    (h : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν)
    {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (he : ∀ n : ℕ, (∫ x : ℝ, x^(2 * n) ∂μ) ≤ B * (C * gauge (size n))^(2 * n)) :
    μ = ν := by
  let F := fun n : ℕ => fun x : ℝ => iteratedDeriv n (charFun μ) x - iteratedDeriv n (charFun ν) x
  have hd : ∀ n x, HasDerivAt (F n) (F (n + 1) x) x :=
    fun n x => (deriv_next hμ n x).sub (deriv_next hν n x)
  have hz : ∀ n, F n 0 = 0 := by
    intro n
    dsimp [F]
    rw [iteratedDeriv_charFun_zero (hμ n), iteratedDeriv_charFun_zero (hν n), h, sub_self]
  let A := μ.real univ + B + (ν.real univ + B)
  have ha : 0 < A := by unfold A; positivity
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ A * (C * gauge (size n))^n := by
    have hp := mul_pos hC (gauge_pos (size_ge n))
    have h₁ := absolute_moment hμ n hp (he n)
    have h₂ := absolute_moment hν n hp (B := B) (by rw [← h]; exact he n)
    unfold A F
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((deriv_bound n (hμ n) x).trans h₁)
      ((deriv_bound n (hν n) x).trans h₂))
  apply Measure.ext_of_charFun
  funext x
  simpa [F, sub_eq_zero] using critical_jet ha hC hd hb hz x


/-- The nonnegative modification differs from the stated rate only near
the origin, where it is taken to be zero. -/
def rate (x : ℝ) : ℝ :=
  if offset ≤ x then x / (log x * log (log x)) else 0

theorem rate_nonneg (x : ℝ) : 0 ≤ rate x := by
  unfold rate
  split_ifs with h
  · obtain ⟨a,b,c⟩ := domain h
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

private theorem poly_exp {u : ℝ} (hu : 0 ≤ u) : (4 + u)^4 ≤ 256 * exp u := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ u/4+1) (Real.add_one_le_exp (u/4)) 4
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(u/4) = u by push_cast; ring] at h
  linarith only [h]

private theorem rate_lower {y x : ℝ} (hy : offset ≤ y) (hx : gauge y ≤ x) :
    y * (log (x / gauge y))^2 ≤ 256 * rate x := by
  obtain ⟨h₁,h₂,h₃⟩ := domain hy
  have yp : 0 < y := by linarith
  have lp : 0 < log y := by linarith
  have llp : 0 < log (log y) := by linarith
  have hy' : y ≤ gauge y := (le_mul_of_one_le_right yp.le h₂).trans
    (le_mul_of_one_le_right (mul_pos yp lp).le h₃)
  have hd := gauge_pos hy
  have xp := hd.trans_le hx
  have hx' := hy.trans (hy'.trans hx)
  obtain ⟨_,hl,hll⟩ := domain hx'
  let u := log (x / gauge y)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hd).mpr hx)
  have e : log x = u + log y + log (log y) + log (log (log y)) := by
    dsimp [u]
    rw [Real.log_div xp.ne' hd.ne', gauge, Real.log_mul (mul_pos yp lp).ne' llp.ne',
      Real.log_mul yp.ne' lp.ne']
    ring
  have ax : log x ≤ (4+u) * log y := by
    nlinarith [Real.log_le_sub_one_of_pos lp, Real.log_le_sub_one_of_pos llp]
  have bx : log (log x) ≤ (4+u) * log (log y) := by
    have h := Real.log_le_log (by linarith : 0 < log x) ax
    rw [Real.log_mul (by linarith : (4:ℝ)+u ≠ 0) lp.ne'] at h
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 4+u)]
  have hh := mul_le_mul ax bx (by linarith : 0 ≤ log (log x)) (by positivity)
  have h₄ : u^2 * (4+u)^2 ≤ 256 * (x / gauge y) := by
    have h := poly_exp hu
    rw [show exp u = x/gauge y from Real.exp_log (div_pos xp hd)] at h
    apply le_trans _ h
    rw [show (4+u)^4 = (4+u)^2 * (4+u)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [rate, if_pos hx', ← mul_div_assoc, le_div_iff₀
    (show 0 < log x * log (log x) from mul_pos (by linarith) (by linarith))]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg yp.le (sq_nonneg u))).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hd] at h₄
  unfold gauge at h₄
  convert h₄ using 1
  ring


/-- A pointwise exponential majorant at exactly the divergent logarithmic rate. -/
theorem even_majorant {c : ℝ} (hc : 0 < c) (n : ℕ) (x : ℝ) :
    x^(2 * n) ≤ (exp (128/c) * gauge (size n))^(2 * n) * exp (c * rate |x|) := by
  have hd := gauge_pos (size_ge n)
  have ha : 1 ≤ exp (128/c) := Real.one_le_exp (by positivity)
  have hb : 1 ≤ exp (c * rate |x|) := Real.one_le_exp (mul_nonneg hc.le (rate_nonneg _))
  rw [show x^(2 * n) = |x|^(2 * n) by rw [pow_mul, pow_mul, sq_abs]]
  rcases le_total |x| (gauge (size n)) with h|h
  · exact (pow_le_pow_left₀ (abs_nonneg _) (h.trans
      (le_mul_of_one_le_left hd.le ha)) _).trans (le_mul_of_one_le_right (by positivity) hb)
  have hp := hd.trans_le h
  let u := log (|x| / gauge (size n))
  have h₁ : (n:ℝ) * u^2 ≤ 256 * rate |x| := by
    exact (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ size n from
      le_add_of_nonneg_left (show 0 ≤ offset from (Real.exp_pos _).le))
        (sq_nonneg u)).trans (rate_lower (size_ge n) h)
  have h₂ : 2*u ≤ 2*(128/c) + c / 256 * u^2 := by
    have aux := sq_nonneg (c*u-256)
    field_simp
    linarith
  have h₃ : 2*(n:ℝ)*u ≤ 2 * n*(128/c) + c * rate |x| := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left h₁ hc.le]
  apply (Real.log_le_log_iff (pow_pos hp _) (by positivity)).mp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_pow, Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  dsimp only [u] at h₃
  rw [Real.log_div hp.ne' hd.ne'] at h₃
  push_cast
  linarith only [h₃]

/-- One-sided determinacy. An exponential moment of one Jordan part
suffices. The other part only needs finite power moments. -/
theorem determinate_of_rate {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k : ℕ, MemLp id k μ) (hν : ∀ k : ℕ, MemLp id k ν)
    (h : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν)
    {c : ℝ} (hc : 0 < c) (he : Integrable (fun x : ℝ => exp (c * rate |x|)) μ) :
    μ = ν := by
  let I := ∫ x : ℝ, exp (c * rate |x|) ∂μ
  have hp : 0 ≤ I := integral_nonneg (fun x => (Real.exp_pos _).le)
  apply determinate hμ hν h (B := I+1) (by linarith) (Real.exp_pos (128/c))
  intro n
  have h₂ : Integrable (fun x : ℝ => x^(2 * n)) μ := by
    simpa [Real.norm_eq_abs, pow_mul, sq_abs] using (hμ (2 * n)).integrable_norm_pow'
  have h₃ := integral_mono h₂ (he.const_mul _) (even_majorant hc n)
  rw [integral_const_mul, mul_comm (_ ^ (2 * n) : ℝ) (∫ x : ℝ, exp (c * rate |x|) ∂μ)] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (show I ≤ I+1 by linarith)
    (pow_nonneg (mul_pos (Real.exp_pos _) (gauge_pos (size_ge n))).le _))


/-- A gap in the Fourier transform gives the exact moment identities,
including order zero. -/
theorem moments_of_gap {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k : ℕ, MemLp id k μ) (hν : ∀ k : ℕ, MemLp id k ν)
    (h : charFun μ =ᶠ[𝓝 0] charFun ν) (k : ℕ) :
    (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂ν := by
  have e := h.iteratedDeriv_eq k
  rw [iteratedDeriv_charFun_zero (hμ k), iteratedDeriv_charFun_zero (hν k)] at e
  exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero k Complex.I_ne_zero) e)

theorem rate_measurable : Measurable rate := by
  unfold rate
  exact Measurable.ite measurableSet_Ici
    (measurable_id.div (measurable_id.log.mul measurable_id.log.log)) measurable_const

private theorem exp_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => exp (-(c * rate |x|))) volume := by
  let K := (exp (128/c) * gauge (size 1))^(2 * 1)
  have hk : 0 ≤ K := pow_nonneg (mul_pos (Real.exp_pos _) (gauge_pos (size_ge 1))).le _
  apply (integrable_inv_one_add_sq.const_mul (1+K)).mono'
  · have ha : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
    exact ((rate_measurable.comp ha).const_mul c).neg.exp.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv]
    have h₀ := Real.one_le_exp (mul_nonneg hc.le (rate_nonneg |x|))
    have h : x^2 ≤ K * exp (c * rate |x|) := even_majorant hc 1 x
    rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith

/-- Only the tail of the positive part needs a density upper bound.
Arbitrary singular mass, including a tie atom, is allowed in the compact core. -/
theorem gap_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k : ℕ, MemLp id k μ) (hν : ∀ k : ℕ, MemLp id k ν)
    (gap : charFun μ =ᶠ[𝓝 0] charFun ν)
    {c C R : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (tail : μ.restrict {x | R ≤ |x|} ≤
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (C * exp (-(c * rate |x|))))) :
    μ = ν := by
  let f := fun x : ℝ => exp (c/2 * rate |x|)
  have rm : Measurable (fun x : ℝ => rate |x|) :=
    rate_measurable.comp (continuous_abs.measurable : Measurable (fun x : ℝ => |x|))
  have hf : Measurable f := (rm.const_mul (c/2)).exp
  have outside : Integrable f (μ.restrict {x | R ≤ |x|}) := by
    apply Integrable.mono_measure _ tail
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (C * exp (-(c * rate |x|)))) :=
      ((rm.const_mul c).neg.exp.const_mul C).ennreal_ofReal
    rw [integrable_withDensity_iff_integrable_smul' hm
       (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply ((exp_integrable (show 0 < c/2 by positivity)).const_mul C).congr
    filter_upwards with x
    unfold f
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hm : MeasurableSet {x : ℝ | R ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have inside : Integrable f (μ.restrict {x | R ≤ |x|}ᶜ) := by
    apply (integrable_const (exp (c/2 * max R 0))).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm.compl]
      with x hx
    have hx' : |x| < R := lt_of_not_ge hx
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < f x from Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold rate
    split_ifs with h
    · obtain ⟨_,a,b⟩ := domain h
      exact (div_le_self (abs_nonneg x) (one_le_mul_of_one_le_of_one_le a b)).trans
        (hx'.le.trans (le_max_left _ _))
    · exact le_max_right _ _
  apply determinate_of_rate hμ hν (moments_of_gap hμ hν gap) (show 0 < c/2 by positivity)
  have h := outside.add_measure inside
  rw [Measure.restrict_add_restrict_compl hm] at h
  exact h


end RiemannResearch.Analysis.DyadicLogMoments
