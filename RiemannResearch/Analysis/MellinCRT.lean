import RiemannResearch.Analysis.CompositeMellinTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Mellin quadrature on an arithmetic progression

Source: the progression estimate in the research notebook, Notes 486 and 493.
Instead of Fourier expanding a sawtooth, normalize each cell by its left
endpoint and telescope a Lipschitz correction to the exponential increment.
The restriction on the step is appropriate on the wider band of Note 493.
-/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace RiemannResearch.Analysis.MellinCRT

/-- The physical Mellin wave at a positive real coordinate. -/
def osc (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(t * Real.log x) : ℂ))

@[simp] theorem osc_norm (t x : ℝ) : ‖osc t x‖ = 1 := by
  simp [osc, Complex.norm_exp]

theorem osc_mul (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    osc t (x * y) = osc t x * osc t y := by
  unfold osc
  rw [Real.log_mul hx.ne' hy.ne', mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem osc_diff (t : ℝ) {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    ‖osc t x - osc t y‖ ≤ |t| * (x - y) := by
  have py : 0 < y := by linarith
  have px : 0 < x := by linarith
  have hm : osc t x - osc t y = (osc t (x / y) - 1) * osc t y := by
    rw [sub_mul, one_mul, ← osc_mul t (div_pos px py) py, div_mul_cancel₀ _ py.ne']
  rw [hm, norm_mul, osc_norm, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.log_nonneg ((le_div_iff₀ py).2 (by simpa using hxy)))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  refine (Real.log_le_sub_one_of_pos (div_pos px py)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ py]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]

private def kernel (t r s : ℝ) : ℂ := osc t (1 + r * s) / ↑(1 + r * s : ℝ)

private theorem kernel_cont (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (kernel t r) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have hs0 := hs.1
  have hp : 0 < 1 + r * s := by positivity
  have hpn : (↑(1 + r * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  apply ContinuousAt.continuousWithinAt
  unfold kernel osc
  fun_prop (disch := first | exact hp.ne' | exact hpn)

private theorem kernel_norm (t : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖kernel t r s‖ ≤ 1 := by
  unfold kernel
  rw [norm_div, osc_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 + r * s), div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr hs]

private theorem kernel_diff (t : ℝ) {r u s : ℝ} (hu : 0 ≤ u)
    (hur : u ≤ r) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖kernel t r s - kernel t u s‖ ≤ (1 + |t|) * (r - u) := by
  let x := 1 + r * s
  let y := 1 + u * s
  have hy : 1 ≤ y := le_add_of_nonneg_right (mul_nonneg hu hs.1)
  have hxy : y ≤ x := add_le_add_right (mul_le_mul_of_nonneg_right hur hs.1) _
  have hx := hy.trans hxy
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast px.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast py.ne'
  have eq : kernel t r s - kernel t u s =
      (osc t x - osc t y) / x - (osc t y / y) * ((↑(x - y : ℝ) : ℂ) / x) := by
    change osc t x / ↑x - osc t y / ↑y = _
    rw [Complex.ofReal_sub]
    field_simp
    ring
  have h₁ : ‖(osc t x - osc t y) / x‖ ≤ |t| * (x - y) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos px]
    exact (div_le_self (norm_nonneg _) hx).trans (osc_diff t hy hxy)
  have h₂ : ‖(osc t y / y) * ((↑(x - y : ℝ) : ℂ) / x)‖ ≤ x - y := by
    rw [norm_mul, norm_div, norm_div, osc_norm, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos py, abs_of_pos px, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hxy) px.le)
      (div_le_self zero_le_one hy)).trans
      (div_le_self (sub_nonneg.mpr hxy) hx)
  have hd : x - y ≤ r - u := by
    dsimp [x, y]
    nlinarith [mul_nonneg (sub_nonneg.mpr hur) (sub_nonneg.mpr hs.2)]
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg t)]

private def ave (t r : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, w s * kernel t r s

private theorem ave_norm (t : ℝ) {r : ℝ} (hr : 0 ≤ r) {w : ℝ → ℂ}
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ ≤ 1) : ‖ave t r w‖ ≤ 1 := by
  have h : ∀ s ∈ Ι (0 : ℝ) 1, ‖w s * kernel t r s‖ ≤ 1 := by
    rw [uIoc_of_le zero_le_one]
    intro s hs
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw s ⟨hs.1.le, hs.2⟩)).trans
      (kernel_norm t hr hs.1.le)
  simpa [ave] using intervalIntegral.norm_integral_le_of_norm_le_const h

private theorem ave_diff (t : ℝ) {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r)
    {w : ℝ → ℂ} (hc : Continuous w) (hw : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ ≤ 1) :
    ‖ave t r w - ave t u w‖ ≤ (1 + |t|) * (r - u) := by
  have h : ∀ s ∈ Ι (0 : ℝ) 1, ‖w s * kernel t r s - w s * kernel t u s‖ ≤
      (1 + |t|) * (r - u) := by
    rw [uIoc_of_le zero_le_one]
    intro s hs
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw s ⟨hs.1.le, hs.2⟩)).trans
      (kernel_diff t hu hur ⟨hs.1.le, hs.2⟩)
  unfold ave
  rw [← intervalIntegral.integral_sub (f := fun s => w s * kernel t r s)
    (g := fun s => w s * kernel t u s)
    (hc.continuousOn.mul (kernel_cont t (hu.trans hur))).intervalIntegrable
    (hc.continuousOn.mul (kernel_cont t hu)).intervalIntegrable]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

private def top (t r : ℝ) := ave t r (fun s => 1 - (s : ℂ))
private def bot (t r : ℝ) := ave t r (fun _ => 1)
private def corr (t r : ℝ) := top t r / bot t r

private theorem wtop : ∀ s ∈ Icc (0 : ℝ) 1, ‖1 - (s : ℂ)‖ ≤ 1 := by
  intro s hs
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact sub_le_self _ hs.1

private theorem bot_large {t r : ℝ} (hr : 0 ≤ r) (hb : (1 + |t|) * r ≤ 1 / 2) :
    1 / 2 ≤ ‖bot t r‖ := by
  have h : ‖bot t r - bot t 0‖ ≤ (1 + |t|) * (r - 0) :=
    ave_diff t le_rfl hr continuous_const (fun _ _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)
  have h₀ : bot t 0 = 1 := by simp [bot, ave, kernel, osc, intervalIntegral.integral_const]
  have b := (abs_norm_sub_norm_le (bot t r) (bot t 0)).trans h
  rw [h₀, norm_one] at b
  linarith [(abs_le.mp b).1]

private theorem corr_norm {t r : ℝ} (hr : 0 ≤ r) (hb : (1 + |t|) * r ≤ 1 / 2) :
    ‖corr t r‖ ≤ 2 := by
  have h := bot_large hr hb
  rw [corr, norm_div, div_le_iff₀ (by linarith)]
  exact (ave_norm t hr wtop).trans (by linarith)

private theorem corr_diff {t r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r)
    (hb : (1 + |t|) * r ≤ 1 / 2) :
    ‖corr t r - corr t u‖ ≤ 6 * (1 + |t|) * (r - u) := by
  have hr := hu.trans hur
  have hbu := (mul_le_mul_of_nonneg_left hur (by positivity : 0 ≤ 1 + |t|)).trans hb
  have br := bot_large hr hb
  have bu := bot_large hu hbu
  have cr : bot t r ≠ 0 := norm_pos_iff.mp (by linarith)
  have cu : bot t u ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : (corr t r - corr t u) * bot t r =
      (top t r - top t u) - corr t u * (bot t r - bot t u) := by
    rw [sub_mul, mul_sub, corr, div_mul_cancel₀ _ cr, corr, div_mul_cancel₀ _ cu]
    ring
  have a : ‖top t r - top t u‖ ≤ (1 + |t|) * (r - u) :=
    ave_diff t hu hur (by fun_prop) wtop
  have b : ‖bot t r - bot t u‖ ≤ (1 + |t|) * (r - u) :=
    ave_diff t hu hur continuous_const (fun _ _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)
  have c := mul_le_mul (corr_norm hu hbu) b (norm_nonneg _) (by norm_num)
  have h := norm_sub_le (top t r - top t u) (corr t u * (bot t r - bot t u))
  rw [← e, norm_mul, norm_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left br (norm_nonneg (corr t r - corr t u))]

private def amp (t r : ℝ) : ℂ := Complex.I * ↑(t * r : ℝ)

private theorem derivative (t : ℝ) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ uIcc (0 : ℝ) 1) :
    HasDerivAt (fun v : ℝ => osc t (1 + r * v)) (amp t r * kernel t r s) s := by
  rw [uIcc_of_le zero_le_one] at hs
  have hs0 := hs.1
  have hp : 1 + r * s ≠ 0 := by positivity
  have h : HasDerivAt (fun v : ℝ => 1 + r * v) r s := by
    simpa using ((hasDerivAt_id' s).const_mul r).const_add 1
  have g := (((h.log hp).const_mul t).ofReal_comp.const_mul Complex.I).cexp
  unfold amp kernel osc
  convert g using 1
  push_cast
  ring

private theorem local_identity {t r : ℝ} (hr : 0 ≤ r) (hb : (1 + |t|) * r ≤ 1 / 2) :
    (∫ s in (0 : ℝ)..1, osc t (1 + r * s)) - 1 =
      corr t r * (osc t (1 + r) - 1) := by
  have hd := fun s hs => derivative t hr (s := s) hs
  have hint : IntervalIntegrable (fun s => amp t r * kernel t r s) volume 0 1 :=
    (continuousOn_const.mul (kernel_cont t hr)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at h
  have eq₁ : amp t r * bot t r = osc t (1 + r) - 1 := by
    simpa [bot, ave, osc] using h
  have du : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => 1 - (y : ℂ)) (-1) s := by
    intro s _
    simpa using ((hasDerivAt_id' s).ofReal_comp.const_sub (1 : ℂ))
  have l := intervalIntegral.integral_mul_deriv_eq_deriv_mul du hd
    intervalIntegrable_const hint
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, sub_zero,
    zero_mul, mul_zero, mul_one, add_zero, one_mul, neg_one_mul,
    intervalIntegral.integral_neg] at l
  rw [show osc t 1 = 1 by simp [osc] ] at l
  have eq₂ : (∫ s in (0 : ℝ)..1, osc t (1 + r * s)) - 1 =
      amp t r * top t r := by
    rw [top, ave, ← intervalIntegral.integral_const_mul]
    rw [show (∫ s in (0 : ℝ)..1, amp t r * ((1 - (s : ℂ)) * kernel t r s)) =
        (∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (amp t r * kernel t r s)) by
      apply intervalIntegral.integral_congr
      intro x _
      ring]
    rw [l]
    ring
  have c : bot t r ≠ 0 := norm_pos_iff.mp (by linarith [bot_large hr hb])
  rw [eq₂, ← eq₁, corr]
  field_simp

private theorem cell {t x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hb : (1 + |t|) * (q / x) ≤ 1 / 2) :
    q⁻¹ • (∫ y in x..x + q, osc t y) - osc t x =
      corr t (q / x) * (osc t (x + q) - osc t x) := by
  have hstep : ∀ s : ℝ, 0 ≤ s → osc t (x + q * s) = osc t x * osc t (1 + q / x * s) := by
    intro s hs
    rw [← osc_mul t hx (by positivity)]
    congr 1
    field_simp
  have hc : (∫ s in (0 : ℝ)..1, osc t (x + q * s)) =
      (∫ s in (0 : ℝ)..1, osc t x * osc t (1 + q / x * s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hstep s hs.1
  rw [intervalIntegral.integral_comp_add_mul (osc t) hq.ne' x, mul_one, mul_zero,
    add_zero, intervalIntegral.integral_const_mul] at hc
  have h1 := hstep 1 zero_le_one
  simp only [mul_one] at h1
  rw [hc, h1]
  linear_combination (osc t x) * local_identity (t := t) (div_pos hq hx).le hb

private theorem osc_int (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (osc t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp := lt_of_lt_of_le (lt_min ha hb) hx.1
  apply ContinuousAt.continuousWithinAt
  unfold osc
  fun_prop (disch := exact hp.ne')

private def err (t x q : ℝ) (n : ℕ) : ℂ :=
  q⁻¹ • (∫ y in x..x + n * q, osc t y) - ∑ j ∈ Finset.range n, osc t (x + j * q)

private theorem err_bound {t x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hb : (1 + |t|) * (q / x) ≤ 1 / 2) (n : ℕ) :
    ‖err t x q n - corr t (q / (x + n * q)) * osc t (x + n * q) + corr t (q / x) * osc t x‖ ≤
      6 * (1 + |t|) * (q / x - q / (x + n * q)) := by
  induction n with
  | zero => simp [err]
  | succ n ih =>
    let u := x + n * q
    have hu : 0 < u := by unfold u; positivity
    have hxu : x ≤ u := le_add_of_nonneg_right (by positivity)
    have hsmall := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq.le hx hxu)
      (show 0 ≤ 1 + |t| by positivity)).trans hb
    have ht : x + ((n + 1 : ℕ) : ℝ) * q = u + q := by dsimp [u]; push_cast; ring
    have he : err t x q (n + 1) =
        err t x q n + corr t (q / u) * (osc t (u + q) - osc t u) := by
      rw [← cell hu hq hsmall]
      unfold err
      rw [ht, ← intervalIntegral.integral_add_adjacent_intervals
        (osc_int t hx hu) (osc_int t hu (by positivity : 0 < u + q)),
        smul_add, Finset.sum_range_succ]
      change _ + _ - (_ + osc t u) = _ - _ + (_ - osc t u)
      abel
    rw [ht, he]
    change ‖err t x q n - corr t (q / u) * osc t u + corr t (q / x) * osc t x‖ ≤
      6 * (1 + |t|) * (q / x - q / u) at ih
    have huq : u ≤ u + q := le_add_of_nonneg_right hq.le
    have hd := corr_diff (div_pos hq (by positivity : 0 < u + q)).le
      (div_le_div_of_nonneg_left hq.le hu huq) hsmall
    rw [show err t x q n + corr t (q / u) * (osc t (u + q) - osc t u) -
          corr t (q / (u + q)) * osc t (u + q) + corr t (q / x) * osc t x =
        (err t x q n - corr t (q / u) * osc t u + corr t (q / x) * osc t x) +
          (corr t (q / u) - corr t (q / (u + q))) * osc t (u + q) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, osc_norm, mul_one]
    linarith

/-- On N contiguous cells of step q, replacing the average on each cell by
the left endpoint has bounded total error. No factor proportional to |t|
or to the number of cells is lost. -/
theorem aligned {t x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hb : (1 + |t|) * (q / x) ≤ 1 / 2) (n : ℕ) :
    ‖q⁻¹ • (∫ y in x..x + n * q, osc t y) - ∑ j ∈ Finset.range n, osc t (x + j * q)‖ ≤ 7 := by
  have hu : 0 < x + n * q := by positivity
  have hsmall := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq.le hx
    (le_add_of_nonneg_right (show 0 ≤ (n : ℝ) * q by positivity)))
    (show 0 ≤ 1 + |t| by positivity)).trans hb
  have c0 := corr_norm (div_pos hq hx).le hb
  have cn := corr_norm (div_pos hq hu).le hsmall
  have h := err_bound hx hq hb n
  have h1 := norm_sub_le (err t x q n - corr t (q / (x + n * q)) * osc t (x + n * q) +
    corr t (q / x) * osc t x) (corr t (q / x) * osc t x)
  have h2 := norm_add_le (err t x q n - corr t (q / (x + n * q)) * osc t (x + n * q))
    (corr t (q / (x + n * q)) * osc t (x + n * q))
  rw [add_sub_cancel_right, norm_mul, osc_norm, mul_one] at h1
  rw [sub_add_cancel, norm_mul, osc_norm, mul_one] at h2
  change ‖err t x q n‖ ≤ 7
  linarith [show 0 ≤ (1 + |t|) * (q / (x + n * q)) by positivity]

private theorem short_end (t : ℝ) {q a b : ℝ} (hq : 0 < q)
    (hab : a ≤ b) (h : b ≤ a + q) :
    ‖q⁻¹ • (∫ y in a..b, osc t y)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), inv_mul_le_iff₀ hq,
    mul_one]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := osc t) (a := a) (b := b) (C := 1) (fun y _ => (osc_norm t y).le)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  linarith

/-- Shifting either integration endpoint by at most one cell costs at most
one additional unit per endpoint, even for an empty progression. -/
theorem progression {t a b x q : ℝ} (n : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < q) (hax : a ≤ x) (hxa : x ≤ a + q)
    (hb : b ≤ x + n * q) (hxq : x + n * q ≤ b + q)
    (hstep : (1 + |t|) * q ≤ a / 2) :
    ‖(∑ j ∈ Finset.range n, osc t (x + j * q)) - q⁻¹ • (∫ y in a..b, osc t y)‖ ≤ 9 := by
  have hx := ha.trans_le hax
  have pb := ha.trans_le hab
  have pe := pb.trans_le hb
  have hsmall : (1 + |t|) * (q / x) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hx]
    linarith
  have c := aligned hx hq hsmall n
  have e₁ := short_end t hq hax hxa
  have e₂ := short_end t hq hb hxq
  have eq : q⁻¹ • (∫ y in a..x, osc t y) + q⁻¹ • (∫ y in x..x + n * q, osc t y) =
      q⁻¹ • (∫ y in a..b, osc t y) + q⁻¹ • (∫ y in b..x + n * q, osc t y) := by
    rw [← smul_add, ← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (osc_int t ha hx) (osc_int t hx pe),
      intervalIntegral.integral_add_adjacent_intervals (osc_int t ha pb) (osc_int t pb pe)]
  rw [show (∑ j ∈ Finset.range n, osc t (x + j * q)) - q⁻¹ • (∫ y in a..b, osc t y) =
      (q⁻¹ • (∫ y in b..x + n * q, osc t y) - q⁻¹ • (∫ y in a..x, osc t y)) -
        (q⁻¹ • (∫ y in x..x + n * q, osc t y) - ∑ j ∈ Finset.range n, osc t (x + j * q)) by
        linear_combination (norm := module) eq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) c).trans ?_)
  linarith

private theorem enumerate {a b d q : ℕ} (hq : 0 < q) (hab : a ≤ b) :
    ∃ x n : ℕ, a < x ∧ x ≤ a + q ∧ b < x + n * q ∧ x + n * q ≤ b + q ∧
      ∀ F : ℕ → ℂ, (∑ m ∈ (Finset.Ioc a b).filter (fun m => d ≡ m [MOD q]), F m) =
        ∑ j ∈ Finset.range n, F (x + j * q) := by
  classical
  have e : ∃ x, a < x ∧ d ≡ x [MOD q] := by
    refine ⟨d + (a + 1) * q, ?_, Nat.modEq_add_mul_modulus_iff.mpr Nat.ModEq.rfl⟩
    nlinarith
  let x := Nat.find e
  obtain ⟨hax, hdx⟩ : a < x ∧ d ≡ x [MOD q] := Nat.find_spec e
  have hxa : x ≤ a + q := by
    by_contra h
    have he : a < x - q ∧ d ≡ x - q [MOD q] :=
      ⟨by omega, (Nat.modEq_sub_modulus_iff (by omega : q ≤ x)).mpr hdx⟩
    have hmin : x ≤ x - q := Nat.find_min' e he
    omega
  have f : ∃ n, b < x + n * q := by
    exact ⟨b + 1, by nlinarith⟩
  let n := Nat.find f
  have hnb : b < x + n * q := Nat.find_spec f
  have hbn : x + n * q ≤ b + q := by
    by_cases hn : n = 0
    · simp [hn]
      omega
    have hmin : ¬ b < x + (n - 1) * q := Nat.find_min f (show n - 1 < n by omega)
    rw [Nat.sub_mul, one_mul] at hmin
    omega
  refine ⟨x, n, hax, hxa, hnb, hbn,?_⟩
  intro F
  symm
  refine Finset.sum_bij (fun j _ => x + j * q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hlt := Finset.mem_range.mp hj
    have hmin : ¬ b < x + j * q := Nat.find_min f hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      Nat.modEq_add_mul_modulus_iff.mpr hdx⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
  · intro m hm
    obtain ⟨hb', hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hb'
    have hxm : x ≤ m := Nat.find_min' e ⟨ham, hd⟩
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hxm).mp (hdx.symm.trans hd)
    rw [mul_comm] at hj
    refine ⟨j, Finset.mem_range.mpr ?_, by omega⟩
    by_contra h
    have := Nat.mul_le_mul_right q (le_of_not_gt h)
    omega

/-- The simultaneous shift-two classes are compatible exactly at gcd dividing
two. A single residue modulo the least common multiple represents each
compatible pair. -/
theorem classes {j k : ℕ} (hk : 0 < k) (h : j.gcd k ∣ 2) :
    ∃ d : ℕ, ∀ m : ℕ, (j ∣ m ∧ k ∣ m + 2) ↔ d ≡ m [MOD j.lcm k] := by
  have h₁ : k * 2 - 2 + 2 = k * 2 := by omega
  have h₂ : j.gcd k ∣ k * 2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have e : 0 ≡ k * 2 - 2 [MOD j.gcd k] :=
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub h₂ h)).symm
  obtain ⟨d, hj, hk'⟩ := Nat.chineseRemainder' e
  have hd : d + 2 ≡ 0 [MOD k] := by
    have u := hk'.add_right 2
    rw [h₁] at u
    exact u.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  refine ⟨d, fun m => ?_⟩
  rw [← Nat.modEq_zero_iff_dvd,
    ← Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.mod_lcm (hj.trans h1.symm) (Nat.ModEq.add_right_cancel' 2 (hd.trans h2.symm))
  · intro h1
    exact ⟨(h1.of_dvd (Nat.dvd_lcm_left j k)).symm.trans hj,
      ((h1.of_dvd (Nat.dvd_lcm_right j k)).symm.add_right 2).trans hd⟩

theorem incompatible {j k m : ℕ} (h : ¬ j.gcd k ∣ 2) :
    ¬ (j ∣ m ∧ k ∣ m + 2) := by
  rintro ⟨hj, hk⟩
  have hm := dvd_trans (Nat.gcd_dvd_left j k) hj
  have hp := dvd_trans (Nat.gcd_dvd_right j k) hk
  apply h
  simpa using Nat.dvd_sub hp hm

/-- A uniform absolute error for an individual compatible divisor pair.
The lower endpoint is excluded, the upper endpoint included. -/
theorem crt_quadrature {a b j k : ℕ} {t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hj : 0 < j) (hk : 0 < k) (h : j.gcd k ∣ 2)
    (hstep : (1 + |t|) * (j.lcm k : ℝ) ≤ (a : ℝ) / 2) :
    ‖(∑ m ∈ (Finset.Ioc a b).filter (fun m => j ∣ m ∧ k ∣ m + 2), osc t m) -
       (j.lcm k : ℝ)⁻¹ • (∫ y in (a : ℝ)..b, osc t y)‖ ≤ 9 := by
  obtain ⟨d, hd⟩ := classes hk h
  have hq : 0 < j.lcm k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hj.ne' hk.ne')
  obtain ⟨x, n, hax, hxa, hnb, hbn, hf⟩ := enumerate (d := d) hq hab
  have e : (Finset.Ioc a b).filter (fun m => j ∣ m ∧ k ∣ m + 2) =
      (Finset.Ioc a b).filter (fun m => d ≡ m [MOD j.lcm k]) := by
    ext m
    simp only [Finset.mem_filter, hd m]
  rw [e, hf (fun m => osc t m)]
  push_cast
  exact progression (a := a) (b := b) (x := x) (q := j.lcm k) n (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hq) (by exact_mod_cast hax.le)
    (by exact_mod_cast hxa) (by exact_mod_cast hnb.le) (by exact_mod_cast hbn) hstep

/-- The wider band T = X / (M K)^2 works for all the progression steps
q ≤ M² as soon as K ≥ 2 and T ≥ 1. -/
theorem width_step {t T X M K q : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T)
    (hK : 2 ≤ K) (hq : q ≤ M ^ 2) (h : T * (M * K) ^ 2 ≤ X) :
    (1 + |t|) * q ≤ X / 2 := by
  calc
    _ ≤ (1 + |t|) * M ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ (2 * T) * M ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ T * (M * K) ^ 2 / 2 := by
      rw [mul_pow]
      nlinarith [mul_nonneg (show 0 ≤ T * M ^ 2 by positivity)
        (show 0 ≤ K ^ 2 - 4 by nlinarith)]
    _ ≤ X / 2 := by linarith

open CompositeMellinTransfer

private theorem normalize (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phase (Real.log (y / x)) t = osc t x⁻¹ * osc t y := by
  rw [← osc_mul t (inv_pos.mpr hx) hy, inv_mul_eq_div]
  unfold phase osc
  push_cast
  rw [mul_comm _ Complex.I]

/-- Uniform normalized progression error throughout the extended band,
for any integer subinterval. Take M = YB and K = exp((log log X)²). -/
theorem crt_band {X a b j k : ℕ} {t T M K : ℝ} (hX : 0 < X) (ha : X ≤ a)
    (hb : a ≤ b) (hj : 0 < j) (hk : 0 < k) (h : j.gcd k ∣ 2)
    (hK : 2 ≤ K) (hT : 1 ≤ T) (ht : |t| ≤ T) (hD : T * (M * K) ^ 2 ≤ X)
    (hjM : (j : ℝ) ≤ M) (hkM : (k : ℝ) ≤ M) :
    ‖(∑ m ∈ (Finset.Ioc a b).filter (fun m => j ∣ m ∧ k ∣ m + 2),
          phase (Real.log ((m : ℝ) / X)) t) -
       (j.lcm k : ℝ)⁻¹ • (∫ y in (a : ℝ)..b, phase (Real.log (y / X)) t)‖ ≤ 9 := by
  have px : 0 < (X : ℝ) := by exact_mod_cast hX
  have hp : 0 < M :=
    lt_of_lt_of_le (by exact_mod_cast hj : 0 < (j : ℝ)) hjM
  have hq : (j.lcm k : ℝ) ≤ M ^ 2 := by
    rw [sq]
    refine le_trans ?_ (mul_le_mul hjM hkM (Nat.cast_nonneg _) hp.le)
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hj hk)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have c := crt_quadrature (hX.trans_le ha) hb hj hk h
    ((width_step hT ht hK hq hD).trans (by gcongr))
  have e : (∫ y in (a : ℝ)..b, phase (Real.log (y / X)) t) =
      osc t (X : ℝ)⁻¹ * (∫ y in (a : ℝ)..b, osc t y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by exact_mod_cast hb : (a : ℝ) ≤ b)] at hy
    exact normalize t px (px.trans_le ((by exact_mod_cast ha : (X : ℝ) ≤ a).trans hy.1))
  rw [e, ← mul_smul_comm]
  let S := (Finset.Ioc a b).filter (fun m => j ∣ m ∧ k ∣ m + 2)
  have u : (∑ m ∈ S, phase (Real.log ((m : ℝ) / X)) t) =
      osc t (X : ℝ)⁻¹ * ∑ m ∈ S, osc t m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    exact normalize t px (by exact_mod_cast (hX.trans_le ha).trans (Finset.mem_Ioc.mp
      (Finset.mem_filter.mp hm).1).1)
  rw [u, ← mul_sub, norm_mul, osc_norm, one_mul]
  exact c

/-- The normalized phase used in `pair` obeys the same bound, throughout
the band of Note 493. Here B is `smallDivisor X`, M is YB and K is B. -/
theorem crt_wide {X b j k : ℕ} {t Y : ℝ} (hX : 0 < X) (hb : X ≤ b)
    (hj : 0 < j) (hk : 0 < k) (h : j.gcd k ∣ 2)
    (hB : 2 ≤ smallDivisor X) (hT : 1 ≤ width X Y) (ht : |t| ≤ width X Y)
    (hjM : (j : ℝ) ≤ Y * smallDivisor X) (hkM : (k : ℝ) ≤ Y * smallDivisor X) :
    ‖(∑ m ∈ (Finset.Ioc X b).filter (fun m => j ∣ m ∧ k ∣ m + 2),
          phase (Real.log ((m : ℝ) / X)) t) -
       (j.lcm k : ℝ)⁻¹ • (∫ y in (X : ℝ)..b, phase (Real.log (y / X)) t)‖ ≤ 9 := by
  have hp : 0 < Y * smallDivisor X :=
    lt_of_lt_of_le (by exact_mod_cast hj : 0 < (j : ℝ)) hjM
  have hD : width X Y * ((Y * smallDivisor X) * smallDivisor X) ^ 2 ≤ (X : ℝ) := by
    rw [width, show ((Y * smallDivisor X) * smallDivisor X) ^ 2 =
        Y ^ 2 * smallDivisor X ^ 4 by ring, div_mul_cancel₀]
    have h₁ := (mul_ne_zero_iff.mp hp.ne').1
    have h₂ := (mul_ne_zero_iff.mp hp.ne').2
    exact mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)
  exact crt_band hX le_rfl hb hj hk h hB hT ht hD hjM hkM

/-- Summed error for a finite signed expansion of the compatible classes.
The cost is at most 9 times its ℓ¹ norm, uniformly in t. -/
theorem crt_expansion {X a b : ℕ} {t T M K : ℝ} (hX : 0 < X) (ha : X ≤ a)
    (hb : a ≤ b) (hK : 2 ≤ K) (hT : 1 ≤ T) (ht : |t| ≤ T) (hD : T * (M * K) ^ 2 ≤ X)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (hs : ∀ z ∈ S, 0 < z.1 ∧ 0 < z.2 ∧ z.1.gcd z.2 ∣ 2 ∧
      (z.1 : ℝ) ≤ M ∧ (z.2 : ℝ) ≤ M) :
    ‖(∑ z ∈ S, c z * ∑ m ∈ (Finset.Ioc a b).filter
          (fun m => z.1 ∣ m ∧ z.2 ∣ m + 2), phase (Real.log ((m : ℝ) / X)) t) -
       (∑ z ∈ S, c z * ((z.1.lcm z.2 : ℝ)⁻¹ •
          (∫ y in (a : ℝ)..b, phase (Real.log (y / X)) t)))‖ ≤
      (∑ z ∈ S, ‖c z‖) * 9 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro z hz
  obtain ⟨hj, hk, h, hjM, hkM⟩ := hs z hz
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (crt_band hX ha hb hj hk h hK hT ht hD hjM hkM)
    (norm_nonneg _)

/-- A weighted version of elementary partial summation. The auxiliary
function V controls variation of the weight on each subinterval. -/
def discrepancy (P : ℕ → Prop) [DecidablePred P] (X b : ℕ) (c : ℝ) (F : ℝ → ℂ) :=
  (∑ m ∈ (Finset.Ioc X b).filter P, F m) - c • (∫ y in (X : ℝ)..b, F y)

private theorem disc_succ (P : ℕ → Prop) [DecidablePred P] {X b : ℕ} (hb : X ≤ b)
    (c : ℝ) (F : ℝ → ℂ) (hF : ∀ y ≥ (X : ℝ), ContinuousAt F y) :
    discrepancy P X (b + 1) c F =
      discrepancy P X b c F + (if P (b + 1) then F (↑(b + 1 : ℕ)) else 0) -
        c • (∫ y in (b : ℝ)..↑(b + 1 : ℕ), F y) := by
  have hx : (X : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (b : ℝ) ≤ ↑(b + 1 : ℕ) := by exact_mod_cast (Nat.le_succ b)
  have i : IntervalIntegrable F volume (X : ℝ) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact fun y hy => (hF y hy.1).continuousWithinAt
  have j : IntervalIntegrable F volume (b : ℝ) ↑(b + 1 : ℕ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h1]
    exact fun y hy => (hF y (hx.trans hy.1)).continuousWithinAt
  have e : Finset.Ioc X (b + 1) = insert (b + 1) (Finset.Ioc X b) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  unfold discrepancy
  rw [← intervalIntegral.integral_add_adjacent_intervals i j, smul_add, e,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_insert (by simp)]
  abel

theorem weighted {P : ℕ → Prop} [DecidablePred P] {X b : ℕ} {c C : ℝ}
    {F w : ℝ → ℂ} {V : ℝ → ℝ} (hb : X ≤ b)
    (hc : |c| ≤ 1) (hF : ∀ y ≥ (X : ℝ), ContinuousAt F y)
    (hw : ∀ y ≥ (X : ℝ), ContinuousAt w y) (hN : ∀ y ≥ (X : ℝ), ‖F y‖ ≤ 1)
    (hv : ∀ x y : ℝ, (X : ℝ) ≤ x → x ≤ y → ‖w x - w y‖ ≤ V y - V x)
    (h : ∀ n : ℕ, X ≤ n → ‖discrepancy P X n c F‖ ≤ C) :
    ‖discrepancy P X b c (fun y => w y * F y)‖ ≤
       (C + 1) * (V b - V X) + ‖w b‖ * C := by
  let D (n : ℕ) := discrepancy P X n c (fun y => w y * F y) -
    w n * discrepancy P X n c F
  have t : ‖D b‖ ≤ (C + 1) * (V b - V X) := by
    induction b, hb using Nat.le_induction with
    | base => simp [D, discrepancy]
    | succ b hb ih =>
      have hx : (X : ℝ) ≤ b := by exact_mod_cast hb
      let z : ℝ := ↑(b + 1 : ℕ)
      have hz : (b : ℝ) ≤ z := by unfold z; exact_mod_cast (Nat.le_succ b)
      have h₀ := hv b z hx hz
      have h₁ := (norm_nonneg _).trans h₀
      have h₂ : ∀ y ∈ Ι (b : ℝ) z, ‖w y * F y - w z * F y‖ ≤ V z - V b := by
        rw [uIoc_of_le hz]
        intro y hy
        have hy' := hx.trans hy.1.le
        have hh := (norm_nonneg _).trans (hv b y hx hy.1.le)
        rw [← sub_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hN y hy')).trans
          ((hv y z hy' hy.2).trans (by linarith))
      have ha := intervalIntegral.norm_integral_le_of_norm_le_const h₂
      rw [show z - b = 1 by simp [z], abs_one, mul_one] at ha
      have hc' : ‖c • (∫ y in (b : ℝ)..z, w y * F y - w z * F y)‖ ≤ V z - V b := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ha
      have hl : ‖(w b - w z) * discrepancy P X b c F‖ ≤ (V z - V b) * C := by
        rw [norm_mul]
        exact mul_le_mul h₀ (h b hb) (norm_nonneg _) h₁
      have e : D (b + 1) = D b + (w b - w z) * discrepancy P X b c F -
          c • (∫ y in (b : ℝ)..z, w y * F y - w z * F y) := by
        have i : IntervalIntegrable (fun y => w y * F y) volume (b : ℝ) z := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hz]
          intro y hy
          exact ((hw y (hx.trans hy.1)).mul (hF y (hx.trans hy.1))).continuousWithinAt
        have j : IntervalIntegrable (fun y => w z * F y) volume (b : ℝ) z := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hz]
          intro y hy
          exact (continuousAt_const.mul (hF y (hx.trans hy.1))).continuousWithinAt
        unfold D
        rw [disc_succ P hb c (fun y => w y * F y)
            (fun y hy => (hw y hy).mul (hF y hy)),
          disc_succ P hb c F hF, intervalIntegral.integral_sub i j,
          intervalIntegral.integral_const_mul, smul_sub, ← mul_smul_comm]
        unfold z
        split <;> ring
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add ih hl)) hc').trans ?_)
      change _ ≤ (C + 1) * (V z - V X)
      exact le_of_eq (by ring)
  have p := norm_add_le (D b) (w b * discrepancy P X b c F)
  unfold D at p
  rw [sub_add_cancel, norm_mul] at p
  exact p.trans (add_le_add t (mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _)))

/-- Weighted version of `crt_band` with an arbitrary variation majorant V.
Taking V equal to a monotone weight (or its negative) controls a single
logarithmic multiplier. -/
theorem crt_weighted {X b j k : ℕ} {t T M K : ℝ} (hX : 0 < X)
    (hb : X ≤ b) (hj : 0 < j) (hk : 0 < k) (h : j.gcd k ∣ 2)
    (hK : 2 ≤ K) (hT : 1 ≤ T) (ht : |t| ≤ T) (hD : T * (M * K) ^ 2 ≤ X)
    (hjM : (j : ℝ) ≤ M) (hkM : (k : ℝ) ≤ M) {w : ℝ → ℂ} {V : ℝ → ℝ}
    (hw : ∀ y ≥ (X : ℝ), ContinuousAt w y)
    (hv : ∀ x y : ℝ, (X : ℝ) ≤ x → x ≤ y → ‖w x - w y‖ ≤ V y - V x) :
    ‖discrepancy (fun m => j ∣ m ∧ k ∣ m + 2) X b (j.lcm k : ℝ)⁻¹
        (fun y => w y * phase (Real.log (y / X)) t)‖ ≤
       (9 + 1) * (V b - V X) + ‖w b‖ * 9 := by
  have q : (1 : ℝ) ≤ j.lcm k := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hj.ne' hk.ne')
  have hc : |(j.lcm k : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ q
  refine weighted hb hc (F := fun y => phase (Real.log (y / X)) t) ?_ hw ?_ hv ?_
  · intro y hy
    have px : 0 < (X : ℝ) := by exact_mod_cast hX
    have py := px.trans_le hy
    unfold phase
    fun_prop (disch := positivity)
  · intro y _
    simp [phase, Complex.norm_exp]
  · intro n hn
    exact crt_band hX le_rfl hn hj hk h hK hT ht hD hjM hkM

/-- The two coefficients in the truncated model. The false branch is λ,
the true branch multiplies the extra divisor sum. -/
def coeff (v : ℝ) (d : Bool) (y : ℝ) : ℝ :=
  if d then 1 - 1 / (v * Real.log y) else 1 / (v * Real.log y)

private theorem coeff_props {X v x y : ℝ} (hX : 1 < X) (hv : 0 < v)
    (hL : 1 ≤ v * Real.log X) (hx : X ≤ x) (hxy : x ≤ y) (d : Bool) :
    ContinuousAt (coeff v d) x ∧ 0 ≤ coeff v d x ∧ coeff v d x ≤ 1 ∧
      |coeff v d x - coeff v d y| ≤ coeff v false x - coeff v false y := by
  have px : 0 < x := by linarith
  have p : 1 ≤ v * Real.log x :=
    hL.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hx) hv.le)
  have q := mul_le_mul_of_nonneg_left (Real.log_le_log px hxy) hv.le
  have pp : 0 < v * Real.log x := by linarith
  have u := (one_div_le_one_div_of_le pp q)
  have r := one_div_pos.mpr pp
  have s : 1 / (v * Real.log x) ≤ 1 := by rw [div_le_iff₀ pp, one_mul]; exact p
  have c : ContinuousAt (fun y => 1 / (v * Real.log y)) x := by
    fun_prop (disch := first | exact px.ne' | exact pp.ne')
  cases d
  · refine ⟨c, r.le, s, ?_⟩
    simp only [coeff, Bool.false_eq_true, if_false]
    exact (abs_of_nonneg (sub_nonneg.mpr u)).le
  · refine ⟨continuousAt_const.sub c, sub_nonneg.mpr s, sub_le_self _ r.le, ?_⟩
    simp only [coeff, Bool.false_eq_true, if_false, if_true]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A concrete bound for every product of the two model coefficients at
opposite endpoints. It costs at most 29 per compatible divisor pair. -/
theorem crt_model {X b j k : ℕ} {t T M K v : ℝ} (hX : 1 < X)
    (hb : X ≤ b) (hj : 0 < j) (hk : 0 < k) (h : j.gcd k ∣ 2)
    (hK : 2 ≤ K) (hT : 1 ≤ T) (ht : |t| ≤ T) (hD : T * (M * K) ^ 2 ≤ X)
    (hjM : (j : ℝ) ≤ M) (hkM : (k : ℝ) ≤ M) (hv : 0 < v)
    (hL : 1 ≤ v * Real.log X) (d e : Bool) :
    ‖discrepancy (fun m => j ∣ m ∧ k ∣ m + 2) X b (j.lcm k : ℝ)⁻¹
        (fun y => ↑(coeff v d y * coeff v e (y + 2)) * phase (Real.log (y / X)) t)‖ ≤
       29 := by
  let w (y : ℝ) : ℂ := ↑(coeff v d y * coeff v e (y + 2))
  let V (y : ℝ) := -coeff v false y - coeff v false (y + 2)
  have px : (1 : ℝ) < X := by exact_mod_cast hX
  have hw : ∀ y ≥ (X : ℝ), ContinuousAt w y := by
    intro y hy
    have a := (coeff_props px hv hL hy le_rfl d).1
    have f := (coeff_props px hv hL (show (X : ℝ) ≤ y + 2 by linarith) le_rfl e).1
    have r : ContinuousAt (fun z : ℝ => coeff v e (z + 2)) y :=
      ContinuousAt.comp (f := fun z : ℝ => z + 2) (x := y) f (by fun_prop)
    exact Complex.continuous_ofReal.continuousAt.comp (a.mul r)
  have hvar : ∀ x y : ℝ, (X : ℝ) ≤ x → x ≤ y → ‖w x - w y‖ ≤ V y - V x := by
    intro x y hx hxy
    obtain ⟨_, _, _, ax⟩ := coeff_props px hv hL hx hxy d
    obtain ⟨_, bx, cx, dx⟩ := coeff_props px hv hL (show (X : ℝ) ≤ x + 2 by linarith)
      (show x + 2 ≤ y + 2 by linarith) e
    obtain ⟨_, by', cy, _⟩ := coeff_props px hv hL (hx.trans hxy) le_rfl d
    unfold w V
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show coeff v d x * coeff v e (x + 2) - coeff v d y * coeff v e (y + 2) =
        (coeff v d x - coeff v d y) * coeff v e (x + 2) +
          coeff v d y * (coeff v e (x + 2) - coeff v e (y + 2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg bx, abs_of_nonneg by']
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) cx).trans ax)
      ((mul_le_of_le_one_left (abs_nonneg _) cy).trans dx)).trans ?_
    exact le_of_eq (by ring)
  refine (crt_weighted (show 0 < X by omega) hb hj hk h hK hT ht hD hjM hkM hw hvar).trans ?_
  have hb' : (X : ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (X : ℝ) ≤ (b : ℝ) + 2 := by linarith
  obtain ⟨_, u, q, _⟩ := coeff_props px hv hL hb' le_rfl d
  obtain ⟨_, r, s, _⟩ := coeff_props px hv hL h2 le_rfl e
  have hw1 : ‖w b‖ ≤ 1 := by
    unfold w
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg u r)]
    exact (mul_le_of_le_one_right u s).trans q
  have hV : V b - V X ≤ 2 := by
    unfold V
    linarith [(coeff_props px hv hL hb' le_rfl false).2.1,
      (coeff_props px hv hL h2 le_rfl false).2.1,
      (coeff_props px hv hL le_rfl le_rfl false).2.2.1,
      (coeff_props px hv hL (show (X : ℝ) ≤ X + (2 : ℝ) by linarith) le_rfl false).2.2.1]
  linarith

end RiemannResearch.Analysis.MellinCRT
