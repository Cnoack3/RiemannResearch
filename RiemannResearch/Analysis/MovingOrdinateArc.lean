import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # From translated count moments to moving circle arcs
The physical window input is the moment estimate in
`RH/ActualHalfPeriodOrdinateMatching.md` (Tsang, Acta Arith. 46 (1986),
Theorem 4), after scaling height to turns, periodically extending the finite
sample on a whole number of turns, and centering by its empirical intensity.
Hermite's floor identity folds these physical counts onto the circle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.MovingOrdinateArc

variable {ι : Type*} [Fintype ι]

/-- An increment counts copies in a left-open, right-closed interval, after
repeating the sample with period R. Differences are normalized by sample size. -/
def lift (X : ι → ℝ) (R t : ℝ) : ℝ :=
  (∑ i, (⌊(t - X i) / R⌋ : ℤ) : ℝ) / Fintype.card ι

theorem lift_mono (X : ι → ℝ) {R : ℝ} (hR : 0 < R) : Monotone (lift X R) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hR.le)

theorem unit_increment_eq_fraction (X : ι → ℝ) (a : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    lift X 1 (a + w) - lift X 1 a =
      (∑ i, if Int.fract (a + w - X i) < w then (1 : ℝ) else 0) / Fintype.card ι := by
  unfold lift
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_one]
  let y := a + w - X i
  have he : a - X i = (Int.fract y - w) + (⌊y⌋ : ℝ) := by
    linarith only [Int.floor_add_fract y, show y = a + w - X i from rfl]
  rw [he, Int.floor_add_intCast]
  change (⌊y⌋ : ℝ) - ((⌊Int.fract y - w⌋ + ⌊y⌋ : ℤ) : ℝ) = _
  by_cases h : Int.fract y < w
  · have hf : ⌊Int.fract y - w⌋ = -1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [Int.fract_nonneg y, hw.2], by push_cast; linarith⟩
    rw [hf, if_pos h]
    push_cast
    ring
  · have hf : ⌊Int.fract y - w⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by linarith, by linarith [Int.fract_lt_one y, hw.1]⟩
    rw [hf, if_neg h]; simp

/-- Signed centered count in a window of w turns for the long-period sample. -/
def windowError (X : ι → ℝ) (m : ℕ) (w x : ℝ) :=
  (m : ℝ) * (lift X m (x + w) - lift X m x) - w

/-- An integer form of Hermite's floor identity. Shifting the summation
window by one removes its first entry and adds that entry plus one. -/
private theorem hermite_ediv (z : ℤ) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.range m, (z + k) / (m : ℤ) = z := by
  let f := fun b : ℤ => ∑ k ∈ Finset.range m, (b + k) / (m : ℤ)
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have step (b : ℤ) : f (b + 1) = f b + 1 := by
    let g := fun k : ℕ => (b + k) / (m : ℤ)
    have h := (Finset.sum_range_succ' g m).symm.trans (Finset.sum_range_succ g m)
    have h1 (k : ℕ) : g (k + 1) = (b + 1 + k) / (m : ℤ) := by dsimp [g]; ring_nf
    simp only [h1] at h
    dsimp [f, g] at *
    have hend : (b + (m : ℤ)) / (m : ℤ) = b / m + 1 := by
      simpa only [one_mul] using Int.add_mul_ediv_right b 1 hm'
    rw [hend] at h
    simp at h
    omega
  change f z = z
  induction z using Int.induction_on with
  | zero =>
    apply Finset.sum_eq_zero
    intro k hk
    simp only [zero_add]
    exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Finset.mem_range.mp hk)
  | succ i ih => rw [step, ih]
  | pred i ih => have h := step (-(i : ℤ) - 1); rw [sub_add_cancel] at h; omega

private theorem sum_lift (X : ι → ℝ) {m : ℕ} (hm : 0 < m) (a : ℝ) :
    ∑ k ∈ Finset.range m, lift X m (a + k) = lift X 1 a := by
  have hmc : (m : ℝ) ≠ 0 := by positivity
  unfold lift
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [div_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he (k : ℕ) : ⌊(a + (k : ℝ) - X i) / m⌋ = (⌊a - X i⌋ + k) / (m : ℤ) := by
    rw [show a + (k : ℝ) - X i = a - X i + k by ring, Int.floor_div_natCast, Int.floor_add_natCast]
  simp_rw [he]
  exact_mod_cast hermite_ediv ⌊a - X i⌋ hm

theorem fold_errors (X : ι → ℝ) {m : ℕ} (hm : 0 < m) (w a : ℝ) :
    ∑ k ∈ Finset.range m, windowError X m w (a + k) =
      (m : ℝ) * (lift X 1 (a + w) - lift X 1 a - w) := by
  simp only [windowError, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show ∀ k : ℕ, a + (k : ℝ) + w = a + w + k by intro k; ring, sum_lift X hm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Control of ordinary translated count moments on one long period, in turns.
The period length in physical height is m times the one-turn period. -/
def WindowMoment (X : ι → ℝ) (m p : ℕ) (B : ℝ) : Prop :=
  ∀ w ∈ Icc (0 : ℝ) (3 / 2), ∀ a : ℝ,
    IntervalIntegrable (fun x => |windowError X m w x| ^ p) volume a (a + m) ∧
    (∫ x in a..(a + m), |windowError X m w x| ^ p) ≤ (m : ℝ) * B ^ p

/-- Count the actual sample in (x,x+w], before mapping it to the circle. -/
def ordinaryWindowError (X : ι → ℝ) (m : ℕ) (w x : ℝ) : ℝ :=
  (m : ℝ) * ((∑ i, if x < X i ∧ X i ≤ x + w then (1 : ℝ) else 0) / Fintype.card ι) - w

/-- On a period containing the complete sample, a two-turn margin at the
left edge makes every tested window an ordinary count of the original labels. -/
theorem windowMoment_of_ordinary (X : ι → ℝ) {a B : ℝ} {m p : ℕ} (hm : 0 < m)
    (hX : ∀ i, a + 2 < X i ∧ X i < a + m)
    (h : ∀ w ∈ Icc (0 : ℝ) (3 / 2),
      let f := fun x => |ordinaryWindowError X m w x| ^ p
      IntervalIntegrable f volume a (a + m) ∧ (∫ x in a..(a + m), f x) ≤ (m : ℝ) * B ^ p) :
    WindowMoment X m p B := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hadd (t : ℝ) : lift X m (t + m) = lift X m t + (Fintype.card ι : ℝ) / Fintype.card ι := by
    unfold lift
    rw [← add_div]
    congr 1
    simp_rw [show ∀ i, (t + (m : ℝ) - X i) / m = (t - X i) / m + 1 by intro i; field_simp; ring,
      Int.floor_add_one, Int.cast_add, Int.cast_one]
    simp [Finset.sum_add_distrib]
  intro w hw b
  let g := fun x => |windowError X m w x| ^ p
  let f := fun x => |ordinaryWindowError X m w x| ^ p
  have hperiod : Function.Periodic g (m : ℝ) := by
    intro x
    dsimp [g, windowError]
    rw [show x + (m : ℝ) + w = x + w + m by ring, hadd, hadd, add_sub_add_right_eq_sub]
  have he (x : ℝ) (hx : x ∈ Icc a (a + m)) : g x = f x := by
    suffices hwc : lift X m (x + w) - lift X m x =
        (∑ i, if x < X i ∧ X i ≤ x + w then (1 : ℝ) else 0) / Fintype.card ι by
      simp only [g, f, windowError, ordinaryWindowError, hwc]
    unfold lift
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hf (t : ℝ) (ht : t ∈ Icc a (a + m + 3 / 2)) :
        ⌊(t - X i) / (m : ℝ)⌋ = if t < X i then - 1 else 0 := by
      split_ifs with hti
      · apply Int.floor_eq_iff.mpr
        constructor
        · push_cast; apply (le_div_iff₀ hm0).mpr; linarith [ht.1, (hX i).2]
        · norm_num; exact div_neg_of_neg_of_pos (sub_neg.mpr hti) hm0
      · apply Int.floor_eq_zero_iff.mpr
        exact ⟨div_nonneg (by linarith) hm0.le, (div_lt_one hm0).mpr (by linarith [ht.2, (hX i).1])⟩
    rw [hf _ ⟨by linarith [hx.1, hw.1], by linarith [hx.2, hw.2]⟩,
      hf _ ⟨hx.1, by linarith [hx.2]⟩]
    split_ifs <;> push_cast <;> try norm_num
    all_goals grind
  obtain ⟨hi, hb⟩ := h w hw
  have hi' : IntervalIntegrable g volume a (a + m) := by
    apply (intervalIntegrable_congr (g := f) ?_).mpr hi
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    exact he x ⟨hx.1.le, hx.2⟩
  refine ⟨hperiod.intervalIntegrable hm0.ne' hi' _ _, ?_⟩
  change (∫ x in b..(b + m), g x) ≤ _
  rw [hperiod.intervalIntegral_add_eq b a]
  apply le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hb
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact he x hx

private theorem plateau (X : ι → ℝ) {m n : ℕ} (hm : 0 < m) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpow : 1 ≤ ε * 2 ^ (n + 1)) (hM : WindowMoment X m (n + 1) B)
    {a w Y : ℝ} (hw : w ∈ Icc 0 (3 / 2))
    (hp : ∀ x ∈ Icc a (a + ε), Y ≤ |lift X 1 (x + w) - lift X 1 x - w|) :
    Y ≤ 2 * B := by
  by_contra! hY
  have hY0 : 0 ≤ Y := by linarith
  have hm0 : 0 < (m : ℝ) := by positivity
  let g := fun x : ℝ => |windowError X m w x| ^ (n + 1)
  have hg (x : ℝ) : 0 ≤ g x := by dsimp [g]; positivity
  have hi (x : ℝ) : IntervalIntegrable g volume x (x + 1) := by
    apply (hM w hw x).1.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact Icc_subset_Icc le_rfl (by linarith)
  have hi' (k : ℕ) : IntervalIntegrable (fun x : ℝ => g (x + k)) volume a (a + ε) := by
    rw [IntervalIntegrable.comp_add_right_iff (by finiteness)]
    apply (hi (a + k)).mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hpoint (x : ℝ) (hx : x ∈ Icc a (a + ε)) :
      (m : ℝ) * Y ^ (n + 1) ≤ ∑ k ∈ Finset.range m, g (x + k) := by
    let f := fun k : ℕ => windowError X m w (x + k)
    have hs : (m : ℝ) * Y ≤ ∑ k ∈ Finset.range m, |f k| := calc
      _ ≤ m * |lift X 1 (x + w) - lift X 1 x - w| := by gcongr; exact hp x hx
      _ = |∑ k ∈ Finset.range m, f k| := by
        rw [show (∑ k ∈ Finset.range m, f k) = _ from fold_errors X hm w x,
          abs_mul, abs_of_pos hm0]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    have hj := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range m) f
      (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 1 n)
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring] at hj
    simp only [Finset.card_range, Real.rpow_natCast] at hj
    have hle := (pow_le_pow_left₀ (mul_nonneg hm0.le hY0) hs (n + 1)).trans hj
    rw [mul_pow, pow_succ (m : ℝ), mul_assoc] at hle
    exact le_of_mul_le_mul_left hle (pow_pos hm0 n)
  have hint (s : Finset ℕ) : IntervalIntegrable (fun x => ∑ k ∈ s, g (x + k)) volume a (a + ε) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simpa only [Finset.sum_insert hk] using (hi' k).add ih
  have hfirst := intervalIntegral.integral_mono_on (show a ≤ a + ε by linarith)
    intervalIntegrable_const (hint (Finset.range m)) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_finsetSum (fun k _ => hi' k)] at hfirst
  have hb (k : ℕ) : (∫ x in a..(a + ε), g (x + k)) ≤ ∫ x in (a + k)..(a + (k + 1 : ℕ)), g x := by
    rw [intervalIntegral.integral_comp_add_right]
    have he : a + ((k + 1 : ℕ) : ℝ) = (a + k) + 1 := by push_cast; ring
    rw [he]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall hg) (hi _)
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range m) => hb k)
  rw [intervalIntegral.sum_integral_adjacent_intervals] at hsum
  · simp only [Nat.cast_zero, add_zero] at hsum
    have htot := (hfirst.trans hsum).trans (hM w hw a).2
    have h₁ : B ^ (n + 1) ≤ ε * (2 * B) ^ (n + 1) := by
      rw [mul_pow, ← mul_assoc]
      exact le_mul_of_one_le_left (pow_nonneg hB _) hpow
    have h₂ := pow_lt_pow_left₀ hY (by positivity) (Nat.succ_ne_zero n)
    rw [mul_left_comm] at htot
    exact (not_lt_of_ge ((le_of_mul_le_mul_left htot hm0).trans h₁))
      (mul_lt_mul_of_pos_left h₂ hε)
  · intro k _
    simpa only [Nat.cast_add_one, ← add_assoc] using hi (a + k)

/-- A width-ε enlargement or contraction persists for an ε-interval of
starting points. The long-period count moment therefore controls every arc. -/
theorem arc_error_le_of_windowMoment (X : ι → ℝ) {m n : ℕ} (hm : 0 < m) {q B : ℝ}
    (hq : 2 ≤ q) (hB : 0 ≤ B) (horder : q ≤ (2 : ℝ) ^ (n + 1))
    (hM : WindowMoment X m (n + 1) B) (a : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    |lift X 1 (a + w) - lift X 1 a - w| ≤ 1 / q + 2 * B := by
  let ε := 1 / q
  have hq0 : 0 < q := by linarith
  have hε : 0 < ε := one_div_pos.mpr hq0
  have hε1 : ε ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
  have hhalf : ε ≤ 1 / 2 := (div_le_div_iff₀ hq0 (by norm_num)).mpr (by linarith)
  have hpow : 1 ≤ ε * 2 ^ (n + 1) := by
    dsimp [ε]; rw [one_div, mul_comm, ← div_eq_mul_inv, one_le_div hq0]; exact horder
  have hmono := lift_mono X (R := 1) zero_lt_one
  apply abs_le.mpr
  constructor
  · by_cases hsmall : w ≤ ε
    · have hf := hmono (show a ≤ a + w by linarith [hw.1]); dsimp [ε] at *; linarith
    have hp := plateau X hm hB hε hε1 hpow hM (a := a) (w := w - ε)
      (Y := -(lift X 1 (a + w) - lift X 1 a - w) - ε)
      (by constructor <;> linarith [hw.2]) (by
        intro x hx
        have hl := hmono hx.1
        have hr := hmono (show x + (w - ε) ≤ a + w by linarith [hx.2])
        linarith [neg_le_abs (lift X 1 (x + (w - ε)) - lift X 1 x - (w - ε))])
    dsimp [ε] at hp; linarith
  · have hp := plateau X hm hB hε hε1 hpow hM (a := a - ε) (w := w + ε)
      (Y := lift X 1 (a + w) - lift X 1 a - w - ε)
      (by constructor <;> linarith [hw.1, hw.2]) (by
        intro x hx
        have hl := hmono (show x ≤ a by linarith [hx.2])
        have hr := hmono (show a + w ≤ x + (w + ε) by linarith [hx.1])
        linarith [le_abs_self (lift X 1 (x + (w + ε)) - lift X 1 x - (w + ε))])
    dsimp [ε] at hp; linarith

open RiemannResearch.Analysis.ActualZeroOrdinate Zeta23

/-- Arc ending at b turns, with normalized length w, including every copy. -/
def arcFraction (T u b w : ℝ) : ℝ :=
  (∑ i : Copies T, if Int.fract (b - u * copyOrdinate T i / (2 * Real.pi)) < w
    then (1 : ℝ) else 0) / (Ncount 0 T : ℝ)

/-- The printed rate from a Tsang-size long-period moment at logarithmic order.
All arc origins and widths share the same moment bound. -/
theorem actual_arc_bound {T u q C : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) {m n : ℕ} (hm : 0 < m)
    (hn : q ≤ (2 : ℝ) ^ (n + 1))
    (hM : WindowMoment (fun i : Copies T => u * copyOrdinate T i / (2 * Real.pi)) m (n + 1)
      (C * Real.log (2 + q) / q)) (b : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    |arcFraction T u b w - w| ≤ (1 + 2 * C * Real.log (2 + q)) / q := by
  let X := fun i : Copies T => u * copyOrdinate T i / (2 * Real.pi)
  have h := arc_error_le_of_windowMoment X hm hq
    (show 0 ≤ C * Real.log (2 + q) / q from div_nonneg
      (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)) hn hM (b - w) hw
  rw [unit_increment_eq_fraction X _ hw, sub_add_cancel, card_copies] at h
  apply h.trans_eq
  ring

/-- Expected count parameter for a half turn, in the scale of log T. -/
def halfTurnLoad (T u : ℝ) := (Real.pi / |u|) * Real.log T

/-- The discrepancy converges to zero even for a moving endpoint and length. -/
theorem moving_arc_error_tendsto {u b w : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hq : Tendsto (fun T => halfTurnLoad T (u T)) atTop atTop)
    (hw : ∀ᶠ T in atTop, w T ∈ Icc 0 1)
    (hmom : ∀ᶠ T in atTop, ∃ m n : ℕ, 0 < m ∧ halfTurnLoad T (u T) ≤ (2 : ℝ) ^ (n + 1) ∧
      WindowMoment (fun i : Copies T => u T * copyOrdinate T i / (2 * Real.pi)) m (n + 1)
        (C * Real.log (2 + halfTurnLoad T (u T)) / halfTurnLoad T (u T))) :
    Tendsto (fun T => arcFraction T (u T) (b T) (w T) - w T) atTop (𝓝 0) := by
  let q := fun T => halfTurnLoad T (u T)
  have hlin : Tendsto (fun T => Real.log (q T) / q T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hq
  have hconst : Tendsto (fun T => (1 + 2 * C * Real.log 2) / q T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  apply squeeze_zero_norm' _ (show Tendsto
    (fun T => (1 + 2 * C * Real.log 2) / q T + (2 * C) * (Real.log (q T) / q T)) atTop (𝓝 0) by
      simpa using hconst.add (hlin.const_mul (2 * C)))
  filter_upwards [hq.eventually_ge_atTop 2, hw, hmom] with T hqT hwT hm
  obtain ⟨m, n, hm, hn, hM⟩ := hm
  have hq2 : 2 ≤ q T := hqT
  have hp : 0 < q T := by linarith
  have hl : Real.log (2 + q T) ≤ Real.log 2 + Real.log (q T) := by
    rw [← Real.log_mul (by norm_num) hp.ne']
    apply Real.log_le_log (by positivity); linarith
  rw [Real.norm_eq_abs]
  apply (actual_arc_bound hq2 hC hm hn hM (b T) hwT).trans
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * C by positivity)]

/-- Uniform square-root-log arc estimate with its slope constant. -/
theorem sqrtLog_arc_bound {T u B C : ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (hu : Real.pi ≤ |u|) (hb : |u| ≤ B * Real.sqrt (Real.log T))
    (hq : 2 ≤ halfTurnLoad T u) {m n : ℕ} (hm : 0 < m)
    (hn : halfTurnLoad T u ≤ (2 : ℝ) ^ (n + 1))
    (hM : WindowMoment (fun i : Copies T => u * copyOrdinate T i / (2 * Real.pi)) m (n + 1)
      (C * Real.log (2 + halfTurnLoad T u) / halfTurnLoad T u)) (b : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    |arcFraction T u b w - w| ≤
      B * (1 + 2 * C * Real.log (2 + Real.log T)) / (Real.pi * Real.sqrt (Real.log T)) := by
  let q := halfTurnLoad T u
  let L := Real.log T
  have hv : 0 < |u| := Real.pi_pos.trans_le hu
  have hL : 0 < L := Real.log_pos hT
  have hS := Real.sqrt_pos.mpr hL
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hqL : q ≤ L := by
    dsimp only [q, halfTurnLoad]
    exact mul_le_of_le_one_left hL.le ((div_le_one hv).mpr hu)
  have hlow : Real.pi * Real.sqrt L ≤ B * q := by
    dsimp only [q, halfTurnLoad]
    rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hv]
    have h := mul_le_mul_of_nonneg_left hb (mul_pos Real.pi_pos hS).le
    nlinarith only [h, congrArg (fun z : ℝ => (Real.pi * B) * z) (Real.sq_sqrt hL.le)]
  apply (actual_arc_bound hq hC hm hn hM b hw).trans
  let A := 1 + 2 * C * Real.log (2 + L)
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.log_nonneg (show 1 ≤ 2 + L by linarith)]
  have hle : 1 + 2 * C * Real.log (2 + q) ≤ A := by
    unfold A
    gcongr
  apply (div_le_div_of_nonneg_right hle hq0.le).trans
  apply (div_le_div_iff₀ hq0 (mul_pos Real.pi_pos hS)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlow hA]

/-- One period long enough for the entire actual sample, with space for the
enlarged windows at both ends. Coordinates are in turns. -/
def physicalPeriod (T u : ℝ) : ℕ := ⌈|u| * T / (2 * Real.pi)⌉₊ + 5

def physicalStart (T u : ℝ) : ℝ := min 0 (u * T / (2 * Real.pi)) - 3

/-- Use one even moment, with order growing logarithmically with q. -/
def momentOrder (q : ℝ) : ℕ := 2 * ⌈Real.log (2 + q)⌉₊ + 2

private theorem enough_order {q : ℝ} (hq : 2 ≤ q) : q ≤ (2 : ℝ) ^ momentOrder q := by
  have hq0 : 0 < 2 + q := by linarith
  have hk := Nat.le_ceil (Real.log (2 + q))
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : Real.log (2 + q) ≤ (momentOrder q : ℝ) * Real.log 2 := by
    unfold momentOrder
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌈Real.log (2 + q)⌉₊)
      (sub_nonneg.mpr h2)]
  have he := Real.exp_le_exp.mpr hn
  rw [Real.exp_log hq0, ← Real.log_pow, Real.exp_log (by positivity)] at he
  linarith

/-- Unnormalized deviation of the actual count in one physical interval,
written in turns. The test is x < u γ /(2π) ≤ x+w, with both signs of u.
The centering uses the empirical number of labels per turn of the long period. -/
def physicalCountError (T u w x : ℝ) : ℝ :=
  (∑ i : Copies T, if x < u * copyOrdinate T i / (2 * Real.pi) ∧
      u * copyOrdinate T i / (2 * Real.pi) ≤ x + w then (1 : ℝ) else 0) -
    (Ncount 0 T : ℝ) / physicalPeriod T u * w

/-- A single ordinary translated-count moment on the physical height range.
Change of variables from height to turns cancels in the period average. -/
def PhysicalCountMoment (T u C : ℝ) : Prop :=
  let q := halfTurnLoad T u
  let m := physicalPeriod T u
  let a := physicalStart T u
  ∀ w ∈ Icc (0 : ℝ) (3 / 2),
    let f := fun x => |physicalCountError T u w x| ^ momentOrder q
    IntervalIntegrable f volume a (a + m) ∧
      (∫ x in a..(a + m), f x) ≤ (m : ℝ) * (C * Real.log (2 + q)) ^ momentOrder q

/-- Tsang's translated-count estimate in the empirical centering above is
the sole external input. The period, even moment order, both endpoints,
sample normalization, and constant are uniform in frequency and arc. -/
theorem actual_arc_bound_of_physicalCountMoment {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → PhysicalCountMoment T u C →
      ∀ b : ℝ, ∀ w ∈ Icc (0 : ℝ) 1,
        |arcFraction T u b w - w| ≤
          (1 + 2 * D * Real.log (2 + halfTurnLoad T u)) / halfTurnLoad T u := by
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  refine ⟨C/c, div_nonneg hC hc.le, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (12 : ℝ)] with T hcT hT
  intro u hu hq hM b w hw
  let X := fun i : Copies T => u * copyOrdinate T i / (2 * Real.pi)
  let q := halfTurnLoad T u
  let m := physicalPeriod T u
  let a := physicalStart T u
  let N := (Ncount 0 T : ℝ)
  let p := momentOrder q
  let L := Real.log T
  have hT0 : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hu0 : 0 < |u| := Real.pi_pos.trans_le hu
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hN : 0 < N := lt_of_lt_of_le (mul_pos (mul_pos hc hT0) hL) hcT
  have hm : 0 < m := by dsimp [m,physicalPeriod]; omega
  have hm0 : 0 < (m : ℝ) := by positivity
  let v := |u| * T / (2 * Real.pi)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hmle : (m : ℝ) ≤ v + 6 := by
    have hh := Nat.ceil_lt_add_one hv
    change ((⌈v⌉₊ + 5 : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  have hqL : q ≤ L := mul_le_of_le_one_left hL.le ((div_le_one hu0).mpr hu)
  have hvq : v*q = T*L/2 := by
    dsimp [v,q,halfTurnLoad,L]
    field_simp [hu0.ne',Real.pi_ne_zero]
    <;> ring
  have hratio : (m : ℝ) / N ≤ 1 / (c*q) := by
    apply (div_le_div_iff₀ hN (mul_pos hc hq0)).mpr
    have hb := mul_le_mul_of_nonneg_right hmle hq0.le
    rw [add_mul,hvq] at hb
    have hmq : (m : ℝ)*q ≤ T*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hL.le]
    nlinarith only [mul_le_mul_of_nonneg_left hmq hc.le,hcT]
  have hX (i : Copies T) : a + 2 < X i ∧ X i < a + m := by
    have hg := (mem_cutoff.mp i.1.property).2
    have hlow : min 0 (u*T/(2*Real.pi)) ≤ X i := by
      rcases le_total 0 u with h|h
      · exact (min_le_left _ _).trans (div_nonneg (mul_nonneg h hg.1.le) (by positivity))
      · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hg.2 h) (by positivity))
    have hhigh : X i ≤ max 0 (u*T/(2*Real.pi)) := by
      rcases le_total 0 u with h|h
      · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 h) (by positivity)).trans
          (le_max_right _ _)
      · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hg.1.le)
          (by positivity)).trans (le_max_left _ _)
    have hwidth : max 0 (u*T/(2*Real.pi)) - min 0 (u*T/(2*Real.pi)) = v := by
      rw [max_sub_min_eq_abs,sub_zero,abs_div,abs_mul,
        abs_of_pos hT0,abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    have hmv : v + 5 ≤ (m : ℝ) := by
      change v + 5 ≤ ((⌈v⌉₊ + 5 : ℕ) : ℝ)
      push_cast
      linarith only [Nat.le_ceil v]
    dsimp only [a,physicalStart]
    constructor <;> linarith
  have hfold : WindowMoment X m p ((C/c) * Real.log (2+q) / q) := by
    apply windowMoment_of_ordinary X hm hX
    intro s hs
    obtain ⟨hi, hI⟩ := hM s hs
    let k := (m : ℝ)/N
    have hk : 0 < k := div_pos hm0 hN
    have he (x : ℝ) : |ordinaryWindowError X m s x| ^ p =
        k^p * |physicalCountError T u s x|^p := by
      rw [← mul_pow,← abs_of_pos hk,← abs_mul]
      congr 2
      dsimp only [ordinaryWindowError,X,k,physicalCountError,m,N]
      rw [card_copies]
      field_simp [show (Ncount 0 T : ℝ) ≠ 0 from hN.ne',
        show (physicalPeriod T u : ℝ) ≠ 0 from hm0.ne']
      <;> ring
    simp_rw [he]
    refine ⟨hi.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hI (pow_nonneg hk.le p)).trans
    have hl : 0 ≤ Real.log (2+q) := Real.log_nonneg (by linarith)
    have hB : k * (C * Real.log (2+q)) ≤ (C/c) * Real.log (2+q) / q :=
      (mul_le_mul_of_nonneg_right hratio (mul_nonneg hC hl)).trans_eq (by ring)
    have hp := pow_le_pow_left₀ (mul_nonneg hk.le (mul_nonneg hC hl)) hB p
    rw [mul_pow] at hp
    change k^p * (m * (C * Real.log (2+q))^p) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hp hm0.le]
  exact actual_arc_bound hq (div_nonneg hC hc.le) (n := 2 * ⌈Real.log (2+q)⌉₊ + 1)
    hm (enough_order hq) hfold b hw

end RiemannResearch.Analysis.MovingOrdinateArc
