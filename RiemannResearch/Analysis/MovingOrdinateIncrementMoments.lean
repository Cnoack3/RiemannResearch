import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.MovingOrdinateArc
import RiemannResearch.Analysis.DyadicIntegralBound
import RiemannResearch.Analysis.HigherPowerErrorTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Dyadic argument moments at the moving arc order

The dyadic input is the upper-bound consequence of Tsang, Theorem 4,
Acta Arith. 46 (1986), https://doi.org/10.4064/aa-46-4-369-395.
The argument is represented by the exact gamma-centered count discrepancy.
Dyadic accumulation and two doublings cover every physical width in the arc theorem.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology
namespace RiemannResearch.Analysis.MovingOrdinateArc
open ActualZeroDiscrepancy RiemannResearch.HighMomentTransfer

/-- The coarse dyadic upper consequence needed at the arc order. Both constants
precede the height, moment order and shift. -/
def DyadicArgumentMomentUpper : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ d : ℝ, 0 < d → d < 1 →
    evenMoment (fun t => discrepancy (t + d) - discrepancy t) k Y (2 * Y) ≤
      Y * (A * ((k : ℝ) + Real.log (2 + d * Real.log Y))) ^ (2 * k)

/-- Tsang's exact asymptotic in the repository's discrepancy convention
implies the dyadic upper bound, uniformly even when the variance logarithm
is smaller than one. -/
theorem dyadicArgumentMomentUpper_of_tsang (ht : TsangHighMomentAsymptotic discrepancy) :
    DyadicArgumentMomentUpper := by
  obtain ⟨C, hC, T₀, h₀, ht⟩ := ht
  refine ⟨3 * (1 + C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with Y hY
  intro k hk d hd hd1
  let l := Real.log (2 + d * Real.log Y)
  let U := (1 + C) * ((k : ℝ) + l)
  have hY0 : 0 ≤ Y := by linarith
  have hl : 0 ≤ l := Real.log_nonneg (by
    have h := mul_nonneg hd.le (Real.log_nonneg (by linarith : 1 ≤ Y))
    linarith only [h])
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hck : C * (k : ℝ) ≤ U := by dsimp [U]; nlinarith only [mul_nonneg hC.le hl, hl, hk']
  have hkU : (k : ℝ) ≤ U := by
    dsimp [U]; nlinarith only [mul_nonneg hC.le (Nat.cast_nonneg k), mul_nonneg hC.le hl, hl]
  have hlU : l ≤ U := by
    dsimp [U]; nlinarith only [mul_nonneg hC.le (Nat.cast_nonneg k), mul_nonneg hC.le hl, hk']
  have hU := hk'.trans hkU
  have hfac : ((2 * k).factorial : ℝ) ≤ (k.factorial : ℝ) * (2 * (k : ℝ)) ^ k := by
    have H := Nat.mul_le_mul_left k.factorial (Nat.ascFactorial_le_pow_add k k)
    rw [Nat.factorial_mul_ascFactorial, ← two_mul] at H
    exact_mod_cast H
  have hfac0 : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  let c := ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * Real.pi ^ (2 * k) * (k.factorial : ℝ))
  have hmain : c ≤ (k : ℝ) ^ k := by
    apply (div_le_iff₀ (show 0 < (2 : ℝ) ^ k * Real.pi ^ (2 * k) * (k.factorial : ℝ)
        by positivity)).mpr
    apply hfac.trans
    rw [mul_pow]
    have hπ := one_le_pow₀ (n := 2 * k) (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    nlinarith only [mul_le_mul_of_nonneg_right hπ
      (show 0 ≤ (k : ℝ) ^ k * 2 ^ k * (k.factorial : ℝ) by positivity)]
  have hkp := pow_le_pow_left₀ (Nat.cast_nonneg _) hkU k
  have hlp := pow_le_pow_left₀ hl hlU k
  have hcp := pow_le_pow_left₀ (mul_nonneg hC.le (Nat.cast_nonneg k)) hck k
  have hlr : l ^ ((k : ℝ) - 1 / 2) ≤ U ^ k := by
    calc
      _ ≤ U ^ ((k : ℝ) - 1 / 2) := Real.rpow_le_rpow hl hlU (by linarith)
      _ ≤ U ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ = _ := Real.rpow_natCast _ _
  have HD := (abs_le.mp (ht Y hY k hk d hd hd1)).2
  change evenMoment _ k Y (2 * Y) - c * Y * l ^ k ≤
    Y * (C * (k : ℝ)) ^ k * ((k : ℝ) ^ k + l ^ ((k : ℝ) - 1 / 2)) at HD
  let P := U ^ k
  have hP : 0 ≤ P := pow_nonneg (zero_le_one.trans hU) _
  have hmain' := mul_le_mul (hmain.trans hkp) hlp (pow_nonneg hl _) hP
  have h₁ := mul_le_mul hcp hkp (pow_nonneg (Nat.cast_nonneg k) _) hP
  have h₂ := mul_le_mul hcp hlr (Real.rpow_nonneg hl _) hP
  have hthree : (3 : ℝ) ≤ 3 ^ (2 * k) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ 2 * k)
  change _ ≤ Y * (3 * (1 + C) * ((k : ℝ) + l)) ^ (2 * k)
  rw [show 3 * (1 + C) * ((k : ℝ) + l) = 3 * U by dsimp [U]; ring, mul_pow,
    show U ^ (2 * k) = U ^ k * U ^ k by rw [two_mul, pow_add] ]
  nlinarith only [HD, mul_le_mul_of_nonneg_left hmain' hY0,
    mul_le_mul_of_nonneg_left h₁ hY0, mul_le_mul_of_nonneg_left h₂ hY0,
    mul_le_mul_of_nonneg_right hthree (mul_nonneg hY0 (mul_nonneg hP hP))]

/-- Integrating the derivative of t(log T - log t)^(n+1) retains the
lower-endpoint term. This truncated logarithmic moment is the smooth drift budget. -/
theorem log_drift_moment_succ {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    (∫ t in (1 : ℝ)..T, (Real.log T - Real.log t) ^ (n + 1)) =
      ((n : ℝ) + 1) * (∫ t in (1 : ℝ)..T, (Real.log T - Real.log t) ^ n)
        - (Real.log T) ^ (n + 1) := by
  let g := fun t : ℝ => Real.log T - Real.log t
  have hc : ContinuousOn g (uIcc 1 T) := by
    apply continuousOn_const.sub
    apply Real.continuousOn_log.mono
    rw [uIcc_of_le hT]
    intro t ht
    exact (zero_lt_one.trans_le ht.1).ne'
  have hi (m : ℕ) : IntervalIntegrable (fun t => (g t) ^ m) volume 1 T :=
    (hc.pow m).intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ uIcc 1 T) :
      HasDerivAt (fun u : ℝ => u * (g u) ^ (n + 1))
        ((g t) ^ (n + 1) - ((n : ℝ) + 1) * (g t) ^ n) t := by
    rw [uIcc_of_le hT] at ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    have D := (hasDerivAt_id t).mul
      (((Real.hasDerivAt_log ht0).const_sub (Real.log T)).pow (n + 1))
    apply D.congr_deriv
    simp only [Pi.pow_apply, id_eq, one_mul, Nat.cast_succ, Nat.add_sub_cancel, g]
    field_simp [ht0] <;> ring
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hi (n + 1)).sub ((hi n).const_mul _))
  rw [intervalIntegral.integral_sub (hi (n + 1)) ((hi n).const_mul _),
    intervalIntegral.integral_const_mul] at E
  simp only [g, sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, Real.log_one,
    sub_zero, one_mul, zero_sub] at E
  linarith only [E]

theorem log_drift_moment_le_factorial {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    (∫ t in (1 : ℝ)..T, (Real.log T - Real.log t) ^ n) ≤ T * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [log_drift_moment_succ hT n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (n : ℝ) + 1 by positivity),
      pow_nonneg (Real.log_nonneg hT) (n + 1)]

/-- Accumulate the dyadic moments before choosing k. The compact initial
interval is controlled uniformly by the absolute discrepancy bound. -/
theorem argument_prefix_moment_of_dyadic (hs : DyadicArgumentMomentUpper) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ d : ℝ, 0 < d → d < 1 →
      evenMoment (fun t => discrepancy (t + d) - discrepancy t) k 0 X ≤
        X * (B * ((k : ℝ) + Real.log (2 + d * Real.log X))) ^ (2 * k) := by
  obtain ⟨A, hA, hblock⟩ := hs
  obtain ⟨Y₀, hY⟩ := eventually_atTop.mp hblock
  obtain ⟨c, hc, hpt⟩ := exists_abs_discrepancy_le_log
  let H := max 2 Y₀
  have hH : 2 ≤ H := le_max_left _ _
  have hH0 : 0 < H := by linarith
  let K := 2 * c * (1 + Real.log (2 * H + 5))
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (show 1 ≤ 2 * H + 5 by linarith)
    dsimp [K]; positivity
  let B := max 1 (max A (2 * K))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop H] with X hX
  intro k hk d hd hd1
  let f := fun t : ℝ => ‖discrepancy (t + d) - discrepancy t‖ ^ (2 * k)
  let W := fun x : ℝ => (B * ((k : ℝ) + Real.log (2 + d * Real.log x))) ^ (2 * k)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    discrepancy_increment_pow_intervalIntegrable d a b _
  have hL {x : ℝ} (hx : H ≤ x) : 0 ≤ Real.log (2 + d * Real.log x) :=
    Real.log_nonneg (by linarith only [mul_nonneg hd.le (Real.log_nonneg (by linarith : 1 ≤ x))])
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hW : MonotoneOn W (Ici H) := by
    intro x hx y hy hxy
    apply pow_le_pow_left₀ (mul_nonneg hB0 (add_nonneg (Nat.cast_nonneg _) (hL hx)))
    apply mul_le_mul_of_nonneg_left _ hB0
    apply add_le_add_right
    have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [show H ≤ x from hx])
    apply Real.log_le_log (show 0 < 2 + d * Real.log x by linarith only [mul_nonneg hd.le hxlog])
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (hH0.trans_le hx) hxy) hd.le) _
  let F := fun x : ℝ => ∫ t in (0 : ℝ)..x, f t
  have hmono : MonotoneOn F (Ici H) := by
    intro x hx y hy hxy
    exact intervalIntegral.integral_mono_interval le_rfl (hH0.le.trans hx) hxy
      (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (hi _ _)
  have hhead : F (2 * H) ≤ 1 * H * W H := by
    have hb (t : ℝ) (ht : t ∈ Icc 0 (2 * H)) : f t ≤ K ^ (2 * k) := by
      have hz (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2 * H + 1) :
          |discrepancy y| ≤ c * (1 + Real.log (2 * H + 5)) := (hpt y hy).trans <|
        mul_le_mul_of_nonneg_left (add_le_add_right
          (Real.log_le_log (by linarith) (by linarith : y + 4 ≤ 2 * H + 5)) _) hc.le
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      have h₁ := hz t ht.1 (by linarith [ht.2])
      have h₂ := hz (t + d) (by linarith [ht.1]) (by linarith [ht.2])
      exact (abs_sub _ _).trans (by dsimp [K]; linarith only [h₁, h₂])
    have hi' := intervalIntegral.integral_mono_on (show 0 ≤ 2 * H by positivity)
      (hi _ _) (intervalIntegrable_const (c := K ^ (2 * k))) hb
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi'
    have h2 : (2 : ℝ) ≤ 2 ^ (2 * k) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * k))
    have hBk : 2 * K ≤ B * ((k : ℝ) + Real.log (2 + d * Real.log H)) := by
      have hcon : 2 * K ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
      exact hcon.trans (le_mul_of_one_le_right hB0 (by linarith only [hk', hL le_rfl]))
    have hp := pow_le_pow_left₀ (show 0 ≤ 2 * K by positivity) hBk (2 * k)
    rw [mul_pow] at hp
    dsimp [F, W]
    nlinarith only [hi', mul_le_mul_of_nonneg_left hp hH0.le,
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hH0.le (pow_nonneg hK (2 * k)))]
  have hdya (Y : ℝ) (hy : H ≤ Y) : F (2 * Y) - F Y ≤ 1 * Y * W Y := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hi 0 Y) (hi Y (2 * Y))
    have harg := hY Y ((le_max_right _ _).trans hy) k hk d hd hd1
    have hA' : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hl := add_nonneg (Nat.cast_nonneg (α := ℝ) k) (hL hy)
    have hbudget := pow_le_pow_left₀ (mul_nonneg hA hl)
      (mul_le_mul_of_nonneg_right hA' hl) (2 * k)
    dsimp only [F, W]
    change (∫ t in Y..2 * Y, f t) ≤ _ at harg
    linarith only [hsum, harg, mul_le_mul_of_nonneg_left hbudget (hH0.le.trans hy)]
  simpa only [F, W, f, evenMoment, one_mul] using
    bound_of_dyadic_linear_weight F W hH0 zero_le_one le_rfl
    hmono hW (fun y hy => pow_nonneg
      (mul_nonneg hB0 (add_nonneg (Nat.cast_nonneg _) (hL hy))) _) hhead hdya X hX

private theorem double_increment_moment {s X : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X)
    (k : ℕ) (hk : 1 ≤ k) :
    evenMoment (fun t => discrepancy (t + 2 * s) - discrepancy t) k 0 X ≤
      2 ^ (2 * k) * evenMoment (fun t => discrepancy (t + s) - discrepancy t) k 0 (X + s) := by
  let f := fun t : ℝ => ‖discrepancy (t + s) - discrepancy t‖ ^ (2 * k)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    discrepancy_increment_pow_intervalIntegrable s a b _
  have his : IntervalIntegrable (fun t => f (t + s)) volume 0 X :=
    by simpa only [add_sub_cancel_right] using (hi (0 + s) (X + s)).comp_add_right s
  have hb (t : ℝ) : ‖discrepancy (t + 2 * s) - discrepancy t‖ ^ (2 * k) ≤
      (2 : ℝ) ^ (2 * k - 1) * (f (t + s) + f t) := by
    have ht : t + 2 * s = (t + s) + s := by ring
    rw [ht]
    apply (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub _ (discrepancy (t + s)) _) _).trans
    exact RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred (norm_nonneg _) (norm_nonneg _) _
      (by omega)
  have h := intervalIntegral.integral_mono_on hX
    (discrepancy_increment_pow_intervalIntegrable (2 * s) 0 X _) ((his.add (hi _ _)).const_mul _)
    (fun t _ => hb t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add his (hi _ _),
    intervalIntegral.integral_comp_add_right, zero_add] at h
  have hnn {μ : Measure ℝ} : ∀ᵐ t ∂μ, 0 ≤ f t :=
    Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) _)
  have h1 := intervalIntegral.integral_mono_interval (f := f) hs
    (by linarith : s ≤ X + s) le_rfl hnn (hi 0 (X + s))
  have h2 := intervalIntegral.integral_mono_interval (f := f) le_rfl hX
    (by linarith : X ≤ X + s) hnn (hi 0 (X + s))
  have he : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by rw [← pow_succ]; congr 1; omega
  change _ ≤ 2 ^ (2 * k) * (∫ t in (0 : ℝ)..(X + s), f t)
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq
    (by rw [← two_mul, ← mul_assoc, he]))

/-- The two doublings telescope exactly four subunit shifts. -/
theorem quarter_increment_moment {d T : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T)
    (k : ℕ) (hk : 1 ≤ k) :
    evenMoment (fun t => discrepancy (t + 4 * d) - discrepancy t) k 0 T ≤
      4 ^ (2 * k) * evenMoment (fun t => discrepancy (t + d) - discrepancy t) k 0 (T + 3 * d) := by
  have h₁ := double_increment_moment (s := 2 * d) (by positivity) hT k hk
  have h₂ := double_increment_moment hd (show 0 ≤ T + 2 * d by positivity) k hk
  rw [show 2 * (2 * d) = 4 * d by ring] at h₁
  rw [show T + 2 * d + d = T + 3 * d by ring] at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq
    (by rw [← mul_assoc, ← mul_pow]; norm_num))

theorem arc_order_control {q : ℝ} (hq : 2 ≤ q) :
    1 ≤ Real.log (2 + q) ∧ ((⌈Real.log (2 + q)⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 + q) ∧
      (momentOrder q : ℝ) ≤ 6 * Real.log (2 + q) := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (by norm_num; linarith : (2 : ℝ) ^ 2 ≤ 2 + q)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have h : 1 ≤ Real.log (2 + q) := by linarith [Real.log_two_gt_d9]
  have hc := Nat.ceil_lt_add_one (by linarith only [h] : 0 ≤ Real.log (2 + q))
  unfold momentOrder
  push_cast
  exact ⟨h, by linarith, by linarith⟩

/-- The actual discrepancy increment on the full prefix at every width up
to three half-turns, using a single constant before the height quantifier. -/
theorem prefix_increment_at_arc_order (hdya : DyadicArgumentMomentUpper) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → ∀ w ∈ Icc (0 : ℝ) (3 / 2),
      let s := w * (2 * Real.pi / |u|)
      let q := halfTurnLoad T u
      (∫ t in (0 : ℝ)..T, |discrepancy (t + s) - discrepancy t| ^ momentOrder q) ≤
        T * (J * Real.log (2 + q)) ^ momentOrder q := by
  obtain ⟨B, hB, hprefix⟩ := argument_prefix_moment_of_dyadic hdya
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hprefix
  refine ⟨40 * B, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (4 : ℝ)] with T hTX hT
  intro u hu hq w hw
  let H := 2 * Real.pi / |u|
  let d := w * H / 4
  let q := halfTurnLoad T u
  let b := Real.log (2 + q)
  let k := ⌈b⌉₊ + 1
  let X := T + 3 * d
  have hv := Real.pi_pos.trans_le hu
  have hH : 0 < H := by dsimp [H]; positivity
  have hH2 : H ≤ 2 := (div_le_iff₀ hv).mpr (by linarith)
  have hd : 0 ≤ d := by dsimp [d]; positivity [hw.1]
  have hdup : d ≤ 3 / 4 := by dsimp [d]; nlinarith only [mul_le_mul hw.2 hH2 hH.le (by norm_num)]
  have ht0 : 0 < T := by linarith
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hTX' : T ≤ X := by dsimp [X]; linarith
  have hXT : X ≤ 2 * T := by dsimp [X]; linarith
  have hn : momentOrder q = 2 * k := by dsimp [momentOrder, k, b]; omega
  have hk : 1 ≤ k := Nat.succ_pos _
  have hO := arc_order_control hq
  have hb : 1 ≤ b := hO.1
  have hkB : (k : ℝ) ≤ 3 * b := hO.2.1
  change (∫ t in (0 : ℝ)..T, |discrepancy (t + w * H) - discrepancy t| ^ momentOrder q) ≤ _
  by_cases hz : d = 0
  · have he : w * H = 0 := by dsimp [d] at hz; linarith
    rw [he, hn]
    simp only [add_zero, sub_self, abs_zero, zero_pow (by omega : 2 * k ≠ 0),
      intervalIntegral.integral_zero]
    positivity
  have hd0 := lt_of_le_of_ne hd (Ne.symm hz)
  have hqH : H * Real.log T = 2 * q := by dsimp [q, H, halfTurnLoad]; ring
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogX : Real.log X ≤ 2 * Real.log T := by
    have h := Real.log_le_log hX0
      (show X ≤ T * T by nlinarith only [hXT, hT, mul_nonneg ht0.le (sub_nonneg.mpr hT)])
    simpa only [Real.log_mul ht0.ne' ht0.ne', two_mul] using h
  have hsmall : d ≤ H / 2 := by
      dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_right hw.2 hH.le, hH.le]
  have hprod : d * Real.log X ≤ 2 * q := by
    have h₁ := mul_le_mul_of_nonneg_left hlogX hd
    have h₂ := mul_le_mul_of_nonneg_right hsmall hL
    linarith only [h₁, h₂, hqH]
  have hlog : Real.log (2 + d * Real.log X) ≤ 2 * b := by
    have hx := Real.log_nonneg (show 1 ≤ X by linarith)
    have hp : 0 < 2 + d * Real.log X := by linarith only [mul_nonneg hd hx]
    have hq' : 2 ≤ q := hq
    have hh := Real.log_le_log hp
      (show 2 + d * Real.log X ≤ (2 + q) * (2 + q) by nlinarith [sq_nonneg q])
    simpa only [Real.log_mul (by linarith : 2 + q ≠ 0) (by linarith : 2 + q ≠ 0), b, two_mul]
      using hh
  have hprefix' := hX₀ X (hTX.trans hTX') k hk d hd0 (by linarith)
  have hquarter := quarter_increment_moment hd ht0.le k hk
  have hroot : B * ((k : ℝ) + Real.log (2 + d * Real.log X)) ≤ 5 * B * b := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hkB hlog) (zero_le_one.trans hB)]
  have hbase : 0 ≤ B * ((k : ℝ) + Real.log (2 + d * Real.log X)) := by
    have hx := mul_nonneg hd (Real.log_nonneg (by linarith : 1 ≤ X))
    have hl := Real.log_nonneg (by linarith only [hx] : 1 ≤ 2 + d * Real.log X)
    positivity
  have hh := mul_le_mul hXT (pow_le_pow_left₀ hbase hroot (2 * k))
      (pow_nonneg hbase _) (by positivity)
  have hp : (2 : ℝ) ≤ 2 ^ (2 * k) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * k))
  rw [hn, show w * H = 4 * d by dsimp [d]; ring]
  change evenMoment (fun t => discrepancy (t + 4 * d) - discrepancy t) k 0 T ≤
      T * (40 * B * b) ^ (2 * k)
  calc
    _ ≤ 4 ^ (2 * k) * (X * (B * ((k : ℝ) + Real.log (2 + d * Real.log X))) ^ (2 * k)) :=
      hquarter.trans (mul_le_mul_of_nonneg_left hprefix' (by positivity))
    _ ≤ 4 ^ (2 * k) * (2 * T * (5 * B * b) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 4 ^ (2 * k) * (2 ^ (2 * k) * T * (5 * B * b) ^ (2 * k)) := by gcongr
    _ = _ := by rw [show 40 * B * b = 4 * (2 * (5 * B * b)) by ring]; simp only [mul_pow]; ring

end RiemannResearch.Analysis.MovingOrdinateArc
