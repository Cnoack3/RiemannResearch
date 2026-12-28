import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.TwinWireInteraction
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Shorter simultaneous cutoffs for zeta samples

Based on sections 4 and 5 of Growing Stationary Recovery.
The constants and thresholds are common to all lags, and to the stationary
measurement and the log-normalized square–cube measurement.
-/
noncomputable section
open Filter Finset Zeta23 ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.SharpStationary
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer StationaryTwinAnchors GrowingStationary

def L (X : ℕ) := Real.log (X : ℝ)
def scale (X : ℕ) := (X : ℝ) / L X

theorem log_one {X : ℕ} (hx : 3 ≤ X) : 1 ≤ L X := by
  have hx' : (3 : ℝ) ≤ X := by exact_mod_cast hx
  unfold L
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

theorem scale_pos {X : ℕ} (hx : 3 ≤ X) : 0 < scale X :=
  div_pos (by exact_mod_cast (show 0 < X by omega)) (lt_of_lt_of_le zero_lt_one (log_one hx))

theorem scale_mul {X : ℕ} (hx : 3 ≤ X) : scale X * L X = X :=
  div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (log_one hx)))

theorem scale_mono {X Y : ℕ} (hx : 3 ≤ X) (hy : X ≤ Y) : scale X ≤ scale Y := by
  have h := log_one hx
  have h' := log_one (hx.trans hy)
  have ha : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hb : (X : ℝ) ≤ Y := by exact_mod_cast hy
  have hd := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hb) ha)
  rw [Real.log_div (ha.trans_le hb).ne' ha.ne'] at hd
  change L Y - L X ≤ (Y : ℝ) / X - 1 at hd
  have he := mul_le_mul_of_nonneg_right hd ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at he
  unfold scale
  rw [div_le_div_iff₀ (by linarith : 0 < L X) (by linarith : 0 < L Y)]
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

theorem scale_one {X : ℕ} (hx : 3 ≤ X) : 1 ≤ scale X := by
  have hl := log_one hx
  exact (one_le_div (by linarith : 0 < L X)).mpr (Real.log_le_self (Nat.cast_nonneg _))

theorem prime_card {X : ℕ} (hx : 3 ≤ X) (A : Finset ℕ)
    (ha : ∀ n ∈ A, X < n ∧ n ≤ 4 * X ∧ n.Prime) :
    (A.card : ℝ) ≤ 4 * (Real.log 4 + 4) * scale X := by
  have ht := log_one hx
  have hx' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  apply le_of_mul_le_mul_right _ (show 0 < L X by linarith)
  calc
    _ = ∑ _n ∈ A, L X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, Λ n := by
      refine sum_le_sum fun n hn => ?_
      rw [vonMangoldt_apply_prime (ha n hn).2.2]
      exact Real.log_le_log hx' (by exact_mod_cast (ha n hn).1.le)
    _ ≤ Chebyshev.psi (4 * X : ℕ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      exact mem_Ioc.mpr ⟨(Nat.zero_le X).trans_lt (ha n hn).1, (ha n hn).2.1⟩
    _ ≤ _ := by
      have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (4 * X))
      rw [mul_assoc _ (scale X), scale_mul hx]
      push_cast at h ⊢
      linarith

def P : ℝ := 4 * (Real.log 4 + 4)

theorem P_pos : 0 < P := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  unfold P
  positivity

theorem starts_card {X : ℕ} (hx : 3 ≤ X) : ((starts X).card : ℝ) ≤ P * scale X := by
  apply prime_card hx
  intro n hn
  obtain ⟨ha, hp⟩ := mem_filter.mp hn
  have hb := mem_Ioc.mp ha
  exact ⟨hb.1, by omega, hp⟩

theorem row_card {X : ℕ} (hx : 3 ≤ X) : ((row X).card : ℝ) ≤ P * scale X := by
  let f := fun n : ℕ => n + 2
  have hi : Function.Injective f := fun _ _ he => Nat.add_right_cancel he
  rw [← card_image_of_injective _ hi]
  apply prime_card hx
  intro n hn
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
  obtain ⟨ha, hp⟩ := mem_filter.mp hm
  have hb := mem_Ioc.mp ha
  dsimp [f]
  exact ⟨by omega, by omega, hp⟩

def paired (X : ℕ) (h T : ℝ) : ℂ :=
  SquareCubeMass.sample X (countGate X) h T

theorem paired_diagonal {X : ℕ} (hx : 3 ≤ X) (h : ℝ) :
    SquareCubeMass.spectrum X (countGate X) h = modes X h := by
  rw [countGate_spectrum hx, modes]
  congr 1
  ext n
  simp [SquareCubeMass.twinsIn, row, starts]
  tauto

theorem gate_size {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ block X) (m : ℕ) :
    ‖countGate X (n ^ 3) (m ^ 2)‖ ≤ 1 / L X := by
  have hl := log_one hx
  have hx' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h : L X ≤ Real.log n := Real.log_le_log hx' (by exact_mod_cast (mem_Ioc.mp hn).1.le)
  have hp : 0 < Real.log n := by linarith
  have hh : Real.log ((n ^ 3 : ℕ) : ℝ) / 3 = Real.log n := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [countGate, hh, max_eq_right (hl.trans h), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right ?_ hp.le).trans
    (one_div_le_one_div_of_le (by linarith) h)
  unfold SquareCubeMass.gate
  split <;> simp

def Close (X : ℕ) (T B : ℝ) : Prop := ∀ h : ℝ,
  ‖measured X h T - modes X h‖ ≤ B ∧ ‖paired X h T - modes X h‖ ≤ B

def Correct (X : ℕ) (T : ℝ) : Prop :=
  round (measured X 0 T).re = (TwinDelta.delta X : ℤ) ∧
  round (paired X 0 T).re = (TwinDelta.delta X : ℤ)

theorem Close.correct {X : ℕ} {T B : ℝ} (he : Close X T B) (hb : B < 1 / 2) :
    Correct X T := by
  obtain ⟨ha, hc⟩ := he 0
  rw [modes_zero] at ha hc
  exact ⟨round_of_close (ha.trans_lt hb), round_of_close (hc.trans_lt hb)⟩

theorem Close.mono {X : ℕ} {T B D : ℝ} (he : Close X T B) (hb : B ≤ D) :
    Close X T D := fun h => ⟨(he h).1.trans hb, (he h).2.trans hb⟩

theorem uniform_quadratic (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X →
      Close X T (K * (X * scale X) * (Real.log (T + 3) + L X) / T) := by
  obtain ⟨K, hk, hr⟩ := uniform_rows rh
  have hp := P_pos
  refine ⟨P * K, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (9 : ℝ)] with T ht hT
  intro X hx h
  have hl := log_one hx
  have hl0 : 0 < L X := by linarith
  have ht0 : 0 < T := by linarith
  have ht1 := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
  have hx1 : 0 ≤ Real.log X := hl0.le
  constructor
  · calc
      _ ≤ _ := stationary_le hx h (ht.2 X hx)
      _ ≤ P * scale X * (K * X * (Real.log (T + 3) + Real.log X) / T) :=
        mul_le_mul_of_nonneg_right (row_card hx) (by positivity)
      _ = _ := by unfold L; ring
  · rw [paired, ← paired_diagonal hx h]
    have ha : (∑ n ∈ block X, Λ n) ≤ P * X := by
      refine (block_mangoldt_le X).trans ?_
      unfold P
      have hh := Real.log_pos (by norm_num : (1 : ℝ) < 4)
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    calc
      _ ≤ _ := mixed_error_le (w := countGate X) h (show 0 ≤ 1 / L X by positivity)
        (fun _ hn m _ _ => gate_size hx hn m) (ht.2 X hx) ht.1
      _ ≤ 1 / L X * (P * X) * (K * X * (Real.log (T + 3) + Real.log X) / T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
      _ = _ := by unfold scale L; ring

theorem budget_lt {X : ℕ} {q K T : ℝ} (hx : 3 ≤ X) (hq : 0 < q)
    (hqX : q ≤ X) (hk : 0 < K) (ht : 3 ≤ T)
    (hbig : (4 * K * (4 * K + 5)) * (q * X) ≤ T) :
    K * (q * scale X) * (Real.log (T + 3) + L X) / T < 1 / 2 := by
  have hl := log_one hx
  have hx0 := hq.trans_le hqX
  have ht0 : 0 < T := by linarith
  have hq' := scale_pos hx
  let a := 4 * K * (X : ℝ)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have he := Real.log_le_sub_one_of_pos (div_pos ht0 ha)
  rw [Real.log_div ht0.ne' ha.ne'] at he
  have ha' : Real.log a ≤ 4 * K + 2 * L X := by
    dsimp [a, L]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_le_self (by positivity : 0 ≤ 4 * K)]
  have hb := Real.log_le_log (show 0 < T + 3 by positivity) (show T + 3 ≤ 2 * T by linarith)
  rw [Real.log_mul (by norm_num) ht0.ne'] at hb
  have hlog : Real.log (T + 3) + L X < (4 * K + 5) * L X + T / a := by
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2), mul_nonneg hk.le (sub_nonneg.mpr hl)]
  have haux : K * (q * scale X) ≤ a / 4 := by
    have hle : scale X ≤ X :=
      (le_mul_of_one_le_right hq'.le hl).trans_eq (scale_mul hx)
    dsimp [a]
    rw [show 4 * K * (X : ℝ)^2 / 4 = K * (X * (X : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hqX hle hq'.le hx0.le) hk.le
  have hj : K * (q * scale X) * (T / a) ≤ T / 4 := by
    refine (mul_le_mul_of_nonneg_right haux (by positivity : 0 ≤ T / a)).trans ?_
    exact le_of_eq (by field_simp)
  have hi : K * (q * scale X) * ((4 * K + 5) * L X) ≤ T / 4 := by
    calc
      _ = 4 * K * (4 * K + 5) * (q * (scale X * L X)) / 4 := by ring
      _ ≤ _ := by rw [scale_mul hx]; linarith only [hbig]
  rw [div_lt_iff₀ ht0]
  refine (mul_lt_mul_of_pos_left hlog (by positivity : 0 < K * (q * scale X))).trans_le ?_
  rw [mul_add]
  linarith only [hi, hj]

theorem quadratic_round (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y X : ℕ, 3 ≤ X → X ≤ Y → ∀ T : ℝ,
      C * (Y : ℝ)^2 ≤ T → Correct X T := by
  obtain ⟨K, hk, hr⟩ := uniform_quadratic rh
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hr
  let C := max (max 3 T₀) (4 * K * (4 * K + 5))
  have hc : 3 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc0 : 0 < C := by linarith
  refine ⟨C, hc0, ?_⟩
  intro Y X hx hxy T ht
  have hx' : (3 : ℝ) ≤ X := by exact_mod_cast hx
  have hy : (X : ℝ) ≤ Y := by exact_mod_cast hxy
  have hct := (le_mul_of_one_le_right hc0.le (by nlinarith : (1 : ℝ) ≤ (Y : ℝ)^2)).trans ht
  have ht0 : T₀ ≤ T := (le_trans (le_max_right _ _) (le_max_left _ _ : max 3 T₀ ≤ C)).trans hct
  refine (h₀ T ht0 X hx).correct ?_
  apply budget_lt hx (by linarith) le_rfl hk (hc.trans hct)
  rw [← sq]
  exact (mul_le_mul (le_max_right _ _ : 4 * K * (4 * K + 5) ≤ C)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2) (sq_nonneg _) hc0.le).trans ht

/-- On the selection scale the shortest frequency already oscillates on
the averaging interval by at least a logarithmic factor. -/
theorem big_scale : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (scale X)^2 ≤ U →
    10 ≤ U ∧ (X : ℝ) ≤ U ∧ 2 * (X : ℝ) * Real.log U ≤ U := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (10:ℕ), ht.eventually (eventually_ge_atTop 2048)]
    with X hx hl
  change 2048 ≤ L X at hl
  have hx0 : (10:ℝ) ≤ X := by exact_mod_cast hx
  have hx1 : (0:ℝ) < X := by linarith
  have hl0 : 0 < L X := by linarith
  have hs := scale_mul (show 3 ≤ X by omega)
  let t := Real.sqrt (Real.sqrt (X : ℝ))
  have he : t^4 = (X : ℝ) := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul,
      show t^2 = Real.sqrt (X : ℝ) from Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hx1.le]
  have hlog := congrArg Real.log he
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hu : L X ≤ 4 * t := by
    unfold L
    linarith [Real.log_le_self (show 0 ≤ t from Real.sqrt_nonneg _)]
  have h8 : 8 * L X ^ 3 ≤ X := by
    have hf := pow_le_pow_left₀ hl0.le hu 4
    have hm := mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 3)
    linarith only [hf, hm, he]
  have hbig : 8 * (X:ℝ) * L X ≤ (scale X)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl0 2)
    rw [← mul_pow, hs]
    linarith only [mul_le_mul_of_nonneg_left h8 hx1.le]
  intro U hU
  have hxu : (X:ℝ) ≤ U := by nlinarith [hbig.trans hU]
  have hU0 := hx1.trans_le hxu
  refine ⟨hx0.trans hxu, hxu, ?_⟩
  have h := Real.log_le_self (by positivity : 0 ≤ U / (X:ℝ)^2)
  rw [Real.log_div hU0.ne' (by positivity), Real.log_pow] at h
  push_cast at h
  have h' : Real.log U - 2 * L X ≤ U / (X:ℝ)^2 := h
  rw [le_div_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_right _ hx1
  linarith only [h', mul_le_mul_of_nonneg_right (hbig.trans hU) hx1.le,
    mul_le_mul_of_nonneg_right hx0 hU0.le, hU0]

section Moments
open TwinWireInteraction

theorem five_labels {X : ℕ} (hx : 5 ≤ X) {T : ℝ} (hc : Correct X T)
    {D : Finset ℕ} (hu : upperTests X D) (hd : D.card = 5) :
    (0 < round (measured X 0 T).re ↔ 2 ≤ (D.filter fun a => ¬a ∣ B X a).card) ∧
    (0 < round (paired X 0 T).re ↔ 2 ≤ (D.filter fun a => ¬a ∣ B X a).card) := by
  have hx3 : 3 ≤ X := by omega
  have hn : (2 : ℕ) ≠ 3 := by decide
  have hh : 0 < TwinDelta.delta X ↔ 2 ≤ (D.filter fun a => ¬a ∣ B X a).card :=
    (SquareCubeMass.full_pos hx3).symm.trans
      ((strict_full hx3 hn).symm.trans (five_iff hx hn hu hd))
  rw [hc.1, hc.2]
  constructor <;> exact_mod_cast hh

theorem departure {X : ℕ} (hx : 5 ≤ X) {T : ℝ}
    (hc : Correct X T) (hp : Correct (X - 1) T) :
    (round (measured X 0 T).re < round (measured (X - 1) 0 T).re ↔
      X % 3 = 2 ∧ B X 3 < B (X - 1) 3) ∧
    (round (paired X 0 T).re < round (paired (X - 1) 0 T).re ↔ step3 X = 2) := by
  have he := TwinDelta.down_eq (show 3 < X by omega)
  unfold TwinDelta.down TwinDelta.bit at he
  have hi : TwinDelta.delta X < TwinDelta.delta (X - 1) ↔ X.Prime ∧ (X + 2).Prime := by
    split at he
    · exact iff_of_true (by omega) (by assumption)
    · exact iff_of_false (by omega) (by assumption)
  rw [hc.1, hp.1, hc.2, hp.2, raw_drop_iff hx, departure_iff hx]
  constructor <;> exact_mod_cast hi
end Moments

/-- info: 'RiemannResearch.Analysis.SharpStationary.five_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_labels

/-- info: 'RiemannResearch.Analysis.SharpStationary.departure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms departure

end RiemannResearch.Analysis.SharpStationary
