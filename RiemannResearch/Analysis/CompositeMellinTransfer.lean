import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

/-!
# Mellin band transfer for the shifted composite score

The private research notebook, Notes 440, 458 and 493 (definitions and proof
strategy). All three arithmetic comparisons are separate hypotheses. The
estimates from the twisted progression theorem, truncation and the Chinese
remainder theorem have not been derived here from Dirichlet GRH.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def primes (m : ℕ) : ℝ := if m.Prime then 1 else 0

def wheel (X : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ z), p

def divisor (Y : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y), (ArithmeticFunction.moebius d : ℝ)

def model (W : ℕ) (Y : ℝ) (m : ℕ) : ℝ :=
  let V := (Nat.totient W : ℝ) / W
  let l := 1 / (V * Real.log m)
  if m.Coprime W then l + (1-l) * divisor Y m else 0

def small (X : ℕ) : ℝ := Real.log (Real.log X)
def zetaCut (X : ℕ) : ℝ := Real.exp (Real.log X / small X ^ 2)
def radius (X : ℕ) : ℝ := Real.exp (Real.log X / small X)
def original (X : ℕ) : ℝ := Real.sqrt X / radius X ^ 2
def alternate (X : ℕ) : ℝ := Real.exp (3 * Real.log X / 8)
def smallDivisor (X : ℕ) : ℝ :=
  Real.exp (Real.log X / (small X * Real.sqrt (Real.log (small X))))
def width (X : ℕ) (Y : ℝ) : ℝ := X / (Y^2 * smallDivisor X ^ 4)
def g (X : ℕ) (Y : ℝ) := model (wheel X (zetaCut X)) Y
def score (X : ℕ) (Y : ℝ) : ℕ → ℝ := primes - g X Y


theorem divisor_at_prime {m : ℕ} (hp : m.Prime) {Y : ℝ}
    (hy : 1 ≤ Y) (hm : Y < m) : divisor Y m = 1 := by
  have h : m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y) = {1} := by
    ext d
    rw [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hd⟩
      · exact h
      · subst d
        exact (hm.not_ge hd).elim
    · rintro rfl
      exact ⟨Or.inl rfl, by simpa using hy⟩
  unfold divisor
  rw [h]
  simp

theorem score_at_prime {m X : ℕ} (hp : m.Prime) {Y : ℝ}
    (hy : 1 ≤ Y) (hm : Y < m) (hc : m.Coprime (wheel X (zetaCut X))) :
    score X Y m = 0 := by
  simp only [score, Pi.sub_apply, primes, if_pos hp, g, model, if_pos hc,
    divisor_at_prime hp hy hm]
  ring

def band (T : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Icc (-T) T)
abbrev Space (T : ℝ) := Lp ℂ 2 (band T)
def phase (v t : ℝ) : ℂ := Complex.exp ((t : ℂ) * v * Complex.I)
theorem phase_mem (T v : ℝ) : MemLp (phase v) 2 (band T) := by
  apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
  have hc : Continuous (phase v) := by unfold phase; fun_prop
  have h : MemLp (phase v) ⊤ (volume.restrict (Set.Icc (-T) T)) :=
    memLp_top_of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      simp [phase, Complex.norm_exp])
  exact h.mono_exponent (by simp)
def wave (T v : ℝ) : Space T := (phase_mem T v).toLp (phase v)

def pair (X : ℕ) (T : ℝ) (f k : ℕ → ℝ) : Space T :=
  ∑ n ∈ Finset.Ioc X (2*X),
    ((Real.log X ^ 2 / X) * f n * k (n+2)) • wave T (Real.log ((n : ℝ) / X))

def density (X : ℕ) (S v : ℝ) : ℝ :=
  S * Real.exp v * Real.log X ^ 2 /
    ((Real.log X + v) * Real.log (X * Real.exp v + 2))
def transform (T : ℝ) (f : ℝ → ℝ) : Space T :=
  ∫ v in Set.Icc (0 : ℝ) (Real.log 2), f v • wave T v
def mainTerm (X : ℕ) (S T : ℝ) := transform T (density X S)
def limitTerm (S T : ℝ) := transform T (fun v => S * Real.exp v)
def H (X : ℕ) (Y T : ℝ) := pair X T (score X Y) (score X Y)
def twins (X : ℕ) (T : ℝ) := pair X T primes primes

theorem expansion (X : ℕ) (Y T : ℝ) (r : Space T) :
    H X Y T - twins X T + r =
      (pair X T (g X Y) (g X Y) - r) - (pair X T primes (g X Y) - r) -
        (pair X T (g X Y) primes - r) := by
  have e : H X Y T = twins X T - pair X T primes (g X Y) -
      pair X T (g X Y) primes + pair X T (g X Y) (g X Y) := by
    unfold H twins pair
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [score, Pi.sub_apply, ← sub_smul, ← add_smul]
    congr 1
    ring
  rw [e]
  abel

theorem three_errors (X : ℕ) (Y T : ℝ) (r : Space T) :
    ‖H X Y T - twins X T + r‖ ≤
      ‖pair X T (g X Y) (g X Y) - r‖ + ‖pair X T primes (g X Y) - r‖ +
      ‖pair X T (g X Y) primes - r‖ := by
  rw [expansion]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

theorem energy {T : ℝ} (a b : Space T) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a-b‖ * (2 * ‖b‖ + ‖a-b‖) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ ‖a‖ + ‖b‖ by positivity)]
  have h := (le_abs_self _).trans (abs_norm_sub_norm_le a b)
  nlinarith [mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b)
    (show 0 ≤ ‖a‖ + ‖b‖ by positivity),
    mul_le_mul_of_nonneg_left h (norm_nonneg (a-b))]

/-- Arbitrary savings in powers of log X. The little-o formulation is equivalent
to big-O for every fixed positive exponent, by increasing the exponent. -/
def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ a : ℕ, Tendsto (fun X : ℕ => |Real.log X| ^ a * f X) atTop (𝓝 0)

def error (S : ℝ) (Y T : ℕ → ℝ) (X : ℕ) : ℝ :=
  ‖H X (Y X) (T X) - twins X (T X) + mainTerm X S (T X)‖

/-- The two directed prime comparisons and the divisor comparison.
These inputs do not assert a bound on the twin count or the composite sum. -/
structure Comparisons (S : ℝ) (Y T : ℕ → ℝ) : Prop where
  crt : Rapid fun X =>
    ‖pair X (T X) (g X (Y X)) (g X (Y X)) - mainTerm X S (T X)‖
  forward : Rapid fun X =>
    ‖pair X (T X) primes (g X (Y X)) - mainTerm X S (T X)‖
  reverse : Rapid fun X =>
    ‖pair X (T X) (g X (Y X)) primes - mainTerm X S (T X)‖

theorem transfer {S : ℝ} {Y T : ℕ → ℝ} (c : Comparisons S Y T) :
    Rapid (error S Y T) := by
  intro a
  have h := ((c.crt a).add (c.forward a)).add (c.reverse a)
  rw [add_zero, add_zero] at h
  refine squeeze_zero (fun X => mul_nonneg (by positivity) (norm_nonneg _)) ?_ h
  intro X
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (three_errors X (Y X) (T X) _) (by positivity)

def enlarged (Y : ℕ → ℝ) (X : ℕ) : ℝ := width X (Y X)
def eighth (X : ℕ) : ℝ := Real.exp (Real.log X / 8)

/-- Note 493, conditional on its three arithmetic comparisons on each band. -/
theorem note493 {S : ℝ}
    (d : Comparisons S original (enlarged original))
    (y : Comparisons S alternate (enlarged alternate)) :
    Rapid (error S original (enlarged original)) ∧
    Rapid (error S alternate (enlarged alternate)) :=
  ⟨transfer d, transfer y⟩

def DensityLimit (S : ℝ) (T : ℕ → ℝ) : Prop :=
  Tendsto (fun X => ‖mainTerm X S (T X) - limitTerm S (T X)‖) atTop (𝓝 0)
def LimitingTransfer (S : ℝ) (Y T : ℕ → ℝ) : Prop :=
  Tendsto (fun X => ‖H X (Y X) (T X) - (twins X (T X) - limitTerm S (T X))‖)
    atTop (𝓝 0)

theorem transfer_limit {S : ℝ} {Y T : ℕ → ℝ} (c : Comparisons S Y T)
    (density_limit : DensityLimit S T) : LimitingTransfer S Y T := by
  have h : Tendsto (error S Y T) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using transfer c 0
  have h' := h.add density_limit
  rw [add_zero] at h'
  refine squeeze_zero (fun X => norm_nonneg _) ?_ h'
  intro X
  unfold error
  refine le_trans (le_of_eq (congrArg (fun u : Space (T X) => ‖u‖) ?_))
    (norm_sub_le (H X (Y X) (T X) - twins X (T X) + mainTerm X S (T X))
    (mainTerm X S (T X) - limitTerm S (T X)))
  abel

/-- Note 458. The two deterministic density limits come from Plancherel. -/
theorem note458 {S : ℝ} (d : Comparisons S original radius)
    (y : Comparisons S alternate eighth)
    (pd : DensityLimit S radius) (py : DensityLimit S eighth) :
    LimitingTransfer S original radius ∧ LimitingTransfer S alternate eighth :=
  ⟨transfer_limit d pd, transfer_limit y py⟩

theorem common_band {S : ℝ} {Y Z T : ℕ → ℝ}
    (h : Comparisons S Y T) (k : Comparisons S Z T) :
    Rapid fun X => ‖H X (Y X) (T X) - H X (Z X) (T X)‖ := by
  intro a
  have b := (transfer h a).add (transfer k a)
  rw [add_zero] at b
  refine squeeze_zero (fun X => mul_nonneg (by positivity) (norm_nonneg _)) ?_ b
  intro X
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold error
  refine le_trans (le_of_eq (congrArg (fun u : Space (T X) => ‖u‖) ?_))
    (norm_sub_le (H X (Y X) (T X) - twins X (T X) + mainTerm X S (T X))
    (H X (Z X) (T X) - twins X (T X) + mainTerm X S (T X)))
  abel

/-- Both progression loss factors over the extended range. -/
theorem losses {X M T K L : ℝ} (hx : 0 < X) (hm : 0 ≤ M)
    (ht : 1 ≤ T) (hk : 0 < K) (h : T * (M * K) ^ 2 ≤ X) :
    L^6 * M * Real.sqrt T / Real.sqrt X ≤ L^6 / K ∧
    L^2 * M^2 * Real.sqrt T / X ≤ L^2 / K^2 := by
  have ht0 : 0 ≤ T := by linarith
  have hroot := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul ht0, Real.sqrt_sq (by positivity)] at hroot
  have hs : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨ht0, by nlinarith⟩
  constructor
  · rw [div_le_div_iff₀ (by positivity) hk]
    convert mul_le_mul_of_nonneg_left hroot (show 0 ≤ L^6 by positivity) using 1
    ring
  · rw [div_le_div_iff₀ hx (by positivity)]
    have smallT := (mul_le_mul_of_nonneg_right hs (sq_nonneg (M*K))).trans h
    convert mul_le_mul_of_nonneg_left smallT (sq_nonneg L) using 1
    ring

/-- A uniform Plancherel estimate of order 1/log X suffices even if T grows. -/
theorem density_of_bound {S C : ℝ} {T : ℕ → ℝ}
    (h : ∀ᶠ X in atTop, ‖mainTerm X S (T X) - limitTerm S (T X)‖ ≤ C / Real.log X) :
    DensityLimit S T := by
  have a : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun X => norm_nonneg _) h ?_
  simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using a.inv_tendsto_atTop.const_mul C

/-- Analytic estimates before selecting a band. The first error controls both
orientations. The second is the progression error for divisor pairs. -/
structure Progressions (S C : ℝ) (Y T M e : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ C
  bounds : ∀ᶠ X in atTop,
    let r := mainTerm X S (T X)
    let G := g X (Y X)
    let mix := C * (Real.log X ^ 6 * M X * Real.sqrt (T X) / Real.sqrt X)
    let crt := C * (Real.log X ^ 2 * M X ^ 2 * Real.sqrt (T X) / X)
    ‖pair X (T X) G G - r‖ ≤ e X + crt ∧
      ‖pair X (T X) primes G - r‖ ≤ e X + mix ∧
      ‖pair X (T X) G primes - r‖ ≤ e X + mix

theorem rapid_majorant {f e K : ℕ → ℝ} {C : ℝ} {j : ℕ} (he : Rapid e)
    (hK : Rapid fun X => 1 / K X)
    (hb : ∀ᶠ X in atTop, 0 ≤ f X ∧ f X ≤ e X + C * (Real.log X ^ j / K X)) :
    Rapid f := by
  intro a
  have h := (he a).add ((hK (a+j)).const_mul C)
  rw [mul_zero, add_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [hb] with X hX
    exact mul_nonneg (by positivity) hX.1
  · have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hb, hlog.eventually (eventually_ge_atTop 0)] with X hX h0
    refine (mul_le_mul_of_nonneg_left hX.2 (show 0 ≤ |Real.log X| ^ a by positivity)).trans ?_
    change 0 ≤ Real.log X at h0
    rw [abs_of_nonneg h0, pow_add]
    exact le_of_eq (by ring)

/-- Uniform transfer from the progression bounds at every width with
1 ≤ T and T (M K)² ≤ X. K = B gives the choice of Note 493. -/
theorem from_progressions {S C : ℝ} {Y T M K e : ℕ → ℝ}
    (p : Progressions S C Y T M e) (he : Rapid e) (hk : Rapid fun X => 1 / K X)
    (h : ∀ᶠ X in atTop, 0 ≤ M X ∧ 1 ≤ T X ∧ 1 ≤ K X ∧
      T X * (M X * K X) ^ 2 ≤ X) : Comparisons S Y T := by
  have h0 : ∀ᶠ X : ℕ in atTop, 0 < (X : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    exact_mod_cast hX
  have b := p.bounds
  have bounds : ∀ᶠ X in atTop,
      let r := mainTerm X S (T X)
      let G := g X (Y X)
      ‖pair X (T X) G G - r‖ ≤ e X + C * (Real.log X ^ 2 / K X) ∧
      ‖pair X (T X) primes G - r‖ ≤ e X + C * (Real.log X ^ 6 / K X) ∧
      ‖pair X (T X) G primes - r‖ ≤ e X + C * (Real.log X ^ 6 / K X) := by
    filter_upwards [h0, h, b] with X hx hX bX
    obtain ⟨hm, ht, h1, hw⟩ := hX
    have kpos : 0 < K X := by linarith
    obtain ⟨m, d⟩ := losses (L := Real.log X) hx hm ht kpos hw
    have d' := d.trans (div_le_div_of_nonneg_left (sq_nonneg _) kpos
      (show K X ≤ K X ^ 2 by nlinarith))
    exact ⟨bX.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left d' p.nonneg) _),
      bX.2.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left m p.nonneg) _),
      bX.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left m p.nonneg) _)⟩
  constructor
  · apply rapid_majorant (C := C) (j := 2) he hk
    filter_upwards [bounds] with X hX
    exact ⟨norm_nonneg _, hX.1⟩
  · apply rapid_majorant (C := C) (j := 6) he hk
    filter_upwards [bounds] with X hX
    exact ⟨norm_nonneg _, hX.2.1⟩
  · apply rapid_majorant (C := C) (j := 6) he hk
    filter_upwards [bounds] with X hX
    exact ⟨norm_nonneg _, hX.2.2⟩

/-- Exact width identity. The loss parameter on this band is B itself. -/
theorem width_identity (X : ℕ) {Y : ℝ} (hy : 0 < Y) :
    width X Y * (Y * smallDivisor X * smallDivisor X) ^ 2 = X := by
  have hb : 0 < smallDivisor X := Real.exp_pos _
  unfold width
  field_simp

/-- It is enough to establish the two raw progression estimates of the
paper, rapid truncation and B growth, and eventual admissibility. -/
theorem enlarged_comparisons {S C : ℝ} {Y : ℕ → ℝ} {e : ℕ → ℝ}
    (p : Progressions S C Y (enlarged Y) (fun X => Y X * smallDivisor X) e)
    (he : Rapid e) (hb : Rapid fun X => 1 / smallDivisor X)
    (hy : ∀ᶠ X in atTop, 0 < Y X ∧ 1 ≤ enlarged Y X ∧ 1 ≤ smallDivisor X) :
    Comparisons S Y (enlarged Y) := by
  refine from_progressions p he hb ?_
  filter_upwards [hy] with X h
  exact ⟨mul_nonneg h.1.le (le_trans zero_le_one h.2.2), h.2.1, h.2.2,
    (width_identity X h.1).le⟩

end RiemannResearch.Analysis.CompositeMellinTransfer
