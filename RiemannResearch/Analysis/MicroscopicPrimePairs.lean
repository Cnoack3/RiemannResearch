import RiemannResearch.RH.MertensPrimeDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Localized prime pairs at a shared height

Source: user-provided two-scale fractional part argument and
*Zeta ordinates and Pareto Fredholm determinants*, (17), (22).
The height variable in the cosine is continuous. Ford--Meng--Zaharescu,
arXiv:1511.06814, Lemma 1 motivates logarithmic detuning, but its
prime-power estimate is not a hypothesis of the proof.
-/

noncomputable section
open Finset Filter Real
open RiemannResearch.RH
open scoped Topology

namespace RiemannResearch.Analysis.MicroscopicPrimePairs

/-- Lock an arbitrary phase, including the choice θ = fract d. -/
def lock (D d θ : ℝ) : ℝ := ((⌊D * d⌋ : ℤ) + θ) / D

theorem lock_phase {D : ℝ} (hD : 0 < D) (d θ : ℝ) :
    cos (2 * π * (D * lock D d θ)) = cos (2 * π * θ) := by
  rw [show D * lock D d θ = (⌊D * d⌋ : ℝ) + θ by
    unfold lock; field_simp]
  rw [show 2 * π * ((⌊D * d⌋ : ℝ) + θ) =
    2 * π * θ + (⌊D * d⌋ : ℝ) * (2 * π) by ring]
  exact Real.cos_add_int_mul_two_pi _ _

theorem lock_error {D θ : ℝ} (hD : 0 < D) (d : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |lock D d θ - d| ≤ 1 / D := by
  rw [lock, div_sub' hD.ne', abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  obtain ⟨h0,h1⟩ := hθ
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (D * d)],
    by linarith [Int.floor_le (D * d)]⟩

/-- A bounded Lipschitz constant makes *all* locks asymptotically invisible. -/
theorem lock_response (R : ℝ → ℝ → ℝ) (C d : ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ D, θ D ∈ Set.Icc (0 : ℝ) 1)
    (hC : 0 ≤ C)
    (h : ∀ᶠ D in atTop, ∀ x, |x - d| ≤ 1 → |R D x - R D d| ≤ C * |x - d|) :
    Tendsto (fun D => R D (lock D d (θ D)) - R D d) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun D : ℝ => C / D)
  · filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with D hR h1
    have hD := zero_lt_one.trans h1
    have he := lock_error hD d (hθ D)
    rw [Real.norm_eq_abs, show C / D = C * (1 / D) by ring]
    exact (hR _ (he.trans ((div_le_iff₀ hD).mpr (by linarith)))).trans
      (mul_le_mul_of_nonneg_left he hC)
  · exact tendsto_id.const_div_atTop _

/-- The real part of the dyadic height kernel in the detuning variable. -/
def height (v : ℝ) : ℝ := ∫ u in (1 : ℝ)..2, cos (u * v)

def window (v : ℝ) : ℝ := min 1 (max 0 (2 - 8 * |v|)) * height v

theorem height_lower {v : ℝ} (hv : |v| ≤ 1 / 4) : 1 / 2 ≤ height v := by
  have hi : IntervalIntegrable (fun u => cos (u * v)) MeasureTheory.volume 1 2 :=
    (continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  calc
    (1 : ℝ)/2 = ∫ _u in (1 : ℝ)..2, (1 : ℝ)/2 := by norm_num
    _ ≤ height v := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hi
      intro u hu
      have ha : |u * v| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith [hu.1] : 0 ≤ u)]
        nlinarith [hu.2, abs_nonneg v]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := u * v), sq_abs (u * v), abs_nonneg (u * v)]

theorem window_nonneg (v : ℝ) : 0 ≤ window v := by
  unfold window
  by_cases hv : |v| ≤ 1 / 4
  · exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (by linarith [height_lower hv])
  · rw [max_eq_left (by linarith : 2 - 8 * |v| ≤ 0), min_eq_right zero_le_one, zero_mul]

theorem window_lower {v : ℝ} (hv : |v| ≤ 1 / 8) : 1 / 2 ≤ window v := by
  rw [window, min_eq_left (le_max_of_le_right (by linarith)), one_mul]
  exact height_lower (by linarith)

/-- Nonprimes have zero weight. On primes this is log p / (D √p). -/
def weight (T : ℝ) (p : ℕ) : ℝ := √(p : ℝ) * (primeSquareWeight p / log T)

def band (T : ℝ) : Finset ℕ :=
  Icc 0 ⌊T^3⌋₊ \ Icc 0 ⌊T^2⌋₊

def v (T : ℝ) (p q : ℕ) : ℝ := T * (log p - log q)

def off (T : ℝ) (K : ℝ → ℝ) : ℝ :=
  ∑ p ∈ band T, ∑ q ∈ (band T).erase p,
    weight T p * weight T q * K (v T p q)

private theorem log_bounds {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ band T) :
    T^2 < (p : ℝ) ∧ 0 ≤ log p ∧ log p ≤ 3 * log T := by
  have hp' := Finset.mem_sdiff.mp hp
  have ha : ¬ p ≤ ⌊T^2⌋₊ := fun e => hp'.2 (mem_Icc.mpr ⟨Nat.zero_le _, e⟩)
  have hb := (mem_Icc.mp hp'.1).2
  have a : T^2 < (p : ℝ) := Nat.floor_lt (by positivity) |>.mp (not_le.mp ha)
  have b : (p : ℝ) ≤ T^3 := (Nat.le_floor_iff (by positivity)).mp hb
  have c : (1 : ℝ) < p := by nlinarith
  refine ⟨a, log_nonneg c.le, ?_⟩
  have e := Real.log_le_log (zero_lt_one.trans c) b
  rw [Real.log_pow] at e
  norm_num at e
  exact e

private theorem mass_bounds : ∀ᶠ T : ℝ in atTop,
    1 / 2 ≤ (∑ p ∈ band T, primeSquareWeight p / log T) ∧
    (∑ p ∈ band T, primeSquareWeight p / log T) ≤ 2 := by
  obtain ⟨B, _, hB⟩ := exists_primeSquareDiscrepancy_bound
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (4 * B))] with T hT hb
  have h2 := abs_le.mp (hB (T^2) (one_le_pow₀ hT.le))
  have h3 := abs_le.mp (hB (T^3) (one_le_pow₀ hT.le))
  simp only [primeSquareDiscrepancy, Real.log_pow, Nat.cast_ofNat] at h2 h3
  have sub : Icc 0 ⌊T^2⌋₊ ⊆ Icc 0 ⌊T^3⌋₊ :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (pow_le_pow_right₀ hT.le (by decide : 2 ≤ 3)))
  have eq : (∑ p ∈ band T, primeSquareWeight p) + primeReciprocalLogSum (T^2) =
      primeReciprocalLogSum (T^3) := sum_sdiff sub
  rw [← Finset.sum_div, le_div_iff₀ (log_pos hT), div_le_iff₀ (log_pos hT)]
  constructor <;> linarith

private theorem coefficients {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ band T) :
    0 ≤ weight T p ∧ T * (primeSquareWeight p / log T) ≤ weight T p ∧
      (weight T p)^2 ≤ 3 * (primeSquareWeight p / log T) := by
  obtain ⟨a,b,c⟩ := log_bounds hT hp
  have hD := log_pos hT
  have h0 : 0 < (p : ℝ) := lt_of_le_of_lt (sq_nonneg _) a
  have hn : 0 ≤ primeSquareWeight p / log T := by
    unfold primeSquareWeight
    split <;> positivity
  have ht : T ≤ √(p : ℝ) := by
    nlinarith [sq_sqrt h0.le, sqrt_nonneg (p : ℝ)]
  unfold weight
  refine ⟨mul_nonneg (sqrt_nonneg _) hn, mul_le_mul_of_nonneg_right ht hn, ?_⟩
  rw [mul_pow, sq_sqrt h0.le, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  unfold primeSquareWeight
  split
  · field_simp
    linarith
  · simp

private theorem bin_bound (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ)
    (M : ℕ) (hf : ∀ p ∈ s, f p ∈ range M) :
    (∑ p ∈ s, w p)^2 ≤ M * ∑ p ∈ s, ∑ q ∈ s with f q = f p, w p * w q := by
  let b := fun i => ∑ p ∈ s with f p = i, w p
  have h := sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1 : ℝ)) b
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [← sum_fiberwise_of_maps_to hf w]
  apply h.trans
  apply le_of_eq
  congr 1
  rw [← sum_fiberwise_of_maps_to hf (fun p => ∑ q ∈ s with f q = f p, w p * w q)]
  apply sum_congr rfl
  intro i _
  rw [sq, show b i = ∑ p ∈ s with f p = i, w p from rfl, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum, (mem_filter.mp hp).2]

private theorem same_bin {T : ℝ} (hT : 1 < T) {p q : ℕ}
    (hp : p ∈ band T) (hq : q ∈ band T)
    (he : ⌊8 * T * log q⌋₊ = ⌊8 * T * log p⌋₊) :
    |v T p q| ≤ 1 / 8 := by
  have ap := (log_bounds hT hp).2.1
  have aq := (log_bounds hT hq).2.1
  have p1 := Nat.floor_le (show 0 ≤ 8 * T * log p by positivity)
  have p2 := Nat.lt_floor_add_one (8 * T * log p)
  have q1 := Nat.floor_le (show 0 ≤ 8 * T * log q by positivity)
  have q2 := Nat.lt_floor_add_one (8 * T * log q)
  rw [he] at q1 q2
  unfold v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform conditions satisfied both by the dyadic height and the empirical
zero average after localization. -/
def Central (K : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ K t) ∧ ∀ t, |t| ≤ 1 / 8 → 1 / 2 ≤ K t

private theorem row_bound {K : ℝ → ℝ} (hK : Central K) {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ band T) :
    (∑ q ∈ band T with ⌊8 * T * log (q : ℕ)⌋₊ = ⌊8 * T * log p⌋₊, weight T p * weight T q)
      ≤ (weight T p)^2 + 2 * (∑ q ∈ (band T).erase p,
        weight T p * weight T q * K (v T p q)) := by
  rw [sum_filter, ← sum_erase_add _ _ hp, if_pos rfl, ← sq, add_comm, mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro q hq
  have hq' := (mem_erase.mp hq).2
  have wn := mul_nonneg (coefficients hT hp).1 (coefficients hT hq').1
  split
  next h =>
    have h1 := hK.2 _ (same_bin hT hp hq' h)
    linarith [mul_le_mul_of_nonneg_left h1 wn]
  next => exact mul_nonneg (by norm_num) (mul_nonneg wn (hK.1 _))

/-- An unconditional bound uniform over central detuning tests.
The 6 pays for the whole diagonal, which is absent in the tested sum. -/
theorem prime_pair_bound : ∀ᶠ T : ℝ in atTop, ∀ K, Central K →
    (T / 2)^2 ≤ (24 * T * log T + 1) * (6 + 2 * off T K) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), mass_bounds] with T hT hm
  intro K hK
  have ht := zero_lt_one.trans hT
  have hd := log_pos hT
  let f := fun p : ℕ => ⌊8 * T * log p⌋₊
  let M := ⌊24 * T * log T⌋₊ + 1
  have hf : ∀ p ∈ band T, f p ∈ range M := by
    intro p hp
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    linarith [mul_le_mul_of_nonneg_left (log_bounds hT hp).2.2 (show 0 ≤ T by positivity)]
  have hw : T / 2 ≤ ∑ p ∈ band T, weight T p := by
    calc
      _ ≤ T * (∑ p ∈ band T, primeSquareWeight p / log T) := by
        linarith [mul_le_mul_of_nonneg_left hm.1 ht.le]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum (fun p hp => (coefficients hT hp).2.1)
  have hu : (∑ p ∈ band T, weight T p ^ 2) ≤ 6 := by
    have h := sum_le_sum (s := band T) (fun p hp => (coefficients hT hp).2.2)
    rw [← mul_sum] at h
    linarith [hm.2]
  have hr := sum_le_sum (s := band T) (fun p hp => row_bound hK hT hp)
  rw [sum_add_distrib, ← mul_sum] at hr
  have hm' : (M : ℝ) ≤ 24 * T * log T + 1 := by
    unfold M
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 24 * T * log T by positivity)]
  calc
    _ ≤ (∑ p ∈ band T, weight T p)^2 := by exact pow_le_pow_left₀ (by positivity) hw 2
    _ ≤ _ := bin_bound (band T) (weight T) f M hf
    _ ≤ _ := by
      refine mul_le_mul hm' (hr.trans (add_le_add hu le_rfl)) ?_ (by positivity)
      exact sum_nonneg fun p hp => sum_nonneg fun q hq =>
        mul_nonneg (coefficients hT hp).1 (coefficients hT (mem_filter.mp hq).1).1

/-- The signed pair sum tested in the microscopic central window tends to
positive infinity. There are no assumptions about zeros or about prime pairs. -/
theorem central_diverges (K : ℝ → ℝ → ℝ) (hk : ∀ᶠ T in atTop, Central (K T)) :
    Tendsto (fun T : ℝ => off T (K T)) atTop atTop := by
  refine tendsto_atTop.2 (fun A => ?_)
  filter_upwards [hk, prime_pair_bound, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (196 * (6 + 2 * A)))]
    with T hkt hbound ht hs
  have hb := hbound (K T) hkt
  have ht' := zero_lt_one.trans ht
  have hd := log_pos ht
  have h1 : 1 ≤ √T := by nlinarith [Real.sq_sqrt ht'.le, Real.sqrt_nonneg T]
  have hl := log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht')
  rw [Real.log_sqrt ht'.le] at hl
  have hu : 24 * T * log T + 1 ≤ 49 * T * √T := by
    nlinarith [mul_le_mul_of_nonneg_left hl ht'.le, mul_le_mul_of_nonneg_left h1 ht'.le]
  have ht0 : 0 < 24 * T * log T + 1 := by positivity
  have hr : 0 ≤ 6 + 2 * off T (K T) := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) ht0
  have h := hb.trans (mul_le_mul_of_nonneg_right hu hr)
  by_contra! hn
  have hlt : 196 * (6 + 2 * off T (K T)) < √T := by linarith
  have hx := mul_lt_mul_of_pos_left hlt (show 0 < T * √T by positivity)
  linarith [congrArg (fun x : ℝ => T * x) (sq_sqrt ht'.le)]

theorem raw_diverges : Tendsto (fun T : ℝ => off T window) atTop atTop :=
  central_diverges (fun _ => window)
    (Eventually.of_forall fun _ => ⟨window_nonneg, fun _ hv => window_lower hv⟩)

/-- The normalized signed sample at arbitrary heights u in [1,2].
At u = γ/T this tests the real part of the zero sum at p/q. -/
def sample {ι : Type*} (s : Finset ι) (u a : ι → ℝ) (t : ℝ) : ℝ :=
  min 1 (max 0 (2 - 8 * |t|)) * ∑ i ∈ s, a i * cos (u i * t)

theorem sample_central {ι : Type*} (s : Finset ι) (u a : ι → ℝ)
    (hu : ∀ i ∈ s, u i ∈ Set.Icc (1 : ℝ) 2)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hm : ∑ i ∈ s, a i = 1) :
    Central (sample s u a) := by
  have lower (t : ℝ) (ht : |t| ≤ 1 / 4) :
      1 / 2 ≤ ∑ i ∈ s, a i * cos (u i * t) := by
    calc
      (1 : ℝ) / 2 = ∑ i ∈ s, a i * (1 / 2) := by rw [← sum_mul, hm, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (ha i hi)
        obtain ⟨hl, hr⟩ := hu i hi
        have he : |u i * t| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u i)]
          nlinarith [abs_nonneg t]
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := u i * t), sq_abs (u i * t),
          abs_nonneg (u i * t)]
  constructor
  · intro t
    unfold sample
    by_cases ht : |t| ≤ 1 / 4
    · exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (by linarith [lower t ht])
    · rw [max_eq_left (by linarith : 2 - 8 * |t| ≤ 0), min_eq_right zero_le_one, zero_mul]
  · intro t ht
    rw [sample, min_eq_left (le_max_of_le_right (by linarith)), one_mul]
    exact lower _ (by linarith)

theorem sample_diverges {ι : Type*} (s : ℝ → Finset ι) (u a : ℝ → ι → ℝ)
    (h : ∀ᶠ T in atTop, (∀ i ∈ s T, u T i ∈ Set.Icc (1 : ℝ) 2) ∧
      (∀ i ∈ s T, 0 ≤ a T i) ∧ (∑ i ∈ s T, a T i) = 1) :
    Tendsto (fun T => off T (sample (s T) (u T) (a T))) atTop atTop := by
  apply central_diverges
  filter_upwards [h] with T ht
  exact sample_central _ _ _ ht.1 ht.2.1 ht.2.2

/-- Exact signed decomposition. The complement has to cancel this divergence
if the full sum on the same band stays bounded above. -/
theorem split_off (T : ℝ) :
    off T height = off T window + off T (fun t => height t - window t) := by
  simp only [off, mul_sub, sum_sub_distrib]
  ring

theorem complement {B : ℝ} (h : ∀ᶠ T in atTop, off T height ≤ B) :
    Tendsto (fun T => off T (fun t => height t - window t)) atTop atBot := by
  refine tendsto_atBot.2 (fun A => ?_)
  filter_upwards [h, raw_diverges.eventually (eventually_ge_atTop (B - A))] with T hb ht
  change B - A ≤ off T window at ht
  linarith [split_off T]


open MeasureTheory
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- A scalar remainder bound valid even when the test value is unbounded. -/
theorem cubic_remainder {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    s ^ 2 * x ^ 2 - s ^ 3 * x ^ 3 ≤ (s * x) ^ 2 * exp (-(s * x)) ∧
    (s * x) ^ 2 * exp (-(s * x)) ≤ s ^ 2 * x ^ 2 - s ^ 3 * x ^ 3 + s ^ 4 * x ^ 4 := by
  have h : exp (-(s * x)) ≤ 1 - s * x + (s * x)^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have ha : 0 ≤ 1 - s * x + (s * x)^2 := by nlinarith [sq_nonneg (s * x - 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * x)) ha,
      pow_nonneg (mul_nonneg hs hx) 3]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s * x))) (sq_nonneg (s * x))]
  · linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (s * x))]

/-- Matching pairs cannot rescue the curvature test from a strict third-moment
excess. Applied to a competing statistic f and the sine statistic g. -/
theorem curvature_gap {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hg : ∀ᵐ y ∂ν, 0 ≤ g y)
    (f2 : Integrable (fun x => f x ^ 2) μ) (f3 : Integrable (fun x => f x ^ 3) μ)
    (f4 : Integrable (fun x => f x ^ 4) μ)
    (g2 : Integrable (fun y => g y ^ 2) ν) (g3 : Integrable (fun y => g y ^ 3) ν)
    (he : (∫ x, f x ^ 2 ∂μ) = ∫ y, g y ^ 2 ∂ν)
    {s : ℝ} (hs : 0 < s)
    (hgap : s * (∫ x, f x ^ 4 ∂μ) < (∫ x, f x ^ 3 ∂μ) - ∫ y, g y ^ 3 ∂ν)
    (fi : Integrable (fun x => (s * f x) ^ 2 * exp (-(s * f x))) μ)
    (gi : Integrable (fun y => (s * g y) ^ 2 * exp (-(s * g y))) ν) :
    (∫ x, (s * f x) ^ 2 * exp (-(s * f x)) ∂μ) <
      ∫ y, (s * g y) ^ 2 * exp (-(s * g y)) ∂ν := by
  have a := f2.const_mul (s ^ 2)
  have b := f3.const_mul (s ^ 3)
  have c := f4.const_mul (s ^ 4)
  have i := g2.const_mul (s ^ 2)
  have j := g3.const_mul (s ^ 3)
  have h1 := integral_mono_ae fi ((a.sub b).add c)
    (hf.mono fun _ hx => (cubic_remainder hs.le hx).2)
  have h2 := integral_mono_ae (i.sub j) gi
    (hg.mono fun _ hy => (cubic_remainder hs.le hy).1)
  simp only [Pi.add_apply] at h1
  rw [integral_add (a.sub b) c] at h1
  simp only [Pi.sub_apply] at h1 h2
  rw [integral_sub a b] at h1
  rw [integral_sub i j] at h2
  simp only [integral_const_mul, he] at h1 h2
  linarith [mul_lt_mul_of_pos_left hgap (show 0 < s ^ 3 by positivity)]

end RiemannResearch.Analysis.MicroscopicPrimePairs
