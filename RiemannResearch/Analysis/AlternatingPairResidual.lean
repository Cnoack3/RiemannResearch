import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Alternating pair tests after Ramanujan subtraction

The finite residual uses the Ramanujan approximation of Goldston, Gonek,
Özlük and Snyder, Proc. LMS 80 (2000), 31–49, doi:10.1112/S0024611500012211.
See GUE_ALTERNATING_RESIDUAL.md for the analytic connection to zero ordinates.
The arithmetic cancellation estimate and analytic passage remain explicit hypotheses.
-/

noncomputable section
open MeasureTheory Finset

namespace RiemannResearch.Analysis.AlternatingPairResidual

def ramanujan (q n : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)

def approxLambda (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R, (ArithmeticFunction.moebius q : ℝ) * ramanujan q n / Nat.totient q

def residual (R n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - approxLambda R n

/-- The sharp dyadic cosine transform, including its removable singularity. -/
def window (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (2*u) - Real.sin u) / u

def gram (s : Finset ℕ) (T : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * window (T * (Real.log i - Real.log j))

def offDiag (s : Finset ℕ) (T : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j * window (T * (Real.log i - Real.log j))

theorem gram_split (s : Finset ℕ) (T : ℝ) (w : ℕ → ℝ) :
    gram s T w = (∑ i ∈ s, w i ^ 2) + offDiag s T w := by
  unfold gram offDiag
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase s (fun j => w i * w j * window (T * (Real.log i - Real.log j))) hi]
  simp [window, pow_two]

/-- Removing the sieve leaves precisely the energy of the remainder.
The cross term is recorded with its sign. -/
theorem residual_energy (s : Finset ℕ) (T : ℝ) (w : ℕ → ℝ) (R : ℕ) :
    gram s T (fun i => w i * ArithmeticFunction.vonMangoldt i) =
    gram s T (fun i => w i * approxLambda R i) +
    ((∑ i ∈ s, (w i * residual R i)^2) + offDiag s T (fun i => w i * residual R i)) +
    ∑ i ∈ s, ∑ j ∈ s, w i * w j *
      (approxLambda R i * residual R j + residual R i * approxLambda R j) *
      window (T * (Real.log i - Real.log j)) := by
  rw [← gram_split s T (fun i => w i * residual R i)]
  unfold gram
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold residual
  ring

def weight (T : ℝ) (χ : ℝ → ℝ) (j n : ℕ) : ℝ :=
  let a := Real.log n / Real.log T
  χ a * Real.exp (-(2 * Real.pi * j) * (a - 1)) / (Real.sqrt n * Real.log T)

def arithmeticTest (s : Finset ℕ) (T : ℝ) (χ : ℝ → ℝ) (R j : ℕ) : ℝ :=
  (-1 : ℝ)^j * offDiag s T (fun i => weight T χ j i * residual R i)

/-- Binomial cancellation for signed moments on the unit interval. -/
theorem binomial_identity (μ : Measure ℝ) (w : ℝ → ℝ)
    (hi : ∀ j : ℕ, Integrable (fun x => (-x)^j * w x) μ) (k : ℕ) :
    (∑ j ∈ range (k+1), (k.choose j : ℝ) * ∫ x, (-x)^j * w x ∂μ) =
    ∫ x, (1-x)^k * w x ∂μ := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (hi j).const_mul (k.choose j : ℝ))]
  apply integral_congr_ae
  filter_upwards with x
  rw [show 1-x = -x+1 by ring, add_pow, sum_mul]
  exact sum_congr rfl fun j _ => by rw [one_pow]; ring

theorem binomial_floor (μ : Measure ℝ) (w : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hw : Integrable w μ)
    (hi : ∀ j : ℕ, Integrable (fun x => (-x)^j * w x) μ) (k : ℕ) :
    -(∫ x, |w x| ∂μ) ≤
      ∑ j ∈ range (k+1), (k.choose j : ℝ) * ∫ x, (-x)^j * w x ∂μ := by
  rw [binomial_identity μ w hi]
  apply neg_le_of_abs_le
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hw.abs ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hx.2)
    (sub_le_self _ hx.1))

/-- A binomial mode at n. Taking k = n + floor(n/r) satisfies the two
inequalities. Keeping k free allows different finite certificates. -/
theorem mode {n k : ℕ} {r : ℝ} (hr : 0 < r) (hn : n ≤ k)
    (hl : (n : ℝ) ≤ ((k : ℝ) - n + 1) * r) (hu : ((k : ℝ) - n) * r ≤ n + 1)
    {j : ℕ} (hj : j ≤ k) : (k.choose j : ℝ) * r^j ≤ (k.choose n : ℝ) * r^n := by
  let f (i : ℕ) := (k.choose i : ℝ) * r^i
  have hnneg (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have step (i : ℕ) (hi : i < k) :
      f (i+1) * ((i : ℝ)+1) = f i * (((k : ℝ)-i) * r) := by
    have h := congrArg (fun v : ℕ => (v : ℝ)) (Nat.choose_succ_right_eq k i)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] at h
    unfold f
    rw [pow_succ]
    linear_combination (r^i * r) * h
  change f j ≤ f n
  rcases le_total j n with h | h
  · have inc : MonotoneOn f (Set.Iic n) := by
      refine monotoneOn_of_le_succ ?_ ?_
      · exact Set.ordConnected_Iic
      · intro i _ _ hi
        change f i ≤ f (i+1)
        have hit : i+1 ≤ n := hi
        have hc : (i : ℝ)+1 ≤ n := by exact_mod_cast hit
        apply le_of_mul_le_mul_right _ (show 0 < (i : ℝ)+1 by positivity)
        rw [step i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (hnneg i)
        exact hc.trans (hl.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le))
    exact inc (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr (le_refl n)) h
  · have dec : AntitoneOn f (Set.Icc n k) := by
      refine antitoneOn_of_succ_le ?_ ?_
      · exact Set.ordConnected_Icc
      · intro i _ hi hi'
        change f (i+1) ≤ f i
        have hit : i+1 ≤ k := hi'.2
        have hc : (n : ℝ) ≤ i := by exact_mod_cast hi.1
        apply le_of_mul_le_mul_right _ (show 0 < (i : ℝ)+1 by positivity)
        rw [step i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (hnneg i)
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) hr.le).trans
          (hu.trans (by linarith))
    exact dec (Set.mem_Icc.mpr ⟨le_refl n,hn⟩) (Set.mem_Icc.mpr ⟨h,hj⟩) h

/-- The upper bounds on all signed coefficients and just a lower bound on
their binomial averages give two-sided exponential decay up to a linear factor. -/
theorem recover {a : ℕ → ℝ} {C V r : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hr : 0 < r)
    (ha : ∀ j, a j ≤ C * r^j)
    (hb : ∀ k : ℕ, -V ≤ ∑ j ∈ range (k+1), (k.choose j : ℝ) * a j) (n : ℕ) :
    |a n| ≤ (C+V) * ((n : ℝ) + n / r + 1) * r^n := by
  let k := n + ⌊(n : ℝ) / r⌋₊
  have hn : n ≤ k := Nat.le_add_right _ _
  have hk : (k : ℝ) = n + (⌊(n : ℝ) / r⌋₊ : ℝ) := by simp [k]
  have hku : (k : ℝ) - n ≤ n / r := by
    rw [hk, add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hkl : (n : ℝ) / r < (k : ℝ) - n + 1 := by
    rw [hk, add_sub_cancel_left]
    exact Nat.lt_floor_add_one _
  have hmax := @mode n k r hr hn ((div_le_iff₀ hr).mp hkl.le)
    (((le_div_iff₀ hr).mp hku).trans (by linarith : (n : ℝ) ≤ n + 1))
  let z := (k.choose n : ℝ)
  have hz : 0 < z := by unfold z; exact_mod_cast Nat.choose_pos hn
  have hsum : (1+r)^k = ∑ j ∈ range (k+1), (k.choose j : ℝ) * r^j := by
    rw [add_comm, add_pow]
    exact sum_congr rfl fun j _ => by rw [one_pow]; ring
  have hp : (1+r)^k ≤ ((n : ℝ) + n / r + 1) * (z*r^n) := by
    rw [hsum]
    calc
      _ ≤ ∑ _j ∈ range (k+1), z*r^n :=
        sum_le_sum fun j hj => @hmax j (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = ((k : ℝ) + 1) * (z*r^n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx : z * (C*r^n-a n) ≤ C*(1+r)^k + V := by
    calc
      _ ≤ ∑ j ∈ range (k+1), (k.choose j : ℝ) * (C*r^j-a j) :=
        single_le_sum (f := fun j => (k.choose j : ℝ) * (C*r^j-a j))
          (fun j _ => mul_nonneg (by positivity) (sub_nonneg.mpr (ha j)))
          (mem_range.mpr (Nat.lt_succ_of_le hn))
      _ ≤ _ := by
        simp_rw [mul_sub, sum_sub_distrib]
        rw [hsum, mul_sum]
        simp_rw [show ∀ j : ℕ, (k.choose j : ℝ) * (C * r^j) =
          C * ((k.choose j : ℝ) * r^j) from fun j => by ring]
        linarith [hb k]
  have hmag : z * |a n| ≤ (C+V)*(1+r)^k := by
    have ho : 1 ≤ (1+r)^k := one_le_pow₀ (by linarith)
    have hd : z * r^n ≤ (1+r)^k := by
      rw [hsum]
      exact single_le_sum (f := fun j => (k.choose j : ℝ)*r^j)
        (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hn))
    rcases le_total 0 (a n) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_left (ha n) hz.le, mul_le_mul_of_nonneg_left hd hC,
        mul_nonneg hV (show 0 ≤ (1+r)^k by positivity)]
    · rw [abs_of_nonpos h]
      nlinarith [show 0 ≤ z*(C*r^n) by positivity, mul_le_mul_of_nonneg_left ho hV]
  apply le_of_mul_le_mul_left _ hz
  exact hmag.trans ((mul_le_mul_of_nonneg_left hp (add_nonneg hC hV)).trans_eq (by ring))

theorem moment_recovery (μ : Measure ℝ) (w : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hw : Integrable w μ)
    (hi : ∀ j : ℕ, Integrable (fun x => (-x)^j * w x) μ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (ha : ∀ j : ℕ, (∫ x, (-x)^j * w x ∂μ) ≤ C*r^j) (n : ℕ) :
    |∫ x, (-x)^n * w x ∂μ| ≤
      (C + ∫ x, |w x| ∂μ) * ((n : ℝ) + n / r + 1) * r^n :=
  recover hC (integral_nonneg fun _ => abs_nonneg _) hr ha (binomial_floor μ w hs hw hi) n

/-- On the first half unit beyond the endpoint, every nonnegative extra
spectral contribution can only decrease the half-shift statistic. -/
theorem half_shift_sign (μ : Measure ℝ) (w : ℝ → ℝ) (a : ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (1 : ℝ) (3/2))
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    (∫ x, 2 * Real.exp (-(4 * Real.pi * a) * x) * Real.cos (Real.pi * x) * w x ∂μ) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [hs, hw] with x hx hwx
  have hp := Real.pi_pos
  have h1 : 1 ≤ x := hx.1
  have h2 : x ≤ 3/2 := hx.2
  have hc : 0 ≤ Real.cos (Real.pi * x - Real.pi) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  rw [Real.cos_sub_pi] at hc
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (neg_nonneg.mp hc)) hwx

/-- Endpoint mass after subtracting the nonnegative GRH lower profile.
The comparison and integral values are explicit hypotheses. -/
theorem improved_mass {m u v b : ℝ} (hb : b = 3 / 4)
    (hpos : 0 ≤ (1 + 2*v) - ((u-v) + (u/2-v) + m))
    (hu : u = 4*b/Real.pi^2) (hv : v = b^2/Real.pi^2) :
    m ≤ 1 - 9 / (4 * Real.pi^2) := by
  have he : 1 + 2*v - ((u-v) + (u/2-v)) = 1 - 9 / (4 * Real.pi^2) := by
    rw [hu, hv, hb]
    field_simp
    <;> ring
  linarith

/-- On a common subsequence, a one-sided bound (allowing a vanishing
error for each fixed index) on actual finite arithmetic tests suffices.
The analytic identification of their limits is the hypothesis hlimit. -/
theorem arithmetic_recovery (T : ℕ → ℝ) (s : ℕ → Finset ℕ) (R : ℕ → ℕ)
    (χ : ℝ → ℝ) (μ : Measure ℝ) (w : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hw : Integrable w μ)
    (hi : ∀ j : ℕ, Integrable (fun x => (-x)^j * w x) μ)
    (hlimit : ∀ j : ℕ, Filter.Tendsto
      (fun m => arithmeticTest (s m) (T m) χ (R m) j) Filter.atTop
      (nhds (∫ x, (-x)^j * w x ∂μ)))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hupper : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop,
      arithmeticTest (s m) (T m) χ (R m) j ≤ C*r^j + ε) (n : ℕ) :
    |∫ x, (-x)^n * w x ∂μ| ≤
      (C + ∫ x, |w x| ∂μ) * ((n : ℝ) + n / r + 1) * r^n := by
  refine moment_recovery μ w hs hw hi hC hr (fun j => ?_) n
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (hlimit j) (hupper j ε hε)

end RiemannResearch.Analysis.AlternatingPairResidual
