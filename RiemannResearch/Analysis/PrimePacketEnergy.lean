import RiemannResearch.Analysis.MontgomeryCriticalTriangle
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered prime-power energy of the critical gap packet

Source: THEOREM_CATALOG_CRITICAL_TRIANGLE_20261222.md, the user's
second-moment question, and Carneiro and Chirre, Lemma 4,
https://arxiv.org/pdf/1702.04099#page=9 for the explicit formula convention.
The linear trace identities are analytic inputs. The cofinal upper bound
remains a separate arithmetic hypothesis.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy
open ActualZeroOrdinate

def rate : ℝ := Real.pi * (21/20)
def wave (x v : ℝ) := Real.cos (rate * x * v)
def kernel (t : ℝ) := 3/2 * (1-t^2)

/-- Convolution with the parabolic frequency density, written on a half interval. -/
def sweep (G : ℝ → ℝ) (v : ℝ) :=
  ∫ t in (0:ℝ)..1, kernel t * ((G (v+t) + G (v-t))/2)

theorem wave_cont (x : ℝ) : Continuous (wave x) := by unfold wave; fun_prop

private theorem sweep_int {G : ℝ → ℝ} (hc : Continuous G) (v : ℝ) :
    IntervalIntegrable (fun t => kernel t * ((G (v+t) + G (v-t))/2)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold kernel
  fun_prop

theorem sweep_add {G H : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H) :
    sweep (fun t => G t + H t) = fun v => sweep G v + sweep H v := by
  funext v
  unfold sweep
  rw [← intervalIntegral.integral_add (sweep_int hg v) (sweep_int hh v)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem sweep_scale (a : ℝ) (G : ℝ → ℝ) :
    sweep (fun t => a * G t) = fun v => a * sweep G v := by
  funext v
  unfold sweep
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem sweep_sum {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (G i)) :
    sweep (fun t => ∑ i ∈ s, G i t) = fun v => ∑ i ∈ s, sweep (G i) v := by
  funext v
  unfold sweep
  rw [← intervalIntegral.integral_finsetSum (fun i (_ : i ∈ s) => sweep_int (hc i) v)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]

theorem sweep_wave (x : ℝ) :
    sweep (wave x) = fun v => packet x * wave x v := by
  funext v
  unfold sweep packet wave rate kernel
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_add _ v t, mul_sub _ v t, Real.cos_add, Real.cos_sub]
  ring

@[simp] theorem packet_neg (x : ℝ) : packet (-x) = packet x := by
  unfold packet
  simp only [mul_neg, neg_mul, Real.cos_neg]

@[simp] theorem packet_at_zero : packet 0 = 1 := by
  unfold packet
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => t^2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num

def row (w x : ℕ → ℝ) (n : ℕ) (v : ℝ) :=
  2 * ∑ i ∈ Finset.range n, w i * wave (x i) v

def cell (a b x y : ℝ) (v : ℝ) :=
  2 * (a*b) * (wave (x-y) v + wave (x+y) v)

theorem row_square (w x : ℕ → ℝ) (n : ℕ) :
    (fun v => row w x n v ^ 2) =
      fun v => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        cell (w i) (w j) (x i) (x j) v := by
  funext v
  rw [row, mul_pow, pow_two (∑ i ∈ _, _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cell wave
  rw [mul_sub rate, mul_add rate, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  ring

theorem sweep_cell (a b x y : ℝ) :
    sweep (cell a b x y) = fun v =>
      2 * (a*b) * (packet (x-y) * wave (x-y) v + packet (x+y) * wave (x+y) v) := by
  unfold cell
  rw [sweep_scale, sweep_add (wave_cont _) (wave_cont _), sweep_wave, sweep_wave]

private theorem sweep_square (w x : ℕ → ℝ) (n : ℕ) :
    sweep (sweep (fun v => row w x n v ^ 2)) 0 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        2 * (w i*w j) * (packet (x i-x j)^2 + packet (x i+x j)^2) := by
  let G := fun i j => cell (w i) (w j) (x i) (x j)
  have hc (i j : ℕ) : Continuous (G i j) := by unfold G cell wave; fun_prop
  have hd (i j : ℕ) : Continuous (sweep (G i j)) := by
    unfold G
    rw [sweep_cell]
    unfold wave
    fun_prop
  have hex (F : ℕ → ℕ → ℝ → ℝ) (hf : ∀ i j, Continuous (F i j)) :
      sweep (fun v => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j v) =
        fun v => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, sweep (F i j) v := by
    rw [sweep_sum _ (fun i v => ∑ j ∈ Finset.range n, F i j v)
      (fun i => continuous_finsetSum _ fun j _ => hf i j)]
    simp_rw [fun i => sweep_sum (Finset.range n) (F i) (hf i)]
  rw [row_square, hex G hc, hex (fun i j => sweep (G i j)) hd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold G
  have hw (u : ℝ) : Continuous (fun v => packet u * wave u v) :=
    continuous_const.mul (wave_cont u)
  rw [sweep_cell, sweep_scale, sweep_add (hw _) (hw _),
    sweep_scale, sweep_scale, sweep_wave, sweep_wave]
  simp only [wave, mul_zero, Real.cos_zero]
  ring

def centered (G : ℝ → ℝ) (B : ℝ) := sweep (sweep (fun v => G v ^ 2)) 0 - B
def diagonal (w : ℕ → ℝ) (n : ℕ) := 2 * ∑ i ∈ Finset.range n, w i ^ 2

def direct (w x : ℕ → ℝ) (i j : ℕ) :=
  if i < j then w i * w j * packet (x j - x i) ^ 2 else 0

def reflected (w x : ℕ → ℝ) (i j : ℕ) :=
  w i * w j * packet (x i + x j) ^ 2

def block (k : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, k i j

/-- Distinct occurrence labels at identical height remain in the direct sum. -/
theorem centered_exact (w x : ℕ → ℝ) (n : ℕ) :
    centered (row w x n) (diagonal w n) =
      4 * block (direct w x) n + 2 * block (reflected w x) n := by
  have he (i j : ℕ) :
      2 * (w i*w j) * (packet (x i-x j)^2 + packet (x i+x j)^2) =
      (if j = i then 2*w i^2 else 0) + 2*direct w x i j + 2*direct w x j i +
        2*reflected w x i j := by
    unfold direct reflected
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (ne_of_gt h), if_pos h, if_neg (not_lt.mpr h.le),
        ← neg_sub (x j) (x i), packet_neg]
      ring
    · subst j
      simp
      ring
    · rw [if_neg (ne_of_lt h), if_neg (not_lt.mpr h.le), if_pos h]
      ring
  have hd : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if j = i then 2*w i^2 else (0 : ℝ)) = diagonal w n := by
    unfold diagonal
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  have hr : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, direct w x j i) =
      block (direct w x) n := Finset.sum_comm
  unfold centered
  rw [sweep_square]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hd,hr]
  unfold block
  ring

/-! ## Linear explicit formula and its second moment -/

/-- Normalization of the squared packet as a probability density. -/
def rho (x : ℝ) := packet x ^ 2 / (∫ t : ℝ, packet t ^ 2)

def heightWeight (T t : ℝ) :=
  ((∫ y in (-(T + Real.sqrt T))..(T + Real.sqrt T), rho (t-y)) /
    (∫ y in (-Real.sqrt T)..Real.sqrt T, rho y)) *
  ((Real.cosh (Real.log T) - Real.cos (2 * t * Real.log T)) / (Real.cosh (Real.log T) - 1))

def cosineTransform (U : ℝ → ℝ) (s : ℝ) :=
  ∫ t : ℝ, U t * Real.cos (2 * Real.pi * s * t)

def gammaDensity (t : ℝ) : ℝ :=
  ((logDeriv Complex.Gamma ((1 : ℂ)/4 + Complex.I * (t : ℂ)/2)).re - Real.log Real.pi) /
    (2 * Real.pi)

/-- For the specified weights the prime part has compact frequency support.
The sum is written over natural numbers, with the n=0 and n=1 terms zero. -/
def primeLine (U : ℝ → ℝ) (s : ℝ) :=
  (∫ t : ℝ, U t * Real.cos (2 * Real.pi * s * t) * gammaDensity t) -
  (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
    (cosineTransform U (s - Real.log n / (2 * Real.pi)) +
      cosineTransform U (s + Real.log n / (2 * Real.pi)))) / (2 * Real.pi)

def primeRow (T r v : ℝ) :=
  primeLine (heightWeight T) ((21/40) * v * (Real.log T / (2 * Real.pi)) / r)

def primeDiagonal (T : ℝ) := primeLine (fun t => heightWeight T t ^ 2) 0

/-- Two independent parabolic integrations implement the Fourier weight of
the squared packet. The argument r is in unfolded units. -/
def excess (T r : ℝ) := centered (primeRow T r) (primeDiagonal T)

/-- The prefix lists the actual occurrences, including all repetitions.
The two trace limits are linear in the underlying zero-counting measure.
Only positivity, the prefix and the linear identities are needed below. -/
structure LinearData (T r : ℝ) where
  w : ℕ → ℝ
  x : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  majorizes : ∀ i < Ncount 0 T, 1 ≤ w i
  prefix_eq : ∀ i < Ncount 0 T,
    x i = Real.log T / (2 * Real.pi) * cutoffOrdinate T i / r
  summable : Summable w
  first : ∀ v, Tendsto (fun n => row w x n v) atTop (𝓝 (primeRow T r v))
  squareWeight : Tendsto (diagonal w) atTop (𝓝 (primeDiagonal T))

theorem row_bound {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (x : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    |row w x n v| ≤ 2 * ∑' i, w i := by
  rw [row, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (hs.sum_le_tsum (Finset.range n) fun i _ => hw i))
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) (Real.abs_cos_le_one _)

private theorem sweep_cont {G : ℝ → ℝ} (hg : Continuous G) : Continuous (sweep G) := by
  let f (v t : ℝ) := kernel t * ((G (v+t) + G (v-t))/2)
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f kernel
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

private theorem basic_bound {G : ℝ → ℝ} {B : ℝ} (hb : ∀ u, |G u| ≤ B)
    (v t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖kernel t * ((G (v+t) + G (v-t))/2)‖ ≤ 2 * B := by
  obtain ⟨h0,h1⟩ := ht
  have hk : |kernel t| ≤ 2 := by
    unfold kernel
    rw [abs_le]
    constructor <;> nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul hk ?_ (by positivity) (by norm_num)
  have ha := (abs_add_le (G (v+t)) (G (v-t))).trans (add_le_add (hb _) (hb _))
  linarith

private theorem sweep_bound {G : ℝ → ℝ} {B : ℝ} (hb : ∀ u, |G u| ≤ B)
    (v : ℝ) : |sweep G v| ≤ 2 * B := by
  rw [← Real.norm_eq_abs, sweep]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => kernel t * ((G (v+t) + G (v-t))/2))
    (a := (0:ℝ)) (b := 1) (C := 2 * B) (fun t ht => basic_bound hb v t
      (by rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩))
  simpa using h

private theorem sweep_limit {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ n, Continuous (G n)) (hb : ∀ n u, |G n u| ≤ B)
    (hl : ∀ u, Tendsto (fun n => G n u) atTop (𝓝 (g u))) (v : ℝ) :
    Tendsto (fun n => sweep (G n) v) atTop (𝓝 (sweep g v)) := by
  unfold sweep
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2*B)
  · exact Eventually.of_forall fun n => (sweep_int (hc n) v).def'.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact basic_bound (hb n) v t ⟨ht.1.le,ht.2⟩
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro t _
    exact (((hl (v+t)).add (hl (v-t))).div_const 2).const_mul (kernel t)

theorem limit_exact {T r : ℝ} (d : LinearData T r) :
    Tendsto (fun n => 4 * block (direct d.w d.x) n + 2 * block (reflected d.w d.x) n)
      atTop (𝓝 (excess T r)) := by
  let G (n : ℕ) (v : ℝ) := row d.w d.x n v ^ 2
  have hc (n : ℕ) : Continuous (G n) := by unfold G row wave; fun_prop
  have hb (n : ℕ) (v : ℝ) : |G n v| ≤ (2 * ∑' i, d.w i) ^ 2 := by
    unfold G
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (row_bound d.nonneg d.summable d.x n v) 2
  have hl (u : ℝ) : Tendsto (fun n => G n u) atTop (𝓝 (primeRow T r u ^ 2)) :=
    (d.first u).pow 2
  have h' (v : ℝ) := sweep_limit hc hb hl v
  have h := sweep_limit (G := fun n => sweep (G n)) (fun n => sweep_cont (hc n))
    (fun n => sweep_bound (hb n)) h' 0
  apply (h.sub d.squareWeight).congr'
  exact Eventually.of_forall fun n => centered_exact d.w d.x n

theorem direct_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℕ → ℝ) (i j : ℕ) :
    0 ≤ direct w x i j := by
  unfold direct
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  · exact le_rfl

theorem block_mono {k : ℕ → ℕ → ℝ} (hk : ∀ i j, 0 ≤ k i j) : Monotone (block k) := by
  intro n m h
  refine le_trans (Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (f := k i)
      (fun j _ _ => hk i j))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => Finset.sum_nonneg fun j _ => hk i j

theorem direct_le {T r : ℝ} (d : LinearData T r) (n : ℕ) :
    4 * block (direct d.w d.x) n ≤ excess T r := by
  apply ge_of_tendsto (limit_exact d)
  filter_upwards [eventually_ge_atTop n] with m hnm
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left (block_mono (direct_nonneg d.nonneg d.x) hnm) (by norm_num)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (d.nonneg i) (d.nonneg j)) (sq_nonneg _))

theorem cover {T r : ℝ} (d : LinearData T r) :
    4 * (∑ j ∈ Finset.range (Ncount 0 T - 1), packet (scaledGap T r j) ^ 2) ≤ excess T r := by
  refine le_trans ?_ (direct_le d (Ncount 0 T))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold block
  have hh := direct_nonneg d.nonneg d.x
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le (Ncount 0 T) 1))
    (f := fun i => ∑ j ∈ Finset.range (Ncount 0 T), direct d.w d.x i j)
    (fun i _ _ => Finset.sum_nonneg fun j _ => hh i j))
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hi' : i+1 < Ncount 0 T := by omega
  refine le_trans ?_ (Finset.single_le_sum (f := direct d.w d.x i)
    (fun j _ => hh i j) (Finset.mem_range.mpr hi'))
  have he : d.x (i+1) - d.x i = scaledGap T r i := by
    rw [d.prefix_eq _ hi', d.prefix_eq _ (by omega), scaledGap, cutoffGap, mul_sub, sub_div]
  rw [direct, if_pos (Nat.lt_succ_self i), he]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (d.majorizes i (by omega)) (d.majorizes _ hi'))

theorem cofinal {s : ℝ → ℝ}
    (htrace : ∀ᶠ T in atTop, width T ≤ s T ∧ Nonempty (LinearData T (s T)))
    (hb : ∃ᶠ T in atTop, excess T (s T) ≤ 7 / 4) :
    Comparison ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  refine envelope_criterion (E := fun T => excess T (s T)) (s := s) ?_ hb
  filter_upwards [htrace] with T hT
  exact ⟨hT.1, cover hT.2.some⟩

/-- The intensity-free replacement of the unfolded width also has a
literal prime expression. -/
def widened (T : ℝ) :=
  (1 + 1 / Real.sqrt (Real.log T)) *
    (MontgomeryPositiveGap.unfoldedLength T) ^ (-(1:ℝ) / 3)

theorem at_prescribed_width
    (htrace : ∀ᶠ T in atTop, Nonempty (LinearData T (width T)))
    (hb : ∃ᶠ T in atTop, excess T (width T) ≤ 7 / 4) :
    Comparison ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 :=
  cofinal (s := width) (htrace.mono fun _ hd => ⟨le_rfl, hd⟩) hb

/-! ## Finite enclosures, retaining the diagonal correction -/

theorem packet_abs (x : ℝ) : |packet x| ≤ 1 := by
  have hh : |packet x| ≤ packet 0 := by
    unfold packet
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le
      (by norm_num : (0 : ℝ) ≤ 1) ?_ ((by fun_prop : Continuous (fun t : ℝ =>
        (3/2*(1-t^2)) * Real.cos ((Real.pi * (21/20) * 0) * t))).intervalIntegrable _ _)
    apply ae_of_all
    intro t ht
    obtain ⟨ha,hb⟩ := ht
    have hp : 0 ≤ 3/2*((1:ℝ)-t^2) := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_zero, zero_mul, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
  rwa [packet_at_zero] at hh

def complement (w x : ℕ → ℝ) (i j : ℕ) :=
  2 * (w i * w j) * (2 - (packet (x i-x j)^2 + packet (x i+x j)^2))

theorem complement_exact (w x : ℕ → ℝ) (n : ℕ) :
    centered (row w x n) (diagonal w n) + diagonal w n + block (complement w x) n =
    4 * (∑ i ∈ Finset.range n, w i)^2 := by
  rw [centered, sub_add_cancel, sweep_square, block, ← Finset.sum_add_distrib,
    pow_two (∑ i ∈ _, _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold complement
  ring

theorem complement_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℕ → ℝ) (i j : ℕ) :
    0 ≤ complement w x i j := by
  have hp (y : ℝ) : packet y ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (packet_abs y) 2
  exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hw i) (hw j)))
    (by linarith only [hp (x i - x j), hp (x i + x j)])

def partialEnergy (w x : ℕ → ℝ) (n : ℕ) := centered (row w x n) (diagonal w n)

theorem partial_mono {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℕ → ℝ) :
    Monotone (partialEnergy w x) := by
  intro n m hn
  unfold partialEnergy
  rw [centered_exact, centered_exact]
  have hr (i j : ℕ) : 0 ≤ reflected w x i j :=
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (block_mono (direct_nonneg hw x) hn) (by norm_num))
    (mul_le_mul_of_nonneg_left (block_mono hr hn) (by norm_num))

theorem tendsto_partial {T r : ℝ} (d : LinearData T r) :
    Tendsto (partialEnergy d.w d.x) atTop (𝓝 (excess T r)) := by
  apply (limit_exact d).congr'
  exact Eventually.of_forall fun n => (centered_exact d.w d.x n).symm

theorem partial_le {T r : ℝ} (d : LinearData T r) (n : ℕ) :
    partialEnergy d.w d.x n ≤ excess T r := by
  apply ge_of_tendsto (tendsto_partial d)
  exact (eventually_ge_atTop n).mono fun _ h => partial_mono d.nonneg d.x h

theorem finite_iff {T r C : ℝ} (d : LinearData T r) :
    excess T r ≤ C ↔ ∀ n, partialEnergy d.w d.x n ≤ C := by
  constructor
  · exact fun h n => (partial_le d n).trans h
  · exact fun h => le_of_tendsto (tendsto_partial d) (Eventually.of_forall h)

/-- The two masses are the full and truncated sums of positive-height
weights. The omitted diagonal contributes with a minus sign. -/
theorem upper_enclosure {T r : ℝ} (d : LinearData T r) (n : ℕ) :
    excess T r ≤ partialEnergy d.w d.x n +
      4 * ((∑' i, d.w i)^2 - (∑ i ∈ Finset.range n, d.w i)^2) -
      (primeDiagonal T - diagonal d.w n) := by
  have h := (((tendsto_partial d).add d.squareWeight).sub
    ((d.summable.tendsto_sum_tsum_nat.pow 2).const_mul 4))
  have hle : excess T r + primeDiagonal T - 4*(∑' i, d.w i)^2 ≤
      -(block (complement d.w d.x) n) := by
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop n] with m hm
    have hmono := block_mono (complement_nonneg d.nonneg d.x) hm
    change partialEnergy d.w d.x m + diagonal d.w m -
      4 * (∑ i ∈ Finset.range m, d.w i)^2 ≤ _
    unfold partialEnergy
    linarith only [hmono, complement_exact d.w d.x m]
  unfold partialEnergy
  linarith only [hle, complement_exact d.w d.x n]

/-- Keeping both signs and both orientations gives a strict threshold
of four for simplicity alone. -/
theorem strict_four {T r : ℝ} (d : LinearData T r) (ht : 1 < T) (hr : 0 < r)
    (hb : excess T r < 4) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  apply excludes_ties (r := r)
  linarith only [Z_le_packet packet_lower ht hr, cover d, hb]

theorem global_strict_four {s : ℝ → ℝ}
    (htrace : ∀ᶠ T in atTop, 0 < s T ∧ Nonempty (LinearData T (s T)))
    (hb : ∃ᶠ T in atTop, excess T (s T) < 4) :
    RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro X z hz
  obtain ⟨T, hE, ⟨hr,hd⟩, ht, hX⟩ := (hb.and_eventually
    (htrace.and ((eventually_gt_atTop (1 : ℝ)).and (eventually_ge_atTop X)))).exists
  obtain ⟨ha,hp,he⟩ := mem_cutoff.mp hz
  exact strict_four hd.some ht hr hE z (mem_cutoff.mpr ⟨ha,hp,he.trans hX⟩)

/-! ## The first moment and a uniform perturbation estimate -/

def packetMean (G : ℝ → ℝ) : ℝ := sweep (sweep G) 0

theorem packetMean_add {G H : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H) :
    packetMean (fun u => G u + H u) = packetMean G + packetMean H := by
  unfold packetMean
  rw [sweep_add hg hh, sweep_add (sweep_cont hg) (sweep_cont hh)]

theorem packetMean_const (c : ℝ) : packetMean (fun _ => c) = c := by
  have hw : (fun _ : ℝ => c) = fun u => c * wave 0 u := by
    funext u
    simp [wave]
  unfold packetMean
  rw [hw,sweep_scale,sweep_scale,sweep_wave]
  simp only [packet_at_zero, one_mul]
  rw [sweep_wave]
  simp [wave]

theorem packetMean_bound {G : ℝ → ℝ} {B : ℝ} (hb : ∀ u, |G u| ≤ B) :
    |packetMean G| ≤ 4 * B := by
  have h := sweep_bound (sweep_bound hb) 0
  unfold packetMean
  linarith

theorem packetMean_row (w x : ℕ → ℝ) (n : ℕ) :
    packetMean (row w x n) = 2 * ∑ i ∈ Finset.range n, w i * packet (x i)^2 := by
  let G := fun i u => w i * wave (x i) u
  have hc (i : ℕ) : Continuous (G i) := continuous_const.mul (wave_cont _)
  change packetMean (fun u => 2 * ∑ i ∈ Finset.range n, G i u) = _
  unfold packetMean
  rw [sweep_scale,sweep_scale,sweep_sum _ G hc,
    sweep_sum _ (fun i => sweep (G i)) (fun i => sweep_cont (hc i))]
  refine congrArg (fun t : ℝ => 2 * t) (Finset.sum_congr rfl fun i _ => ?_)
  unfold G
  rw [sweep_scale,sweep_scale,sweep_wave,sweep_scale,sweep_wave]
  simp only [wave,mul_zero,Real.cos_zero]
  ring

theorem firstMoment_limit {T r : ℝ} (d : LinearData T r) :
    Tendsto (fun n => 2 * ∑ i ∈ Finset.range n, d.w i * packet (d.x i)^2)
      atTop (𝓝 (packetMean (primeRow T r))) := by
  have hc (n : ℕ) : Continuous (row d.w d.x n) := by unfold row wave; fun_prop
  have hb := row_bound d.nonneg d.summable d.x
  have h := sweep_limit (G := fun n => sweep (row d.w d.x n))
    (fun n => sweep_cont (hc n)) (fun n => sweep_bound (hb n))
    (sweep_limit hc hb d.first) 0
  exact h.congr' (Eventually.of_forall fun n => packetMean_row d.w d.x n)

theorem firstMoment_nonneg {T r : ℝ} (d : LinearData T r) :
    0 ≤ packetMean (primeRow T r) := by
  apply ge_of_tendsto (firstMoment_limit d)
  exact Eventually.of_forall fun n => mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg i) (sq_nonneg _))

theorem primeRow_bound {T r : ℝ} (d : LinearData T r) (v : ℝ) :
    |primeRow T r v| ≤ 2 * ∑' i, d.w i :=
  le_of_tendsto (d.first v).abs (Eventually.of_forall fun n =>
    row_bound d.nonneg d.summable d.x n v)

theorem shifted_square {G : ℝ → ℝ} (hg : Continuous G) (B : ℝ) :
    centered (fun v => G v + 1/2) B = centered G B + packetMean G + 1/4 := by
  have he : (fun v => (G v + 1/2)^2) = fun v => (G v ^ 2 + G v) + 1/4 := by
    funext v
    ring
  change packetMean (fun v => (G v + 1/2)^2) - B =
    packetMean (fun v => G v^2) - B + packetMean G + 1/4
  have h1 : Continuous (fun v => G v ^ 2 + G v) := by fun_prop
  have h2 : Continuous (fun v => G v ^ 2) := by fun_prop
  have h3 : Continuous (fun _ : ℝ => (1:ℝ)/4) := continuous_const
  rw [he,packetMean_add h1 h3,packetMean_const,
    packetMean_add h2 hg]
  ring

/-- Stability of the centered square. No factor involving the diagonal enters. -/
theorem centered_change {G H : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H)
    {M η : ℝ} (hm : ∀ u, |G u| ≤ M) (he : ∀ u, |H u - G u| ≤ η) (B : ℝ) :
    |centered H B - centered G B| ≤ 4 * (η * (2*M + η)) := by
  let R := fun u => H u ^ 2 - G u ^ 2
  have hb (u : ℝ) : |R u| ≤ η * (2*M + η) := by
    unfold R
    rw [sq_sub_sq,abs_mul,mul_comm |H u + G u|]
    refine mul_le_mul (he u) ?_ (abs_nonneg _) ((abs_nonneg _).trans (he u))
    have h := abs_add_le (H u - G u) (G u + G u)
    rw [show H u - G u + (G u + G u) = H u + G u by ring] at h
    linarith [abs_add_le (G u) (G u),he u,hm u]
  have hr : Continuous R := (hh.pow 2).sub (hg.pow 2)
  have ha := packetMean_add hr (show Continuous (fun u => G u ^ 2) by fun_prop)
  have hx : (fun u => R u + G u ^ 2) = fun u => H u ^ 2 := by
    funext u
    exact sub_add_cancel _ _
  rw [hx] at ha
  change |packetMean (fun u => H u ^ 2) - B - (packetMean (fun u => G u ^ 2) - B)| ≤ _
  rw [ha, sub_sub_sub_cancel_right, add_sub_cancel_right]
  exact packetMean_bound hb

end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy
