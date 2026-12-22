import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.CalibratedMultiplicity
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.GaussianDistinctRootCollision
import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.MontgomeryCubeRootGap
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.MontgomeryPoisson
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Pareto Fourier inversion and the signed sum at the actual zeros

Source: the user-provided signed prime-ordinate criterion and the repository's
PrimeMultiplicity and CalibratedMultiplicity. Widths are divided differences,
so the proof only evaluates Dirichlet series in their absolute half-plane.
The strict lower bound on unbounded cutoffs is a separate obligation.
-/
noncomputable section
open Filter Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.ParetoMixed
open PrimeMultiplicity ActualZeroOrdinate OrdinateCollisionCertificate
open LiCriterion (NontrivialZero)

/-- The same divided differences as in PrimeMultiplicity.row. -/
def dd (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, a => f a
  | k+1, a => ((width (k+1))^2 * dd f k a - a^2 * dd f k (width (k+1))) /
      ((width (k+1))^2 - a^2)

def weight (k : ℕ) (a u : ℝ) := dd (fun b => b * Real.exp (-b * |u|)) k a

/-- Gamma and rational terms of the completed logarithmic derivative. -/
def background (a y : ℝ) := a * (Lfn (point a y)).re

/-- The real cosine term, including all proper prime powers through Λ. -/
def baseMode (a y : ℝ) (n : ℕ) : ℝ :=
  Λ n * (a * Real.exp (-(1 / 2 + a) * Real.log n)) * Real.cos (y * Real.log n)

/-- Absolutely convergent in the stated half-plane, independently of RH. -/
theorem mode_sum {a : ℝ} (ha : 1 / 2 < a) (y : ℝ) :
    HasSum (baseMode a y) (background a y - prime a y) := by
  have hs : HasSum (LSeries.term (fun n => (Λ n : ℂ)) (point a y))
      (LSeries (fun n => (Λ n : ℂ)) (point a y)) :=
    (prime_summable ha y).LSeriesHasSum
  rw [background, prime, Complex.sub_re, mul_sub, sub_sub_cancel]
  refine ((Complex.hasSum_re hs).mul_left a).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp [baseMode]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hr : ((Real.log n : ℂ) * -point a y).re = -(1 / 2 + a) * Real.log n := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      point, zero_mul, sub_zero]
    ring
  have hi : ((Real.log n : ℂ) * -point a y).im = -(y * Real.log n) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
      point, zero_mul, add_zero]
    ring
  rw [baseMode, LSeries.term_of_ne_zero hn, div_eq_mul_inv (Λ n : ℂ),
    ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), hlog,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_re, hr, hi, Real.cos_neg]
  ring
open MeasureTheory

theorem width_succ_lt (k : ℕ) : width (k + 1) < width k := by
  unfold width
  push_cast
  have ht : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

open MontgomeryPoisson in
private theorem laplace_cosine {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-a * |u|) * Real.cos (d * u)) ∧
    (∫ u : ℝ, Real.exp (-a * |u|) * Real.cos (d * u)) = 2 * a / (a ^ 2 + d ^ 2) := by
  let z := (d : ℂ) * Complex.I
  have hz : |z.re| < a := by simpa [z] using ha
  have hp (u : ℝ) : (feature a z u).re =
      Real.exp (-a * |u|) * Real.cos (d * u) := by
    simp [feature, z, Complex.exp_re, neg_mul, mul_comm u d]
  have hi := integrable_feature a z hz
  constructor
  · have h := hi.re
    change Integrable (fun u : ℝ => (feature a z u).re) at h
    simpa only [hp] using h
  · have h := integral_re hi
    change (∫ u : ℝ, (feature a z u).re) = (∫ u : ℝ, feature a z u).re at h
    have he : 2 * a / ((a : ℂ) ^ 2 - z ^ 2) =
        ((2 * a / (a ^ 2 + d ^ 2) : ℝ) : ℂ) := by
      unfold z
      push_cast
      simp only [mul_pow, Complex.I_sq]
      ring
    rw [integral_feature a z hz, he, Complex.ofReal_re] at h
    simpa only [hp] using h

/-- Exact inverse Fourier weight in the convention using the phase d * u.
The normalized density is weight / 2. -/
theorem weight_fourier (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < width k) (d : ℝ) :
    Integrable (fun u : ℝ => weight k a u * Real.cos (d * u)) ∧
    (∫ u : ℝ, weight k a u * Real.cos (d * u)) = 2 * (window k d * kernel a d) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨hi, he⟩ := laplace_cosine ha d
    simp only [weight, dd, window, one_mul, mul_assoc]
    refine ⟨hi.const_mul a, ?_⟩
    rw [integral_const_mul, he, kernel]
    ring
  | succ k ih =>
    let b := width (k + 1)
    have hbk : b < width k := width_succ_lt k
    have hpos : 0 < b := ha.trans hb
    have hden : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
    obtain ⟨hi, he⟩ := ih ha (hb.trans hbk)
    obtain ⟨hj, hf⟩ := ih hpos hbk
    have hs (u : ℝ) : weight (k + 1) a u * Real.cos (d * u) =
        (b ^ 2 * (weight k a u * Real.cos (d * u)) -
          a ^ 2 * (weight k b u * Real.cos (d * u))) / (b ^ 2 - a ^ 2) := by
      unfold weight
      rw [dd, div_mul_eq_mul_div, sub_mul, mul_assoc, mul_assoc (a ^ 2)]
    simp_rw [hs]
    refine ⟨((hi.const_mul (b ^ 2)).sub (hj.const_mul (a ^ 2))).div_const _, ?_⟩
    rw [integral_div, integral_sub (hi.const_mul (b ^ 2)) (hj.const_mul (a ^ 2)),
      integral_const_mul, integral_const_mul, he, hf, window]
    change _ = 2 * (window k d * kernel b d * kernel a d)
    unfold kernel
    field_simp
    ring

theorem weight_integrable (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < width k) :
    Integrable (weight k a) := by
  simpa only [zero_mul, Real.cos_zero, mul_one] using (weight_fourier k ha hb 0).1

/-- This power is the same for all widths. -/
def liftMode (k : ℕ) (a y : ℝ) (n : ℕ) : ℝ :=
  Λ n * Real.exp (-(Real.log n) / 2) * weight k a (Real.log n) * Real.cos (y * Real.log n)

theorem lift_sum (k : ℕ) {a : ℝ} (ha : 1 / 2 < a) (hb : a < width k) (y : ℝ) :
    HasSum (liftMode k a y) (dd (fun b => background b y) k a - row k a y) := by
  induction k generalizing a with
  | zero =>
    rw [row, dd]
    refine (mode_sum ha y).congr_fun ?_
    intro n
    have hn : 0 ≤ Real.log n := by
      by_cases h : n = 0
      · simp [h]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    unfold baseMode liftMode weight
    rw [dd, abs_of_nonneg hn, show -(1 / 2 + a) * Real.log n =
      -(Real.log n) / 2 + -a * Real.log n by ring, Real.exp_add]
    ring
  | succ k ih =>
    let b := width (k + 1)
    have hbk : b < width k := width_succ_lt k
    have h₁ := (ih ha (hb.trans hbk)).mul_left (b ^ 2)
    have h₂ := (ih (ha.trans hb) hbk).mul_left (a ^ 2)
    rw [row, dd]
    have he : (b ^ 2 * dd (fun c => background c y) k a -
          a ^ 2 * dd (fun c => background c y) k b) / (b ^ 2 - a ^ 2) -
        (b ^ 2 * row k a y - a ^ 2 * row k b y) / (b ^ 2 - a ^ 2) =
        (b ^ 2 * (dd (fun c => background c y) k a - row k a y) -
         a ^ 2 * (dd (fun c => background c y) k b - row k b y)) / (b ^ 2 - a ^ 2) := by ring
    unfold b at he
    rw [he]
    refine (((h₁.sub h₂).div_const _)).congr_fun ?_
    intro n
    simp only [liftMode, weight, dd, b]
    ring

/-- The cosine trace is a finite sum over *occurrences*. -/
def trace (T u : ℝ) : ℝ := realSum T fun z => Real.cos (z.im * u)

/-- Signed prime powers, including the full finite cosine trace. -/
def summand (k : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  Λ n * Real.exp (-(Real.log n) / 2) * weight k 1 (Real.log n) * trace T (Real.log n)

def M (k : ℕ) (T : ℝ) : ℝ := ∑' n : ℕ, summand k T n

def A (k : ℕ) (T : ℝ) : ℝ :=
  realSum T fun z => dd (fun b => background b z.im) k 1

/-- The sum runs over the actual cutoff on the outside and *all* zeros inside. -/
def energy (k : ℕ) (T : ℝ) : ℝ := realSum T fun z => row k 1 z.im

theorem mixed_sum (k : ℕ) (T : ℝ) : HasSum (summand k T) (A k T - energy k T) := by
  classical
  let f := fun z : ℂ => fun n : ℕ => (zeroMult z : ℝ) * liftMode k 1 z.im n
  let g := fun z : ℂ => (zeroMult z : ℝ) *
    (dd (fun b => background b z.im) k 1 - row k 1 z.im)
  have hs (s : Finset ℂ) : HasSum (fun n => ∑ z ∈ s, f z n) (∑ z ∈ s, g z) := by
    apply hasSum_sum
    intro z _
    exact (lift_sum k (by norm_num : (1 : ℝ) / 2 < 1)
      (width_bounds k).1 z.im).mul_left (zeroMult z : ℝ)
  have he : A k T - energy k T = ∑ z ∈ cutoff T, g z := by
    unfold A energy realSum
    rw [← Finset.sum_sub_distrib]
    simp only [g, mul_sub]
  rw [he]
  refine (hs (cutoff T)).congr_fun ?_
  intro n
  unfold summand trace realSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => by unfold f liftMode; ring)

theorem energy_eq (k : ℕ) (T : ℝ) : A k T - M k T = energy k T := by
  rw [M, (mixed_sum k T).tsum_eq]
  ring

/-- Equivalent finite sum over the half-plane prime readings. -/
theorem mixed_finite (k : ℕ) (T : ℝ) :
    M k T = realSum T (fun z => dd (fun a => background a z.im - prime a z.im) k 1) := by
  have aux (y : ℝ) (m : ℕ) (a : ℝ) : dd (fun c => background c y - prime c y) m a =
      dd (fun c => background c y) m a - row m a y := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih => rw [dd, dd, row, ih, ih]; ring
  rw [M, (mixed_sum k T).tsum_eq]
  simp only [aux, A, energy, realSum, mul_sub, Finset.sum_sub_distrib]

open ActualZeroCollisionCertificate

/-- The exact number of ordered pairs from repeated analytic roots. -/
def E (T : ℝ) := multiplicityExcess (cutoff T) zeroMult

def off (k : ℕ) (z : ℂ) (ρ : NontrivialZero) : ℝ :=
  if z.im = ρ.val.im then 0 else term k 1 z.im ρ

def G (k : ℕ) (T : ℝ) := realSum T fun z => ∑' ρ, off k z ρ

theorem off_nonneg (k : ℕ) (z : ℂ) (ρ : NontrivialZero) : 0 ≤ off k z ρ := by
  unfold off
  split
  · exact le_rfl
  · exact term_nonneg _ _ _ _

private theorem at_center (k : ℕ) : window k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := zero_lt_one.trans (width_bounds (k + 1)).1
    simp [window, ih, kernel, hp.ne']

private theorem same_im (rh : RiemannHypothesis) {z : ℂ} (hz : IsNontrivialZero z)
    (ρ : NontrivialZero) (he : z.im = ρ.val.im) : z = ρ.val :=
  Complex.ext ((RH_implies_on_line rh hz).trans (RH_implies_on_line rh ρ.property).symm) he

theorem off_sum (rh : RiemannHypothesis) (k : ℕ) {z : ℂ} (hz : IsNontrivialZero z) :
    HasSum (off k z) (row k 1 z.im - (zeroMult z : ℝ)) := by
  classical
  let p : NontrivialZero := ⟨z, hz⟩
  have hs := row_sum rh k (by norm_num : (1 : ℝ) / 2 < 1) (width_bounds k).1 z.im
  have hc : HasSum (fun ρ : NontrivialZero => if ρ = p then (zeroMult z : ℝ) else 0)
      (zeroMult z : ℝ) := hasSum_ite_eq p _
  refine (hs.sub hc).congr_fun ?_
  intro ρ
  by_cases hp : ρ = p
  · subst ρ
    simp only
    simp [off, term, p, at_center, kernel]
  · have ne : z.im ≠ ρ.val.im := fun h => hp (Subtype.ext (same_im rh hz ρ h).symm)
    simp [off, ne, hp]

theorem diagonal (rh : RiemannHypothesis) (T : ℝ) :
    actualCollision T = Zeta23.Ncount 0 T + E T := by
  rw [actualCollision_eq_rootDiagonal_add,
    distinctRootCollision_zero_of_critical (fun _ h => RH_implies_on_line rh (mem_cutoff.mp h).1),
    add_zero, multiplicityCollision_eq_count_add_excess, count_eq_sum]
  rfl

theorem diagonal_real (rh : RiemannHypothesis) (T : ℝ) :
    (actualCollision T : ℝ) = realSum T fun z => (zeroMult z : ℝ) := by
  rw [actualCollision_eq_rootDiagonal_add,
    distinctRootCollision_zero_of_critical (fun _ h => RH_implies_on_line rh (mem_cutoff.mp h).1),
    add_zero]
  simp only [multiplicityCollision, realSum, Nat.cast_sum, pow_two, Nat.cast_mul]

theorem energy_split (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    energy k T = (actualCollision T : ℝ) + G k T := by
  rw [diagonal_real rh]
  unfold energy G realSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  dsimp only
  rw [(off_sum rh k (mem_cutoff.mp hz).1).tsum_eq]
  ring

/-- Exact signed identity, including the full two-sided tail and ties. -/
theorem signed_split (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    M k T = A k T - (Zeta23.Ncount 0 T : ℝ) - (E T : ℝ) - G k T := by
  have he := energy_eq k T
  rw [energy_split rh, diagonal rh, Nat.cast_add] at he
  linarith

theorem G_nonneg (k : ℕ) (T : ℝ) : 0 ≤ G k T :=
  realSum_nonneg _ _ (fun z _ => tsum_nonneg (off_nonneg k z))

theorem energy_limit (rh : RiemannHypothesis) (T : ℝ) :
    Tendsto (fun k => energy k T) atTop (𝓝 (actualCollision T : ℝ)) := by
  rw [diagonal_real rh]
  unfold energy realSum
  refine tendsto_finsetSum _ fun z hz => ?_
  have hp := (mem_cutoff.mp hz).1
  have he : atom z.im = zeroMult z := by
    unfold atom
    let p : NontrivialZero := ⟨z, hp⟩
    rw [tsum_eq_single p, if_pos (show z.im = p.val.im from rfl)]
    intro ρ hρ
    exact if_neg (fun h => hρ (Subtype.ext (same_im rh hp ρ h).symm))
  have h := row_limit rh z.im
  rw [he] at h
  exact h.const_mul _

theorem G_limit (rh : RiemannHypothesis) (T : ℝ) :
    Tendsto (fun k => G k T) atTop (𝓝 0) := by
  have h := (energy_limit rh T).sub_const (actualCollision T : ℝ)
  simpa only [energy_split rh, add_sub_cancel_left, sub_self] using h

def Pass (k : ℕ) (T : ℝ) : Prop :=
  A k T - (Zeta23.Ncount 0 T : ℝ) - 2 < M k T

theorem pass_iff (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    Pass k T ↔ (E T : ℝ) + G k T < 2 := by
  rw [Pass, signed_split rh]
  constructor <;> intro h <;> linarith

theorem cutoff_iff (rh : RiemannHypothesis) (T : ℝ) :
    (∃ k, Pass k T) ↔ actualCollision T < Zeta23.Ncount 0 T + 2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h := (pass_iff rh k T).mp hk
    have h' : (E T : ℝ) < 2 := by linarith [G_nonneg k T]
    rw [diagonal rh]
    have hnat : E T < 2 := by exact_mod_cast h'
    omega
  · intro hc
    have h : (actualCollision T : ℝ) < (Zeta23.Ncount 0 T : ℝ) + 2 := by exact_mod_cast hc
    obtain ⟨k, hk⟩ := ((energy_limit rh T).eventually (gt_mem_nhds h)).exists
    exact ⟨k, by unfold Pass; linarith [energy_eq k T]⟩

theorem cofinal_iff (rh : RiemannHypothesis) :
    (∃ᶠ T : ℝ in atTop, ∃ k : ℕ, Pass k T) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  simp_rw [cutoff_iff rh]
  rw [WeightedHorizontalMultiplicity.collision_cofinal_iff, and_iff_right rh]

/-- A strict independent lower bound with a proportional error. The threshold
with absolute error two is smaller in energy and remains a separate problem. -/
theorem proportional_lower (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
      A k T - (13206893842 / 10000000000) * (Zeta23.Ncount 0 T : ℝ) < M k T := by
  filter_upwards [MontgomeryPositiveGap.collision_per_copy_of_RH rh, eventually_count_pos]
    with T ht hn
  rw [div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < Zeta23.Ncount 0 T)] at ht
  filter_upwards [(energy_limit rh T).eventually (gt_mem_nhds ht)] with k hk
  linarith [energy_eq k T]

/-- Separation from distinct ordinates. Equal ordinates are intentionally allowed. -/
def Separated (T δ : ℝ) : Prop :=
  ∀ z ∈ cutoff T, ∀ ρ : NontrivialZero, z.im ≠ ρ.val.im → δ ≤ |z.im - ρ.val.im|

private theorem min_positive (s : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d ∈ s, 0 < d → δ ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨δ, hδ, h1, hs⟩ := ih
    by_cases h : 0 < x
    · refine ⟨min δ x, lt_min hδ h, (min_le_left _ _).trans h1, ?_⟩
      intro d hd hp
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs _ hd hp)
    · refine ⟨δ, hδ, h1, ?_⟩
      intro d hd hp
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (h hp).elim
      · exact hs _ hd hp

/-- Only the finite list up to T+1 and distances to zero are needed. -/
theorem separation_exists (T : ℝ) : ∃ δ : ℝ, 0 < δ ∧ Separated T δ := by
  classical
  let s := (cutoff T).image Complex.im
  let t := ((cutoff T) ×ˢ (cutoff (T + 1))).image fun p => |p.1.im - p.2.im|
  obtain ⟨δ, hd, h1, hm⟩ := min_positive (s ∪ t)
  refine ⟨δ, hd, ?_⟩
  intro z hz ρ hne
  have hz' := mem_cutoff.mp hz
  rcases le_or_gt ρ.val.im 0 with h | h
  · have h2 := hm z.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)) hz'.2.1
    exact (show δ ≤ z.im - ρ.val.im by linarith).trans (le_abs_self _)
  rcases le_or_gt ρ.val.im (T + 1) with h' | h'
  · have hr : ρ.val ∈ cutoff (T + 1) := mem_cutoff.mpr ⟨ρ.property, h, h'⟩
    exact hm _ (Finset.mem_union_right s (Finset.mem_image.mpr
      ⟨(z, ρ.val), Finset.mem_product.mpr ⟨hz, hr⟩, rfl⟩)) (abs_pos.mpr (sub_ne_zero.mpr hne))
  · exact (show δ ≤ -(z.im - ρ.val.im) by linarith [hz'.2.2]).trans (neg_le_abs _)

def rate (δ : ℝ) := 4 / (4 + δ ^ 2)

theorem rate_bounds {δ : ℝ} (hδ : 0 < δ) : 0 < rate δ ∧ rate δ < 1 := by
  unfold rate
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos hδ])⟩

theorem G_step (rh : RiemannHypothesis) {T δ : ℝ} (sep : Separated T δ)
    (hδ : 0 < δ) (k : ℕ) : G (k + 1) T ≤ rate δ * G k T := by
  unfold G realSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  dsimp only
  rw [mul_left_comm (rate δ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs := (off_sum rh k (mem_cutoff.mp hz).1).summable
  have ht := (off_sum rh (k + 1) (mem_cutoff.mp hz).1).summable
  rw [← tsum_mul_left]
  refine ht.tsum_le_tsum ?_ (hs.mul_left (rate δ))
  intro ρ
  by_cases he : z.im = ρ.val.im
  · simp [off, he]
  let d := z.im - ρ.val.im
  have hd : δ ≤ |d| := sep z hz ρ he
  have hsq : δ ^ 2 ≤ d ^ 2 := by
    simpa using pow_le_pow_left₀ hδ.le hd 2
  have hw := width_bounds (k + 1)
  have hp : 0 < width (k + 1) := zero_lt_one.trans hw.1
  have hk : kernel (width (k + 1)) d ≤ rate δ := by
    rw [kernel, rate, div_le_div_iff₀ (by positivity) (by positivity)]
    have hl : width (k + 1) ^ 2 ≤ 4 := by nlinarith [hw.2]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg δ), hsq]
  simp only [off, if_neg he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (term_nonneg k 1 z.im ρ))
  unfold term d
  rw [window]
  ring

theorem G_bound (rh : RiemannHypothesis) {T δ : ℝ} (sep : Separated T δ)
    (hδ : 0 < δ) (k : ℕ) :
    G k T ≤ rate δ ^ k * (A 0 T - M 0 T - (Zeta23.Ncount 0 T : ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, signed_split rh]
    linarith [Nat.cast_nonneg (α := ℝ) (E T)]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (G_step rh sep hδ k).trans (mul_le_mul_of_nonneg_left ih (rate_bounds hδ).1.le)

/-- Lower and upper enclosures of the *integer* excess using two adjacent
signed prime readings. In particular the difference estimates only the tail. -/
theorem two_readings (rh : RiemannHypothesis) {T δ : ℝ} (sep : Separated T δ)
    (hδ : 0 < δ) (k : ℕ) :
    let D := fun j => A j T - M j T - (Zeta23.Ncount 0 T : ℝ)
    (D (k + 1) - rate δ * D k) / (1 - rate δ) ≤ (E T : ℝ) ∧
      (E T : ℝ) ≤ D (k + 1) := by
  intro D
  have he (j : ℕ) : D j = (E T : ℝ) + G j T := by
    unfold D
    rw [signed_split rh]
    ring
  rw [he, he, div_le_iff₀ (sub_pos.mpr (rate_bounds hδ).2)]
  constructor
  · linarith only [G_step rh sep hδ k]
  · exact le_add_of_nonneg_right (G_nonneg _ _)


/-- The measurable excess, including the unresolved off-diagonal mass. -/
def D (k : ℕ) (T : ℝ) := A k T - M k T - (Zeta23.Ncount 0 T : ℝ)

theorem D_eq (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    D k T = (E T : ℝ) + G k T := by
  rw [D, signed_split rh]
  ring

/-- Finite-scale bound with an explicit separation cost. -/
theorem proportional_explicit (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ, Separated T δ → 0 < δ → ∀ k : ℕ,
      A k T - (13206893842 / 10000000000) * (Zeta23.Ncount 0 T : ℝ) -
        rate δ ^ k * D 0 T < M k T := by
  filter_upwards [MontgomeryPositiveGap.collision_per_copy_of_RH rh, eventually_count_pos]
    with T ht hn
  rw [div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < Zeta23.Ncount 0 T)] at ht
  intro δ sep hd k
  rw [D]
  linarith only [ht, energy_eq k T, energy_split rh k T, G_bound rh sep hd k]

private theorem off_rec (k : ℕ) (z : ℂ) (ρ : NontrivialZero) :
    off k z ρ = off (k + 1) z ρ * (1 + (z.im - ρ.val.im) ^ 2 / width (k + 1) ^ 2) := by
  have hw : 0 < width (k + 1) := zero_lt_one.trans (width_bounds _).1
  by_cases he : z.im = ρ.val.im
  · simp [off, he]
  simp only [off, if_neg he, term, window, kernel]
  field_simp
  <;> ring

/-- Three consecutive signed readings with coefficients summing to one. -/
def combine (p q x y z : ℝ) := p * x + q * y + (1 - p - q) * z

private theorem combine_G (rh : RiemannHypothesis) (k : ℕ) (T p q : ℝ)
    (hp : ∀ z ∈ cutoff T, ∀ ρ : NontrivialZero,
      0 ≤ combine p q (off k z ρ) (off (k+1) z ρ) (off (k+2) z ρ)) :
    0 ≤ combine p q (G k T) (G (k+1) T) (G (k+2) T) := by
  unfold combine G realSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun z hz => ?_
  have hs (j : ℕ) : HasSum (off j z) (∑' ρ, off j z ρ) :=
    (off_sum rh j (mem_cutoff.mp hz).1).summable.hasSum
  have h := (((hs k).mul_left p).add ((hs (k+1)).mul_left q)).add
    ((hs (k+2)).mul_left (1 - p - q))
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (zeroMult z))
    (show 0 ≤ p * (∑' ρ, off k z ρ) + q * (∑' ρ, off (k+1) z ρ) +
      (1 - p - q) * (∑' ρ, off (k+2) z ρ) by
        rw [← h.tsum_eq]
        exact tsum_nonneg (hp z hz))
  dsimp only
  linarith only [h₀]

/-- First and second moments in squared gap on the off-diagonal. -/
def U (k : ℕ) (T : ℝ) :=
  width (k+2) ^ 2 * (D (k+1) T - D (k+2) T)

def V (k : ℕ) (T : ℝ) :=
  width (k+2) ^ 2 * (width (k+1) ^ 2 * (D k T - D (k+1) T) - U k T)

/-- A square filter can remove an arbitrary prescribed nonzero gap without
changing the diagonal. This estimate needs no separation hypothesis. -/
theorem square_upper (rh : RiemannHypothesis) (k : ℕ) (T c : ℝ) :
    (E T : ℝ) ≤ D (k+2) T - 2*c*U k T + c^2*V k T := by
  let a := width (k+1)
  let b := width (k+2)
  let p := c^2 * a^2 * b^2
  let q := -p - 2*c*b^2 - c^2*b^4
  have h := combine_G rh k T p q (by
    intro z _ ρ
    let x := (z.im - ρ.val.im)^2
    have ha : 0 < a := zero_lt_one.trans (width_bounds _).1
    have hb : 0 < b := zero_lt_one.trans (width_bounds _).1
    refine le_trans (mul_nonneg (off_nonneg (k+2) z ρ) (sq_nonneg (1-c*x))) (le_of_eq ?_)
    rw [off_rec k, off_rec (k+1)]
    change _ = combine p q (off (k+2) z ρ * (1 + x / b^2) * (1 + x / a^2))
      (off (k+2) z ρ * (1 + x / b^2)) (off (k+2) z ρ)
    unfold combine q p
    field_simp
    <;> ring)
  unfold combine q p b a at h
  simp only [V, U, D_eq rh]
  linarith only [h]

/-- Optimize the square using only the three readings. -/
theorem optimized_upper (rh : RiemannHypothesis) {k : ℕ} {T : ℝ} (hv : 0 < V k T) :
    (E T : ℝ) ≤ D (k+2) T - U k T ^ 2 / V k T := by
  refine (square_upper rh k T (U k T / V k T)).trans (le_of_eq ?_)
  field_simp
  <;> ring

theorem square_cofinal_iff (rh : RiemannHypothesis) :
    (∃ᶠ T : ℝ in atTop, ∃ k : ℕ, ∃ c : ℝ,
      D (k+2) T - 2*c*U k T + c^2*V k T < 2) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← cofinal_iff rh]
  constructor
  · intro hf
    refine hf.mono fun T h => ?_
    obtain ⟨k, c, hc⟩ := h
    have he : (E T : ℝ) < 2 := lt_of_le_of_lt (square_upper rh k T c) hc
    have hn : E T < 2 := by exact_mod_cast he
    apply (cutoff_iff rh T).mpr
    rw [diagonal rh]
    omega
  · intro hf
    refine hf.mono fun T h => ?_
    obtain ⟨k, hk⟩ := h
    have he := (pass_iff rh k T).mp hk
    obtain ⟨δ, hd, hsep⟩ := separation_exists T
    have hl (j : ℕ) : G (j+1) T ≤ G j T :=
      (G_step rh hsep hd j).trans (mul_le_of_le_one_left (G_nonneg _ _) (rate_bounds hd).2.le)
    refine ⟨k, 0, ?_⟩
    rw [D_eq rh]
    linarith only [hl k, hl (k+1), he]

/--
info: 'RiemannResearch.Analysis.ParetoMixed.weight_fourier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_fourier

/--
info: 'RiemannResearch.Analysis.ParetoMixed.signed_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_split

/--
info: 'RiemannResearch.Analysis.ParetoMixed.cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_iff

/--
info: 'RiemannResearch.Analysis.ParetoMixed.proportional_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms proportional_explicit

/--
info: 'RiemannResearch.Analysis.ParetoMixed.optimized_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimized_upper

/--
info: 'RiemannResearch.Analysis.ParetoMixed.square_cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_cofinal_iff


end RiemannResearch.Analysis.ParetoMixed
