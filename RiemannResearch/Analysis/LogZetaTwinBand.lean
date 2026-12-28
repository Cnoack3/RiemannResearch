import RiemannResearch.Analysis.MidpointDetector
import RiemannResearch.Analysis.JumpDropRatio
import RiemannResearch.Analysis.JumpHarmonics
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A signed correlation of a finite log-zeta band

Mixed papers 4630 and 4640. We use the Euler logarithm coefficients
on a finite interval and remove proper powers before taking the square.
The support endpoints of the Fourier window exclude both the diagonal
and every prime gap at least four. The critical-line weighting of the
finite polynomial makes no assertion about convergence there.

For comparison, Lugar, Milinovich and Quesada-Herrera, arXiv:2211.14918,
Theorem 1.3.3, display a diagonal prime term in the log-zeta increment
variance under RH. No estimate from that paper is used as an input.
-/

noncomputable section
open Finset Filter ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction ComplexConjugate Topology
namespace RiemannResearch.Analysis.LogZetaTwinBand
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open SignedJumpRigidity TentSpectralPairing TwinPowerTransfer
open CalibratedTwins (Twins count count_iff)

def coeff (n : ℕ) : ℝ := Λ n / Real.log n

/-- This identifies the Dirichlet logarithm in its domain of convergence. -/
theorem euler_log {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n => (coeff n : ℂ)) s) = riemannZeta s := by
  simpa only [coeff,Complex.ofReal_div] using riemannZeta_eq_exp_LSeries hs

def Proper (n : ℕ) := ∃ a k : ℕ, 2 ≤ k ∧ a ^ k = n

open scoped Classical in
def weight (n : ℕ) : ℝ := if Proper n then 0 else coeff n / Real.sqrt n

theorem weight_eq (n : ℕ) : weight n = if n.Prime then 1 / Real.sqrt n else 0 := by
  classical
  unfold weight
  by_cases hp : n.Prime
  · have hw : ¬ Proper n := by
      rintro ⟨a,k,hk,he⟩
      exact Nat.Prime.not_prime_pow hk (he.symm ▸ hp : (a^k).Prime)
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [if_neg hw,if_pos hp,coeff,vonMangoldt_apply_prime hp,div_self hl.ne']
  rw [if_neg hp]
  split
  · rfl
  next hw =>
    have hn : ¬ IsPrimePow n := by
      intro h
      obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff n).mp h
      by_cases h1 : k = 1
      · rw [h1,pow_one] at he
        exact hp (he ▸ ha)
      exact hw ⟨a,k,by omega,he⟩
    simp [coeff,vonMangoldt_eq_zero_iff.mpr hn]

def window (X : ℕ) := Ioc X (2*X+2)

def freq (X n : ℕ) : ℝ := (2 * (X:ℝ) + 2) * Real.log n

def poly (X : ℕ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ window X, (weight n : ℂ) * wave ξ (freq X n)

def energy (X : ℕ) (ξ : ℝ) : ℂ :=
  ((‖poly X ξ‖ ^ 2 : ℝ) : ℂ) * (wave ξ (-3) * (density ξ : ℂ))

def correlation (X : ℕ) : ℝ := (∫ ξ, energy X ξ).re

def gap (X p r : ℕ) := freq X r - freq X p - 1

def contribution (X p r : ℕ) := weight p * weight r * plateau (gap X p r)

private def productTerm (X p r : ℕ) (ξ : ℝ) : ℂ :=
  ((weight p * weight r : ℝ) : ℂ) *
    (wave ξ (gap X p r - 2) * (density ξ : ℂ))

private theorem expand (X : ℕ) (ξ : ℝ) :
    energy X ξ = ∑ p ∈ window X, ∑ r ∈ window X, productTerm X p r ξ := by
  rw [energy,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm (poly X ξ)]
  unfold poly
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have he : gap X p r - 2 = -freq X p + freq X r + (-3) := by unfold gap; ring
  rw [map_mul,Complex.conj_ofReal,wave_conj,productTerm,he,← wave_add,← wave_add,
    Complex.ofReal_mul]
  ring

/-- Exact signed Fourier extraction. The expansion is over all integers in
the enlarged block. The two weights enforce the prime Euler terms. -/
theorem integral_eq (X : ℕ) :
    Integrable (energy X) ∧ correlation X =
      ∑ p ∈ window X, ∑ r ∈ window X, contribution X p r := by
  have hi (p r : ℕ) : Integrable (productTerm X p r) :=
    (inversion (gap X p r)).1.const_mul ((weight p * weight r : ℝ) : ℂ)
  have hj (p : ℕ) : Integrable (fun ξ => ∑ r ∈ window X, productTerm X p r ξ) :=
    integrable_finsetSum _ (fun r _ => hi p r)
  have he (p : ℕ) : (∫ ξ, ∑ r ∈ window X, productTerm X p r ξ) =
      ((∑ r ∈ window X, contribution X p r : ℝ) : ℂ) := by
    rw [integral_finsetSum _ (fun r _ => hi p r),Complex.ofReal_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold productTerm contribution
    rw [integral_const_mul,(inversion _).2]
    simp only [Complex.ofReal_mul]
  have hf : energy X = fun ξ => ∑ p ∈ window X, ∑ r ∈ window X, productTerm X p r ξ :=
    funext (expand X)
  unfold correlation
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun p _ => hj p),?_⟩
  rw [integral_finsetSum _ (fun p _ => hj p)]
  simp only [he,← Complex.ofReal_sum,Complex.ofReal_re]

private theorem open_window (x : ℝ) :
    0 < plateau x ↔ 1 < x ∧ x < 3 := by
  rw [plateau,lt_min_iff,lt_max_iff]
  constructor
  · rintro ⟨_,h | h⟩
    · exact (lt_irrefl _ h).elim
    constructor <;> linarith [le_abs_self (x - 2),neg_le_abs (x - 2)]
  · rintro ⟨h1,h2⟩
    have ha : |x-2| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact ⟨by norm_num,Or.inr (by linarith)⟩

/-- Even the diagonal of the prime band is removed. -/
theorem diagonal (X n : ℕ) : contribution X n n = 0 := by
  norm_num [contribution,gap,plateau]

private theorem log_gap {p r : ℝ} (hp : 0 < p) (h : p < r) :
    1 - p/r < Real.log r - Real.log p ∧ Real.log r - Real.log p < r/p - 1 := by
  have hr := hp.trans h
  have hl := Real.log_lt_sub_one_of_pos (div_pos hp hr) ((div_lt_one hr).mpr h).ne
  have hu := Real.log_lt_sub_one_of_pos (div_pos hr hp) ((one_lt_div hp).mpr h).ne'
  rw [Real.log_div hp.ne' hr.ne'] at hl
  rw [Real.log_div hr.ne' hp.ne'] at hu
  exact ⟨by linarith,hu⟩

private theorem gap_test {X p r : ℕ} (hx : 3 ≤ X)
    (hp : p ∈ window X) (hr : r ∈ window X) (hhp : p.Prime) (hhr : r.Prime) :
    0 < plateau (gap X p r) ↔ r = p+2 := by
  obtain ⟨hp1,hp2⟩ := mem_Ioc.mp hp
  obtain ⟨hr1,hr2⟩ := mem_Ioc.mp hr
  have hp0 : (0:ℝ) < p := by exact_mod_cast hhp.pos
  have hr0 : (0:ℝ) < r := by exact_mod_cast hhr.pos
  have hm : (r:ℝ) ≤ 2 * X + 2 := by exact_mod_cast hr2
  have hn : (X:ℝ) + 1 ≤ p := by exact_mod_cast (show X+1 ≤ p by omega)
  rw [open_window,gap,freq,freq,← mul_sub]
  by_cases h : p < r
  · obtain ⟨hl,hu⟩ := log_gap hp0 (by exact_mod_cast h : (p:ℝ) < r)
    have hpos : 0 < Real.log r - Real.log p :=
      sub_pos.mpr (Real.log_lt_log hp0 (by exact_mod_cast h))
    have hlow : (r:ℝ)-p < (2*X+2:ℝ)*(Real.log r-Real.log p) := by
      have he := mul_lt_mul_of_pos_left hl hr0
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hr0.ne'] at he
      exact he.trans_le (mul_le_mul_of_nonneg_right hm hpos.le)
    have hhigh : (2*X+2:ℝ)*(Real.log r-Real.log p) < 2*((r:ℝ)-p) := by
      have he := mul_lt_mul_of_pos_left hu hp0
      rw [mul_sub _ _ 1,mul_one,mul_div_cancel₀ _ hp0.ne'] at he
      linarith only [he,mul_le_mul_of_nonneg_right hn hpos.le]
    constructor
    · intro hh
      have hrp : r < p + 4 := by
        exact_mod_cast (show (r:ℝ) < p + 4 by linarith)
      have := hhp.eq_two_or_odd
      have := hhr.eq_two_or_odd
      omega
    · intro he
      have hh : (r:ℝ) = p + 2 := by exact_mod_cast he
      constructor <;> linarith
  have hl := sub_nonpos.mpr (Real.log_le_log hr0 (by exact_mod_cast Nat.le_of_not_gt h :
    (r:ℝ) ≤ p))
  have hne := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2*X+2) hl
  constructor
  · intro hh
    linarith
  · intro hh
    omega

private theorem term_nn (X p r : ℕ) : 0 ≤ contribution X p r := by
  have hw (n : ℕ) : 0 ≤ weight n := by
    rw [weight_eq]
    split <;> positivity
  exact mul_nonneg (mul_nonneg (hw _) (hw _))
    (le_min zero_le_one (le_max_left _ _))

theorem term_pos {X p r : ℕ} (hx : 3 ≤ X) (hp : p ∈ window X) (hr : r ∈ window X) :
    0 < contribution X p r ↔ p.Prime ∧ r.Prime ∧ r = p + 2 := by
  rw [contribution,weight_eq,weight_eq]
  by_cases h1 : p.Prime
  · by_cases h2 : r.Prime
    · have hp' := h1.pos
      have hr' := h2.pos
      rw [if_pos h1,if_pos h2,mul_pos_iff_of_pos_left (by positivity),gap_test hx hp hr h1 h2]
      simp [h1,h2]
    simp [h2]
  simp [h1]

/-- There is no endpoint loss. The last possible start in the original block
contributes with its right endpoint in the enlarged window. -/
theorem positive_iff {X : ℕ} (hx : 3 ≤ X) :
    0 < correlation X ↔ 0 < count (block X) := by
  rw [(integral_eq X).2, sum_pos_iff_of_nonneg
    (fun p _ => sum_nonneg fun r _ => term_nn X p r)]
  change _ ↔ 0 < ((block X).filter (fun p => p.Prime ∧ (p + 2).Prime)).card
  rw [card_pos]
  constructor
  · rintro ⟨p,hp,hs⟩
    obtain ⟨r,hr,ht⟩ := (sum_pos_iff_of_nonneg (fun r _ => term_nn X p r)).mp hs
    obtain ⟨h1,h2,rfl⟩ := (term_pos hx hp hr).mp ht
    have hl := (mem_Ioc.mp hp).1
    have hu := (mem_Ioc.mp hr).2
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,h1,h2⟩⟩
  rintro ⟨p,hp⟩
  obtain ⟨hb,h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have hp' : p ∈ window X := mem_Ioc.mpr ⟨hl,by omega⟩
  have hr : p + 2 ∈ window X := mem_Ioc.mpr ⟨by omega,by omega⟩
  refine ⟨p,hp',(sum_pos_iff_of_nonneg (fun r _ => term_nn X p r)).mpr ?_⟩
  exact ⟨p+2,hr,(term_pos hx hp' hr).mpr ⟨h1,h2,rfl⟩⟩

open JumpHarmonics JumpDropRatio

/-- The signed quadratic statistic and the original threshold agree for the
same X. The finite polynomial was defined independently of the contours. -/
theorem transfer (grh : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      let K := order X
      let F := moments X K (delta grh χ j)
      (0 < correlation X ↔ 0 < signedDrop X K F) ∧
      (0 < correlation X ↔ 1 / (16 * (K:ℝ) * X)^2 < dropAt K (8*K) F) := by
  filter_upwards [decision grh χ,enough_room,eventually_ge_atTop q] with X hd h hq
  filter_upwards [hd,hit_iff grh χ h (by omega)] with j hj hh
  have he := (positive_iff (X := X) (by have := h.hx; omega)).trans hh.symm
  exact ⟨he.trans hj.2.2.symm,(he.trans hj.2.2.symm).trans hj.2.1⟩

theorem cofinal_iff : Twins ↔ ∃ᶠ X : ℕ in atTop, 0 < correlation X := by
  rw [← count_iff block_covers]
  constructor
  · exact fun h => (h.and_eventually (eventually_ge_atTop 3)).mono fun _ hx =>
      (positive_iff hx.2).mpr hx.1
  · exact fun h => (h.and_eventually (eventually_ge_atTop 3)).mono fun _ hx =>
      (positive_iff hx.2).mp hx.1

/-! ### Recover the polynomial from actual vertical values of the Euler logarithm -/

def line (H ξ : ℝ) : ℂ := 2 + ((2 * Real.pi * ξ * H : ℝ) : ℂ) * Complex.I

def logged (H ξ : ℝ) : ℂ := LSeries (fun n => (coeff n : ℂ)) (line H ξ)

theorem vertical (H ξ : ℝ) :
    Complex.exp (logged H ξ) = riemannZeta (line H ξ) ∧
    (logged H ξ).re = Real.log ‖riemannZeta (line H ξ)‖ := by
  have h : Complex.exp (logged H ξ) = riemannZeta (line H ξ) :=
    euler_log (by simp [line])
  exact ⟨h,by rw [← h,Complex.norm_exp,Real.log_exp]⟩

private def atom (m : ℕ) := LSeries.term (fun n => (coeff n : ℂ)) 2 m

private theorem atom_sum : Summable (fun m => ‖atom m‖) := by
  have ht : LSeriesSummable (fun n => (coeff n : ℂ)) 2 := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ (by norm_num)
    intro n hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Complex.norm_real,Real.norm_eq_abs,coeff,abs_of_nonneg
      (div_nonneg vonMangoldt_nonneg hl)]
    exact div_le_one_of_le₀ vonMangoldt_le_log hl
  exact (show Summable (fun n => atom n) from ht).norm

private theorem vertical_series (H ξ : ℝ) :
    logged H ξ = ∑' m : ℕ, atom m * wave ξ (-(H * Real.log m)) := by
  unfold logged LSeries
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · simp [hm,atom]
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have hlog : Complex.log (m:ℂ) = (Real.log m : ℂ) := by
    simp
  rw [atom,LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hm,
    line,Complex.cpow_add _ _ hn,Complex.cpow_def_of_ne_zero hn
      (((2 * Real.pi * ξ * H : ℝ) : ℂ) * Complex.I),hlog,wave]
  have he : ((2 * Real.pi * ξ * -(H * Real.log m) : ℝ) : ℂ) * Complex.I =
      -((Real.log m:ℂ) * (((2 * Real.pi * ξ * H:ℝ):ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [he,Complex.exp_neg,div_mul_eq_div_div,div_eq_mul_inv _ (Complex.exp _)]

private def modulated (x : ℝ) (ξ : ℝ) := wave ξ x * (density ξ : ℂ)

private theorem modulated_int (x : ℝ) : Integrable (modulated x) ∧
    (∫ ξ, modulated x ξ) = (plateau (x+2) : ℂ) := by
  have hi := inversion (x + 2)
  rw [add_sub_cancel_right] at hi
  exact hi

private theorem isolate {n m : ℕ} {H : ℝ} (hn : 2 ≤ n) (hu : (n : ℝ) + 1 ≤ H)
    (hm : m ≠ 0) (hne : m ≠ n) :
    plateau (-(H * Real.log m) + H * Real.log n + 2) = 0 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have h : 1 ≤ |-(H * Real.log m) + H * Real.log n| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have ht : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m + 1 ≤ n from h)
      have hl := (log_gap hm0 (by exact_mod_cast h : (m:ℝ) < n)).1
      have hp := mul_lt_mul_of_pos_left hl hn0
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hn0.ne'] at hp
      have he := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ H by linarith)
        (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h.le : (m:ℝ) ≤ n)))
      exact le_trans (by linarith) (le_abs_self _)
    · have ht : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m from h)
      have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
      have hl := (log_gap hn0 (by linarith : (n:ℝ) < (n : ℝ) + 1)).1
      have hp := mul_lt_mul_of_pos_left hl hn1
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hn1.ne'] at hp
      have he := mul_le_mul_of_nonneg_right hu
        (sub_nonneg.mpr (Real.log_le_log hn0 (by linarith : (n:ℝ) ≤ (n : ℝ) + 1)))
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_log hn1 ht) (show 0 ≤ H by linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  unfold plateau
  rw [add_sub_cancel_right, max_eq_left (by linarith),min_eq_right (by norm_num)]

/-- Frequency projection on the line Re s = 2. -/
def sample (H : ℝ) (n : ℕ) : ℂ :=
  ∫ ξ : ℝ, logged H ξ * (wave ξ (H * Real.log n) * (density ξ : ℂ))

theorem sample_coeff {H : ℝ} {n : ℕ} (hn : 2 ≤ n) (hu : (n : ℝ) + 1 ≤ H) :
    sample H n * (n:ℂ)^2 = (coeff n : ℂ) := by
  let x (m : ℕ) := -(H * Real.log m) + H * Real.log n
  let f (m : ℕ) (ξ : ℝ) := atom m * modulated (x m) ξ
  have hfi (m : ℕ) : Integrable (f m) := (modulated_int (x m)).1.const_mul (atom m)
  have hfs : Summable (fun m => ∫ ξ : ℝ, ‖f m ξ‖) := by
    have he (m : ℕ) : (∫ ξ : ℝ, ‖f m ξ‖) = ‖atom m‖ * ∫ ξ : ℝ, ‖(density ξ : ℂ)‖ := by
      simp only [f,modulated,norm_mul,wave_norm,one_mul,integral_const_mul]
    simp_rw [he]
    exact atom_sum.mul_right _
  have hrep : sample H n = ∑' m, ∫ ξ : ℝ, f m ξ := by
    rw [sample,integral_tsum_of_summable_integral_norm hfi hfs]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [vertical_series,← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [f,modulated,x]
    rw [← wave_add]
    ring
  have he (m : ℕ) : (∫ ξ : ℝ, f m ξ) = atom m * (plateau (x m + 2) : ℂ) := by
    unfold f
    rw [integral_const_mul,(modulated_int (x m)).2]
  rw [hrep,tsum_eq_single n]
  · have hn' : n ≠ 0 := by omega
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn'
    rw [he,show x n = 0 by dsimp [x]; ring,show plateau (0+2) = 1 by norm_num [plateau],
      Complex.ofReal_one,mul_one,atom,LSeries.term_of_ne_zero hn',Complex.cpow_two,
      div_mul_cancel₀ _ (pow_ne_zero 2 hn0)]
  intro m hmn
  rw [he]
  by_cases hm : m = 0
  · simp [hm,atom]
  rw [show plateau (x m + 2) = 0 from isolate hn hu hm hmn,Complex.ofReal_zero,mul_zero]

open scoped Classical in
/-- A linear filter of log zeta with only a deterministic power mask. -/
def filtered (X : ℕ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ window X, (if Proper n then 0 else
    sample (2*X+3) n * (n:ℂ)^2 / (Real.sqrt n : ℂ)) * wave ξ (freq X n)

theorem filtered_eq {X : ℕ} (hx : 3 ≤ X) : filtered X = poly X := by
  classical
  funext ξ
  apply sum_congr rfl
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hh : (n : ℝ) + 1 ≤ 2*X+3 := by exact_mod_cast (show n+1 ≤ 2*X+3 by omega)
  rw [sample_coeff (by omega : 2 ≤ n) hh]
  by_cases h : Proper n <;> simp [weight,h]

def logCorrelation (X : ℕ) : ℝ :=
  (∫ ξ : ℝ, ((‖filtered X ξ‖ ^ 2 : ℝ) : ℂ) * (wave ξ (-3) * (density ξ : ℂ))).re

theorem log_positive_iff {X : ℕ} (hx : 3 ≤ X) :
    0 < logCorrelation X ↔ 0 < count (block X) := by
  rw [logCorrelation,filtered_eq hx]
  exact positive_iff hx

/-- Same-block equivalence using vertical log-zeta values on the input side. -/
theorem log_transfer (grh : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      let K := order X
      let F := moments X K (delta grh χ j)
      0 < logCorrelation X ↔ 1 / (16 * (K:ℝ) * X)^2 < dropAt K (8*K) F := by
  filter_upwards [transfer grh χ,eventually_ge_atTop 3] with X h hx
  filter_upwards [h] with j hj
  rw [logCorrelation,filtered_eq hx]
  exact hj.2

/-- The Dirichlet exponential of the Euler-log sequence is the zeta sequence. -/
theorem exp_coeff (n : ℕ) :
    MidpointDetector.expCoeff coeff n = if n = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1 < n
    · have hn0 : n ≠ 0 := by omega
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      have hs : (Λ n + ∑ d ∈ n.properDivisors, Λ d) / Real.log n = 1 := by
        have hv := vonMangoldt_sum (n := n)
        rw [← Nat.insert_self_properDivisors hn0,sum_insert
          (show n ∉ n.properDivisors by simp [Nat.mem_properDivisors])] at hv
        rw [hv,div_self hl.ne']
      rw [MidpointDetector.expCoeff, dif_pos hn, if_neg hn0,← hs,add_div,Finset.sum_div]
      change coeff n + _ = coeff n + _
      congr 1
      refine sum_congr rfl fun d hd => ?_
      by_cases hd1 : 1 < d
      · have hpos := Nat.one_lt_div_of_mem_properDivisors hd
        have hld : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd1)
        rw [dif_pos hd1,ih (n/d) (Nat.div_lt_self (by omega) hd1),
          if_neg (show n/d ≠ 0 by omega),coeff]
        field_simp
      have hd0 := Nat.pos_of_mem_properDivisors hd
      have hde : d = 1 := by omega
      subst d
      simp
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> rw [MidpointDetector.expCoeff] <;> simp

/-- Finite triangular Dirichlet logarithm, with no prime input on the left. -/
theorem log_star (n : ℕ) :
    MidpointDetector.logCoeff (fun m => if m = 0 then 0 else 1) n = coeff n := by
  by_cases hn : 1 < n
  · have he : MidpointDetector.expCoeff coeff = (fun m => if m = 0 then 0 else 1) :=
      funext exp_coeff
    rw [← he,MidpointDetector.log_exp coeff n hn]
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl <;> rw [MidpointDetector.logCoeff] <;> simp [coeff]

/-- The correlation can also be computed from the triangular Dirichlet logarithm. -/
theorem sample_log_star {H : ℝ} {n : ℕ} (hn : 2 ≤ n) (hu : (n : ℝ) + 1 ≤ H) :
    sample H n * (n:ℂ)^2 =
      (MidpointDetector.logCoeff (fun m => if m = 0 then 0 else 1) n : ℂ) := by
  rw [sample_coeff hn hu,log_star]

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.euler_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_log

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.weight_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_eq

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.integral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_eq

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.term_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms term_pos

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.positive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_iff

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transfer

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_iff

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.vertical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertical

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.sample_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_coeff

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.filtered_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filtered_eq

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.log_positive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_positive_iff

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.log_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_transfer

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.exp_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_coeff

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.log_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_star

/-- info: 'RiemannResearch.Analysis.LogZetaTwinBand.sample_log_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_log_star

end RiemannResearch.Analysis.LogZetaTwinBand
