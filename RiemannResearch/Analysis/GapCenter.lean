import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import RiemannResearch.Analysis.SignedOrdinateGram
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A common Mellin shift eliminates the zero gap

Source: user-provided "Prime powers, zeta ordinates and the twin-prime surplus",
pp. 16–19, especially the gap and center in (J). This variant uses the actual
positive ordinates with multiplicity and takes the height limit on a fixed
integer block. No smooth-weight estimate or exchange of limits is assumed.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.GapCenter
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer

/-- A common shift of both logarithms contributes only a gap multiplier. -/
def kernel (u v a x y : ℝ) : ℂ :=
  phase ((x-y) * ((u+v)/2) - ((x+y)/2) * (v-u)) 1 *
    (1 - phase (-a) (x-y))

theorem kernel_same (u v a x : ℝ) : kernel u v a x x = 0 := by
  simp [kernel, phase]

theorem kernel_split (u v a x y : ℝ) :
    kernel u v a x y =
      phase u x * star (phase v y) -
      phase (u-a) x * star (phase (v-a) y) := by
  have hp (b c : ℝ) : phase b x * star (phase c y) = phase (b*x-c*y) 1 := by
    rw [phase_sub]
    simp only [phase, mul_one]
  rw [hp, hp, kernel, ← SignedOrdinateGram.gap_phase,
    show (u-a)*x-(v-a)*y = x*u-y*v+(-a)*(x-y) by ring,
    show u*x-v*y = x*u-y*v by ring, phase_add]
  have hs : phase (-a * (x-y)) 1 = phase (-a) (x-y) := by simp [phase]
  rw [hs, mul_sub, mul_one]

def pairs (T u v a : ℝ) : ℂ :=
  ∑ i : Copies T, ∑ j : Copies T,
    kernel u v a (copyOrdinate T i) (copyOrdinate T j)

theorem pairs_exact (T u v a : ℝ) :
    pairs T u v a =
      ordinateSum T u * star (ordinateSum T v) -
      ordinateSum T (u-a) * star (ordinateSum T (v-a)) := by
  have ho (b : ℝ) : ordinateSum T b = ∑ i : Copies T, phase b (copyOrdinate T i) := by
    rw [ordinateSum, sum_eq_copies]
    rfl
  simp only [pairs, kernel_split, ho, star_sum, Finset.sum_mul_sum,
    Finset.sum_sub_distrib]

def mode (n q : ℕ) : ℝ :=
  if q ∣ n then Λ (n/q) / (2*Real.pi * Real.sqrt ((n:ℝ)/q)) else 0

theorem shifted_limit {n q : ℕ} (hq : 1 ≤ q) (hn : q < n) :
    Tendsto (fun T : ℝ => ordinateSum T (Real.log n - Real.log q) / (T:ℂ))
      atTop (𝓝 (-(mode n q : ℂ))) := by
  have h1 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h2 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simpa only [Real.log_div h2.ne' h1.ne', mode] using
    tendsto_rational_ordinate_div_vonMangoldt hq hn

theorem mode_zero {q : ℕ} (hq : 2 < q) (n : ℕ) :
    mode n q * mode (n+2) q = 0 := by
  by_cases h : q ∣ n
  · have h' : ¬ q ∣ n+2 := by
      intro he
      exact hq.not_ge (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h).mp he))
    simp only [mode, if_neg h', mul_zero]
  · rw [mode, if_neg h, zero_mul]

def scale (n : ℕ) := 2*Real.pi*Real.sqrt n

theorem unshifted_limit {n : ℕ} (hn : 1 < n) :
    Tendsto (fun T : ℝ => (scale n : ℂ) * (ordinateSum T (Real.log n) / (T:ℂ)))
      atTop (𝓝 (-(Λ n : ℂ))) := by
  have h := (shifted_limit (q:=1) le_rfl hn).const_mul (scale n : ℂ)
  have he : scale n * mode n 1 = Λ n := by
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [mode, one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one, scale]
    field_simp
  simpa only [Nat.cast_one, Real.log_one, sub_zero, mul_neg,
    ← Complex.ofReal_mul, he] using h

def row (T : ℝ) (q n : ℕ) : ℝ :=
  ((scale n : ℂ) * scale (n+2) *
    (pairs T (Real.log n) (Real.log (n+2:ℕ)) (Real.log q) / (T:ℂ)^2)).re

theorem row_limit {q n : ℕ} (hq : 2 < q) (hn : q < n) :
    Tendsto (fun T => row T q n) atTop (𝓝 (Λ n * Λ (n+2))) := by
  have h := (unshifted_limit (n:=n) (by omega)).mul
    (unshifted_limit (n:=n+2) (by omega)).star
  have h' := ((shifted_limit (q:=q) (by omega) hn).mul
    (shifted_limit (q:=q) (n:=n+2) (by omega) (by omega)).star).const_mul
    ((scale n : ℂ) * scale (n+2))
  have ht := h.sub h'
  simp only [Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg,
    ← Complex.ofReal_mul, mode_zero hq, Complex.ofReal_zero, mul_zero, sub_zero] at ht
  have hr := (Complex.continuous_re.tendsto _).comp ht
  rw [Complex.ofReal_re] at hr
  apply hr.congr
  intro T
  simp only [Function.comp_apply, row, pairs_exact, Complex.star_def, map_mul,
    map_div₀, Complex.conj_ofReal, Complex.ofReal_mul]
  congr 1
  ring

def signal (q X : ℕ) (T : ℝ) : ℝ := ∑ n ∈ block X, row T q n

theorem signal_limit {q X : ℕ} (hq : 2 < q) (hx : q ≤ X) :
    Tendsto (signal q X) atTop (𝓝 (raw X)) := by
  unfold signal raw
  apply tendsto_finsetSum
  intro n hn
  exact row_limit hq (hx.trans_lt (Finset.mem_Ioc.mp hn).1)

def recovered (q X : ℕ) := limsup (signal q X) atTop

theorem recovered_eq {q X : ℕ} (hq : 2 < q) (hx : q ≤ X) :
    recovered q X = raw X := (signal_limit hq hx).limsup_eq

run_cmd do
  for decl in [``kernel_same, ``kernel_split, ``pairs_exact, ``shifted_limit, ``mode_zero,
      ``unshifted_limit, ``row_limit, ``signal_limit, ``recovered_eq] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.GapCenter
