import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Positive Laplace sums across a real interval

The sign convention here uses exp(t z), so a Laplace transform at s is
evaluated at z = -s. Positivity is required only after finitely many terms.
The exponents need not be equally spaced. No radius of convergence or global
open continuation domain needs to be supplied.

The proof uses the Taylor positivity mechanism of Mathlib's
Analysis/Complex/Positivity. For the classical positive Mellin principle see
Mahatab and Mukhopadhyay, arXiv:1512.03144, theorem 3.1. The intended
application is the sparse Gaussian prime sign criterion.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexOrder
namespace RiemannResearch.Analysis.PositiveLaplace

private theorem analytic_iterate {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (m : ℕ) :
    AnalyticAt ℂ (iteratedDeriv m f) z := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem iterate_add (f : ℂ → ℂ) (m n : ℕ) :
    iteratedDeriv n (iteratedDeriv m f) = iteratedDeriv (m+n) f := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    change iteratedDeriv (n+1) (iteratedDeriv m f) = iteratedDeriv ((m+n)+1) f
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]

/-- Continue all nonnegative Taylor coefficients to the right.
The disk radius may depend on the point of the real interval. -/
theorem nonneg_on_segment {x y : ℝ} (hxy : x ≤ y) {f : ℂ → ℂ}
    (hf : ∀ u ∈ Icc x y, AnalyticAt ℂ f (u : ℂ))
    (hx : ∀ m, 0 ≤ iteratedDeriv m f (x : ℂ)) :
    ∀ m, 0 ≤ iteratedDeriv m f (y : ℂ) := by
  let S := {u : ℝ | u ∈ Icc x y ∧ ∀ m, 0 ≤ iteratedDeriv m f (u : ℂ)}
  have hxs : x ∈ S := ⟨⟨le_rfl, hxy⟩, hx⟩
  have hne : S.Nonempty := ⟨x,hxs⟩
  have hbd : BddAbove S := ⟨y, fun u hu => hu.1.2⟩
  let M := sSup S
  have hxM : x ≤ M := le_csSup hbd hxs
  have hMy : M ≤ y := csSup_le hne fun u hu => hu.1.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf M ⟨hxM,hMy⟩).eventually_analyticAt
  obtain ⟨u,hu,hlo⟩ := exists_lt_of_lt_csSup hne (show M - r/4 < M by linarith)
  have huM : u ≤ M := le_csSup hbd hu
  have hdist : dist (u : ℂ) (M : ℂ) < r/4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr huM)]
    linarith
  let z := min y (M+r/4)
  have hMz : M ≤ z := le_min hMy (by linarith)
  have hzy : z ≤ y := min_le_left _ _
  have hzM : z ≤ M+r/4 := min_le_right _ _
  have huz : (u : ℂ) ≤ (z : ℂ) := Complex.real_le_real.mpr (huM.trans hMz)
  have hz : z ∈ S := by
    refine ⟨⟨hxM.trans hMz,hzy⟩, ?_⟩
    intro m
    have hd : DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (u : ℂ) (r/2)) := by
      intro w hw
      have hw' : w ∈ Metric.ball (M : ℂ) r := by
        rw [Metric.mem_ball] at hw ⊢
        exact (dist_triangle _ (u : ℂ) _).trans_lt (by linarith)
      exact (analytic_iterate (hball hw') m).differentiableAt.differentiableWithinAt
    refine hd.nonneg_of_iteratedDeriv_nonneg ?_ huz ?_
    · intro n
      rw [iterate_add]
      exact hu.2 _
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (huM.trans hMz))]
      linarith
  have hzeq : z = y := by
    rcases min_choice y (M+r/4) with he | he
    · exact he
    · have hle : z ≤ M := le_csSup hbd hz
      change z = M+r/4 at he
      linarith
  simpa only [hzeq] using hz.2

def term (a t : ℝ) (z : ℂ) : ℂ := (a : ℂ) * Complex.exp ((t : ℂ) * z)

def head (a t : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, term (a n) (t n) z

private theorem term_analytic (a t : ℝ) (z : ℂ) : AnalyticAt ℂ (term a t) z := by
  apply Differentiable.analyticAt
  unfold term
  fun_prop

private theorem head_analytic (a t : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    AnalyticAt ℂ (head a t N) z := by
  unfold head
  apply Finset.analyticAt_fun_sum
  intro n _
  exact term_analytic _ _ _

private theorem term_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (x : ℝ) (m : ℕ) :
    0 ≤ iteratedDeriv m (term a t) (x : ℂ) := by
  induction m generalizing a with
  | zero =>
    rw [iteratedDeriv_zero, term, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.zero_le_real]
    exact mul_nonneg ha (Real.exp_pos _).le
  | succ m ih =>
    have hd : deriv (term a t) = term (a*t) t := by
      funext z
      have hh := (((hasDerivAt_id' z).const_mul (t : ℂ)).cexp).const_mul (a : ℂ)
      unfold term
      rw [hh.deriv, Complex.ofReal_mul]
      ring
    rw [iteratedDeriv_succ', hd]
    exact ih (mul_nonneg ha ht)

private theorem head_monotone {a t : ℕ → ℝ} {N : ℕ} (ha : ∀ n ≥ N, 0 ≤ a n)
    (ht : ∀ n, 0 ≤ t n) (x : ℝ) (m : ℕ) {K : ℕ} (hK : N ≤ K) :
    iteratedDeriv m (head a t N) (x : ℂ) ≤ iteratedDeriv m (head a t K) (x : ℂ) := by
  induction K, hK using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have he : head a t (k+1) = head a t k + term (a k) (t k) := by
      funext z
      simp only [head, Finset.sum_range_succ, Pi.add_apply]
    rw [he, iteratedDeriv_add (head_analytic _ _ _ _).contDiffAt
      (term_analytic _ _ _).contDiffAt]
    exact ih.trans (le_add_of_nonneg_right (term_nonneg (ha k hk) (ht k) x m))

private theorem head_tendsto_derivatives {a t : ℕ → ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hl : TendstoLocallyUniformlyOn (head a t) F atTop U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv m (head a t N))
      (iteratedDeriv m F) atTop U := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hl
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun N z _ =>
      (analytic_iterate (head_analytic a t N z) m).differentiableAt.differentiableWithinAt) hU

/-- Finite positive tails stay below the analytic continuation, even beyond
the initially supplied open convergence set. -/
theorem head_le_continuation {a t : ℕ → ℝ} {N : ℕ} (ha : ∀ n ≥ N, 0 ≤ a n)
    (ht : ∀ n, 0 ≤ t n) {x y : ℝ} (hxy : x ≤ y)
    {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hx : (x : ℂ) ∈ U)
    (hl : TendstoLocallyUniformlyOn (head a t) F atTop U)
    (hf : ∀ u ∈ Icc x y, AnalyticAt ℂ F (u : ℂ)) :
    head a t N (y : ℂ) ≤ F (y : ℂ) := by
  have hinit (m : ℕ) : 0 ≤ iteratedDeriv m (F - head a t N) (x : ℂ) := by
    rw [iteratedDeriv_sub (hf x ⟨le_rfl,hxy⟩).contDiffAt
      (head_analytic _ _ _ _).contDiffAt, sub_nonneg]
    apply ge_of_tendsto ((head_tendsto_derivatives hU hl m).tendsto_at hx)
    filter_upwards [eventually_ge_atTop N] with K hK
    exact head_monotone ha ht x m hK
  have hf' (u : ℝ) (hu : u ∈ Icc x y) : AnalyticAt ℂ (F - head a t N) (u : ℂ) :=
    (hf u hu).sub (head_analytic _ _ _ _)
  simpa only [iteratedDeriv_zero, Pi.sub_apply, sub_nonneg] using
    nonneg_on_segment hxy hf' hinit 0

/-- Landau's positive series principle for arbitrary nonnegative real exponents.
The sum may have finitely many coefficients of either sign. -/
theorem summable_of_real_continuation {a t : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (ht : ∀ n, 0 ≤ t n) {x y : ℝ} (hxy : x ≤ y)
    {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hx : (x : ℂ) ∈ U)
    (hl : TendstoLocallyUniformlyOn (head a t) F atTop U)
    (hf : ∀ u ∈ Icc x y, AnalyticAt ℂ F (u : ℂ)) :
    Summable (fun n => a n * Real.exp (t n * y)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  let b (n : ℕ) := a n * Real.exp (t n * y)
  have he (k : ℕ) : (head a t k (y : ℂ)).re = ∑ n ∈ Finset.range k, b n := by
    unfold head
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [term, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  change Summable b
  rw [← summable_nat_add_iff N]
  apply summable_of_sum_range_le (c := (F y).re - ∑ n ∈ Finset.range N, b n)
    (fun n => mul_nonneg (hN _ (Nat.le_add_left _ _)) (Real.exp_pos _).le)
  intro K
  have hc := head_le_continuation (N := N+K) (fun n hn => hN n (by omega))
    ht hxy hU hx hl hf
  have hr := (Complex.le_def.mp hc).1
  rw [he, Finset.sum_range_add] at hr
  rw [le_sub_iff_add_le']
  simpa only [Nat.add_comm N] using hr

end RiemannResearch.Analysis.PositiveLaplace
