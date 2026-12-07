import RiemannResearch.Analysis.CharacterConductorUnfolding
import RiemannResearch.Analysis.EulerWindowCompression
import RiemannResearch.Probability.GramNormalizedWindowLaw
import RiemannResearch.Probability.ContinuousProjectionKernel
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometrically spaced dilations of the centered character row

The two physical dilations in each pair have the same logarithmic separation.
Their full and restricted Grams are Toeplitz. The pointwise projection kernel
factors into the actual Mellin envelope and a polynomial kernel on the circle.

The circle universality input for the subsequent analytic argument is Theorem
1.1 of E. Levin and D. S. Lubinsky, *Universality limits involving orthogonal
polynomials on the unit circle*, Computational Methods and Function Theory 7
(2007), 543–561. The identities in this file are finite and independent of it.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate Topology

namespace RiemannResearch.ImprimitiveEuler.GeometricMellin
open ProbabilityTheory.ContinuousProjectionDPP RiemannResearch.WindowComparison

/-- The logarithmic period of the integer geometric list never returns another integer
jump to the jump at physical scale one. -/
theorem consecutive_ratio_pow_ne_nat {a j : ℕ} (ha : 1 < a) (hj : 0 < j) (k : ℕ) :
    ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) ^ j) ≠ (k : ℝ) := by
  intro he
  have hpos : 0 < (a : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one ha)
  rw [div_pow, div_eq_iff (pow_ne_zero j hpos.ne')] at he
  have hn : (a + 1) ^ j = k * a ^ j := by exact_mod_cast he
  letI : Fact (1 < a) := ⟨ha⟩
  have hz := congrArg (fun t : ℕ => (t : ZMod a)) hn
  simp [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, hj.ne'] at hz

def phase (a x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I)

private theorem exp_dilation (a : ℝ) (s : ℂ) :
    ((Real.exp a : ℝ) : ℂ) ^ s = Complex.exp ((a : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne'),
    ← Complex.ofReal_log (Real.exp_pos a).le, Real.log_exp]

private theorem normalized_dilation (a x : ℝ) :
    ((Real.exp (a / 2) : ℝ) : ℂ) * ((Real.exp a : ℝ) : ℂ) ^ (-critical x) =
      phase a x := by
  rw [exp_dilation, Complex.ofReal_exp, ← Complex.exp_add]
  unfold phase
  congr 1
  unfold critical
  push_cast
  ring

private theorem phase_difference (a b x : ℝ) :
    star (phase a x) * phase b x = phase (b - a) x := by
  change (starRingEnd ℂ) (Complex.exp _) * Complex.exp _ = Complex.exp _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The pair at unit scale. For separation log 4 its factor never vanishes on the line. -/
def envelope {M : ℕ} (χ : DirichletCharacter ℂ M) (l x : ℝ) : ℂ :=
  pairedAngular χ 1 (Real.exp l) 1 ((Real.exp l : ℝ) : ℂ) x

/-- Both coefficients are nonzero. Both dilations act on the same centered character. -/
def logRow {M : ℕ} (χ : DirichletCharacter ℂ M) (a l x : ℝ) : ℂ :=
  pairedAngular χ (Real.exp a) (Real.exp (a + l))
    ((Real.exp (a / 2) : ℝ) : ℂ)
    (((Real.exp l : ℝ) : ℂ) * ((Real.exp (a / 2) : ℝ) : ℂ)) x

theorem logRow_eq {M : ℕ} (χ : DirichletCharacter ℂ M) (a l x : ℝ) :
    logRow χ a l x = phase a x * envelope χ l x := by
  have hs : ((Real.exp (a + l) : ℝ) : ℂ) ^ (-critical x) =
      ((Real.exp a : ℝ) : ℂ) ^ (-critical x) *
      ((Real.exp l : ℝ) : ℂ) ^ (-critical x) := by
    simp only [exp_dilation, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold logRow envelope pairedAngular
  rw [hs, ← normalized_dilation]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  ring

theorem envelope_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (l x : ℝ) :
    envelope χ l x =
      (1 - ((Real.exp l : ℝ) : ℂ) * ((Real.exp l : ℝ) : ℂ) ^ (-critical x)) *
        (χ.LFunction (critical x) / critical x) := by
  have hb := (centered_hasMellin_LFunction χ (s := critical x)
    (by rw [critical_re]; norm_num) (Or.inr (by rw [critical_re]; norm_num))).2
  simpa only [envelope, pairedAngular, angularBase, Complex.ofReal_one, Complex.one_cpow,
    one_mul, hb]

/-- Balancing the two coefficients cancels the principal linear term below the first dilation. -/
theorem physical_pair_zero_before {M : ℕ} (χ : DirichletCharacter ℂ M) {r x : ℝ}
    (hr : 0 < r) (hx : x < r) (c : ℂ) :
    physicalPair χ r (4 * r) c (4 * c) x = 0 := by
  have h₁ : x / r < 1 := (div_lt_one hr).mpr hx
  have h₄ : x / (4 * r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [physicalPair, centered_below_one χ h₁, centered_below_one χ h₄]
  push_cast
  field_simp [hr'] <;> ring

def rows {n M : ℕ} (χ : DirichletCharacter ℂ M) (b h l : ℝ) (i : Fin n) : ℝ → ℂ :=
  logRow χ (b + (i.val : ℝ) * h) l

def waves {n : ℕ} (b h : ℝ) (i : Fin n) : ℝ → ℂ := phase (b + (i.val : ℝ) * h)

/-- The translation b cancels. Each entry depends only on the difference of its indices. -/
theorem gram_entry {n M : ℕ} (χ : DirichletCharacter ℂ M) (b h l : ℝ)
    (W : Set ℝ) (i j : Fin n) :
    gramOn (rows χ b h l) W i j =
      ∫ x in W, phase (((j.val : ℝ) - (i.val : ℝ)) * h) x *
        (star (envelope χ l x) * envelope χ l x) := by
  change (∫ x in W, star (rows χ b h l i x) * rows χ b h l j x) = _
  apply integral_congr_ae
  filter_upwards with x
  simp only [rows, logRow_eq, star_mul]
  calc
    _ = (star (phase (b + (i.val : ℝ) * h) x) * phase (b + (j.val : ℝ) * h) x) *
        (star (envelope χ l x) * envelope χ l x) := by ring
    _ = _ := by
      rw [phase_difference, show b + (j.val : ℝ) * h - (b + (i.val : ℝ) * h) =
        ((j.val : ℝ) - (i.val : ℝ)) * h by ring]

/-- A circle polynomial and a common unit phase give the log-spaced Fourier waves. -/
theorem wave_eq_circle_monomial {n : ℕ} (b h x : ℝ) (i : Fin n) :
    waves b h i x = phase b x * (phase h x) ^ i.val := by
  unfold waves phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem combine_rows {n M : ℕ} (χ : DirichletCharacter ℂ M) (b h l : ℝ)
    (J : Mat (Fin n)) (i : Fin n) (x : ℝ) :
    combineFeatures (rows χ b h l) J i x =
      envelope χ l x * combineFeatures (waves b h) J i x := by
  simp only [combineFeatures, rows, logRow_eq, waves, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Taking J to be the full Gram frame gives the kernel of the actual finite Mellin DPP. -/
theorem kernel_factorization {n M : ℕ} (χ : DirichletCharacter ℂ M) (b h l : ℝ)
    (J : Mat (Fin n)) (x y : ℝ) :
    kernel (combineFeatures (rows χ b h l) J) x y =
      (envelope χ l x * star (envelope χ l y)) *
        kernel (combineFeatures (waves b h) J) x y := by
  simp only [kernel, combine_rows, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem combine_waves {n : ℕ} (b h : ℝ) (J : Mat (Fin n)) (j : Fin n) (x : ℝ) :
    combineFeatures (waves b h) J j x = phase b x *
      combineFeatures (fun (i : Fin n) (z : ℂ) => z ^ i.val) J j (phase h x) := by
  simp only [combineFeatures, wave_eq_circle_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact kernel on the real line in terms of the monomial kernel on its frequency circle.
For the full Gram frame, the polynomials are orthonormal for the pushforward of the
squared Mellin envelope. The Jacobian and periodic copies enter when unfolding this formula. -/
theorem circle_kernel {n M : ℕ} (χ : DirichletCharacter ℂ M) (b h l : ℝ)
    (J : Mat (Fin n)) (x y : ℝ) :
    kernel (combineFeatures (rows χ b h l) J) x y =
      (envelope χ l x * star (envelope χ l y)) * (phase b x * star (phase b y)) *
        kernel (combineFeatures (fun (i : Fin n) (z : ℂ) => z ^ i.val) J)
          (phase h x) (phase h y) := by
  rw [kernel_factorization]
  have hg : kernel (combineFeatures (waves b h) J) x y =
      (phase b x * star (phase b y)) *
        kernel (combineFeatures (fun (i : Fin n) (z : ℂ) => z ^ i.val) J)
          (phase h x) (phase h y) := by
    simp only [kernel, combine_waves, star_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hg]
  ring

/-- In the circle proof T is the compressed multiplication by the actual periodized weight
and U is its inverse. The right hand side can be bounded by a Fejér integral against that
weight. This estimate concerns two evaluation vectors without choosing eigenvectors. -/
theorem inverse_gram_kernel_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T U : H →L[ℂ] H) (hUT : ∀ e, U (T e) = e) (w : ℂ) (d e : H) :
    ‖w * inner ℂ d (U e) - inner ℂ d e‖ ≤ ‖d‖ * ‖U‖ * ‖w • e - T e‖ := by
  have he : U (w • e - T e) = w • U e - e := by rw [map_sub, map_smul, hUT]
  rw [← inner_smul_right, ← inner_sub_right, ← he]
  calc
    _ ≤ ‖d‖ * ‖U (w • e - T e)‖ := norm_inner_le_norm _ _
    _ ≤ ‖d‖ * (‖U‖ * ‖w • e - T e‖) :=
      mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

def coordinate (x₀ h : ℝ) (n : ℕ) (u : ℝ) := x₀ + u / ((n : ℝ) * h)

def sineWithPhase (u v : ℝ) : ℂ :=
  phase (1 / 2) (u - v) * (Real.sinc (Real.pi * (u - v)) : ℂ)

def normalizedCircle {n : ℕ} (J : Mat (Fin n)) (h x y : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * kernel (combineFeatures (fun (i : Fin n) (z : ℂ) => z ^ i.val) J)
    (phase h x) (phase h y)

/-- The physical kernel with the unfolding Jacobian and the common integer-dilation
phase removed. For the genuine projection J is the full Gram frame. -/
def normalizedPhysical {n M : ℕ} (χ : DirichletCharacter ℂ M) (J : Mat (Fin n))
    (b h l x y : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * (h : ℂ)⁻¹ * (star (phase b x) * phase b y) *
    kernel (combineFeatures (rows χ b h l) J) x y

theorem normalizedPhysical_eq {n M : ℕ} (χ : DirichletCharacter ℂ M) (J : Mat (Fin n))
    (b h l x y : ℝ) :
    normalizedPhysical χ J b h l x y =
      ((h : ℂ)⁻¹ * envelope χ l x * star (envelope χ l y)) * normalizedCircle J h x y := by
  have hu (t : ℝ) : star (phase b t) * phase b t = 1 := by
    rw [phase_difference, sub_self]
    simp [phase]
  unfold normalizedPhysical normalizedCircle
  rw [circle_kernel]
  calc
    _ = ((star (phase b x) * phase b x) * (star (phase b y) * phase b y)) *
        (((h : ℂ)⁻¹ * envelope χ l x * star (envelope χ l y)) *
          ((n : ℂ)⁻¹ * kernel (combineFeatures (fun (i : Fin n) (z : ℂ) => z ^ i.val) J)
            (phase h x) (phase h y))) := by ring
    _ = _ := by rw [hu x, hu y, one_mul, one_mul]

theorem envelope_continuousAt {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (l x : ℝ) :
    ContinuousAt (envelope χ l) x := by
  have hcrit : Continuous critical := by unfold critical; fun_prop
  have h0 : critical x ≠ 0 := Complex.ne_zero_of_re_pos (by rw [critical_re]; norm_num)
  have h1 : critical x ≠ 1 := by
    intro hx
    have hh := critical_re x
    rw [hx, Complex.one_re] at hh
    norm_num at hh
  have hL := (χ.differentiableAt_LFunction (critical x) (Or.inl h1)).continuousAt
  have hp : Continuous (fun t : ℝ => Complex.exp ((l : ℂ) * (-critical t))) :=
    Complex.continuous_exp.comp (continuous_const.mul hcrit.neg)
  have he : envelope χ l = fun t : ℝ =>
      (1 - ((Real.exp l : ℝ) : ℂ) * Complex.exp ((l : ℂ) * (-critical t))) *
        (χ.LFunction (critical t) / critical t) := by
    funext t
    rw [envelope_LFunction, exp_dilation]
  rw [he]
  exact (continuousAt_const.sub (continuousAt_const.mul hp.continuousAt)).mul
    ((hL.comp hcrit.continuousAt).div hcrit.continuousAt h0)

private theorem coordinate_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x₀ h u : ℝ) : Tendsto (fun k => coordinate x₀ h (n k) u) atTop (𝓝 x₀) := by
  have hy : Tendsto (fun k => ((n k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have ht : Tendsto (fun k => x₀ + (u / h) * ((n k : ℕ) : ℝ)⁻¹) atTop (𝓝 x₀) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := x₀)).add (hy.const_mul (u / h))
  apply ht.congr'
  filter_upwards with k
  simp only [coordinate, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Fixed-spacing transfer at a pair of unfolded points. The input is circle
universality for monomials; the conclusion includes the physical copy's intensity.
With w the periodized density, the coefficient of sine is the alias fraction. -/
theorem fixed_spacing_of_circle_bulk {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (J : (k : ℕ) → Mat (Fin (n k)))
    (b : ℕ → ℝ) (h : {h : ℝ // 0 < h}) (l x₀ u v : ℝ) (w : {w : ℝ // 0 < w})
    (hc : Tendsto (fun k => normalizedCircle (J k) h
      (coordinate x₀ h (n k) u) (coordinate x₀ h (n k) v)) atTop
        (𝓝 ((w.val : ℂ)⁻¹ * sineWithPhase u v))) :
    Tendsto (fun k => normalizedPhysical χ (J k) (b k) h l
      (coordinate x₀ h (n k) u) (coordinate x₀ h (n k) v)) atTop
        (𝓝 (((h.val : ℂ)⁻¹ * envelope χ l x₀ * star (envelope χ l x₀)) *
          ((w.val : ℂ)⁻¹ * sineWithPhase u v))) := by
  have hU := (envelope_continuousAt χ l x₀).tendsto.comp (coordinate_tendsto hn x₀ h u)
  have hV := (envelope_continuousAt χ l x₀).tendsto.comp (coordinate_tendsto hn x₀ h v)
  simp_rw [normalizedPhysical_eq]
  exact (((hU.const_mul ((h.val : ℂ)⁻¹)).mul hV.star).mul hc)

/-- Rounding the conductor rank upwards and enforcing a separately specified
minimum rank costs at most one step in addition to that minimum's excess. -/
theorem rank_rounding {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (m : ℕ) :
    let n := max m ⌈L / h⌉₊
    0 ≤ (n : ℝ) * h / L - 1 ∧ (n : ℝ) * h / L - 1 ≤ max 0 ((m : ℝ) * h / L - 1) + h / L := by
  dsimp only
  have lower : L ≤ (⌈L / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have upper : (⌈L / h⌉₊ : ℝ) * h ≤ L + h := by
    have h := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hL.le hh.le)) hh).le
    simpa only [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] using h
  have hc : (⌈L / h⌉₊ : ℝ) ≤ (max m ⌈L / h⌉₊ : ℕ) := by exact_mod_cast le_max_right m ⌈L / h⌉₊
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hL).mpr
    simpa using lower.trans (mul_le_mul_of_nonneg_right hc hh.le)
  · rcases le_total m ⌈L / h⌉₊ with hm | hm
    · rw [max_eq_right hm]
      have hf : (⌈L / h⌉₊ : ℝ) * h / L ≤ (L + h) / L := div_le_div_of_nonneg_right upper hL.le
      rw [add_div, div_self hL.ne'] at hf
      linarith only [hf, le_max_left 0 ((m : ℝ) * h / L - 1)]
    · rw [max_eq_left hm]
      linarith only [le_max_right 0 ((m : ℝ) * h / L - 1), div_nonneg hh.le hL.le]

/-- Exact compatibility condition for a minimum rank and prescribed bandwidth.
A minimum rank supplied by a uniform kernel comparison is one application. -/
theorem bandwidth_schedule_iff {h L : ℕ → ℝ} (hh : ∀ k, 0 < h k)
    (hL : ∀ᶠ k in atTop, 0 < L k) (hmesh : Tendsto (fun k => h k / L k) atTop (𝓝 0))
    (m : ℕ → ℕ) :
    Tendsto (fun k => max 0 ((m k : ℝ) * h k / L k - 1)) atTop (𝓝 0) ↔
      ∃ n : ℕ → ℕ, (∀ k, m k ≤ n k) ∧
        Tendsto (fun k => (n k : ℝ) * h k / L k) atTop (𝓝 1) := by
  constructor
  · intro H
    let n := fun k => max (m k) ⌈L k / h k⌉₊
    refine ⟨n, fun k => le_max_left _ _,?_⟩
    have e : Tendsto (fun k => (n k : ℝ) * h k / L k - 1) atTop (𝓝 0) := by
      apply squeeze_zero' (hL.mono fun k hk => (rank_rounding (hh k) hk (m k)).1)
        (hL.mono fun k hk => (rank_rounding (hh k) hk (m k)).2)
      simpa using H.add hmesh
    simpa using e.add_const 1
  · rintro ⟨n, hm, hn⟩
    have he : Tendsto (fun k => max 0 ((n k : ℝ) * h k / L k - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (hn.sub_const 1)
    apply squeeze_zero' (Eventually.of_forall fun k => le_max_left _ _) _ he
    filter_upwards [hL] with k hk
    exact max_le_max_left _ (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm k) (hh k).le) hk.le) _)

/-- Specialization in Fourier frequency to the integer dilation ratio
(a+1)/a and the actual Dirichlet conductor scale log(qT/(2π)). -/
theorem geometric_conductor_schedule_iff (q : ℕ) [NeZero q] (T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (a : ℕ → ℕ) (ha : ∀ k, 2 ≤ a k) (m : ℕ → ℕ) :
    let h := fun k => Real.log (1 + 1 / (a k : ℝ))
    let L := fun k => Real.log ((q : ℝ) * T k / (2 * Real.pi))
    Tendsto (fun k => max 0 ((m k : ℝ) * h k / L k - 1)) atTop (𝓝 0) ↔
      ∃ n : ℕ → ℕ, (∀ k, m k ≤ n k) ∧ Tendsto (fun k => (n k : ℝ) * h k / L k) atTop (𝓝 1) := by
  let h := fun k => Real.log (1 + 1 / (a k : ℝ))
  let L := fun k => Real.log ((q : ℝ) * T k / (2 * Real.pi))
  have ha' (k) : (1 : ℝ) ≤ a k := by exact_mod_cast (show 1 ≤ a k by have := ha k; omega)
  have hstep (k) : 0 < h k ∧ h k ≤ 1 := by
    have hp : 0 < (a k : ℝ) := zero_lt_one.trans_le (ha' k)
    constructor
    · exact Real.log_pos (by linarith only [one_div_pos.mpr hp])
    · dsimp [h]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (a k : ℝ) by positivity)
      linarith only [hlog, (div_le_one hp).mpr (ha' k)]
  have ht : Tendsto L atTop atTop := by
    have hI := (intensity_tendsto_atTop q).comp hT
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hI.eventually_ge_atTop (b / (2 * Real.pi))] with k hk
    change b / (2 * Real.pi) ≤ L k / (2 * Real.pi) at hk
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * Real.pi)).mp hk
  apply bandwidth_schedule_iff (fun k => (hstep k).1) (ht.eventually_gt_atTop 0)
  apply squeeze_zero' _ _ (ht.const_div_atTop 1)
  · filter_upwards [ht.eventually_gt_atTop 0] with k hk
    exact div_nonneg (hstep k).1.le hk.le
  · filter_upwards [ht.eventually_gt_atTop 0] with k hk
    exact div_le_div_of_nonneg_right (hstep k).2 hk.le

#print axioms geometric_conductor_schedule_iff
end RiemannResearch.ImprimitiveEuler.GeometricMellin
