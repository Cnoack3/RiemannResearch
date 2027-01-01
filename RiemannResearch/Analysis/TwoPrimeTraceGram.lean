import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.SummableOrdinateKernel
import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.RH.PrimeLogPeriodRigidity
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect

/-!
# The two-prime trace Gram test

The weights here are the complex reciprocal pairs, including multiplicities.
The continuity and two-prime bound equivalence use only the open strip
and summable coefficients. For uniform continuity on all of ℝ we use a
critical-line input. The tensor comparison step
is separated into two hypotheses on the *same* excess, after OpenAI,
The extended Riemann hypothesis for Dedekind zeta functions (2026),
Lemma 3.3, Definition 4.1, (5.1), Theorems 5.5 and 5.6.
The conditional uniform continuity results use the FieldLines formulation
of ERH in the GRH program and the local OpenAIConductors adapter. See
https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean
for the pole-cleared statement obtained by finite comparison.
No upstream project, extra axiom or unproved identification is imported.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ArithmeticKPZ OrdinateSpectralKernel ActualZeroHorizontalEnergy
open ActualZeroReciprocalConstant RiemannResearch.NumberTheory.GRHProgressions
open Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

def word (w : ℤ × ℤ) : ℝ := (w.1 : ℝ) * Real.log 2 + (w.2 : ℝ) * Real.log 3

/-- Every real frequency is a limit of signed words in the two generators. -/
theorem dense_words : Dense (Set.range word) := by
  let P : AddSubgroup ℝ :=
    { carrier := Set.range word
      zero_mem' := ⟨(0, 0), by simp [word]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by simp [word]; ring⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, by simp [word]; ring⟩ }
  have hi : Irrational (Real.log 2 / Real.log 3) := by
    simpa using RiemannResearch.RH.PrimePhaseCRT.primeLogRatio_irrational
      Nat.prime_two Nat.prime_three (by decide)
  have h : AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) ≤ P := by
    apply (AddSubgroup.closure_le P).2
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨(1, 0), by simp [word]⟩
    · exact ⟨(0, 1), by simp [word]⟩
  exact (dense_addSubgroupClosure_pair_iff.mpr hi).mono h

theorem word_bound_iff {f : ℝ → ℂ} (hf : Continuous f) (B : ℝ) :
    (∀ w, ‖f (word w)‖ ≤ B) ↔ ∀ t, ‖f t‖ ≤ B := by
  refine ⟨fun h t => ?_, fun h w => h (word w)⟩
  exact dense_words.induction (fun _ ⟨w, e⟩ => e ▸ h w)
    (isClosed_le hf.norm continuous_const) t

variable {ι κ : Type*}

def coeff (z : ι → ℂ) (m : ι → ℕ) (i : ι) : ℂ := (m i : ℂ) / (z i * (1 - z i))

def wave (z : ι → ℂ) (m : ι → ℕ) (t : ℝ) : ℂ :=
  ∑' i, coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ))

/-- The real part of the zero controls the magnitude exactly, with no
restriction on its ordinate or on the sign of the observation time. -/
theorem norm_wave_term (c ρ : ℂ) (t : ℝ) :
    ‖c * Complex.exp ((ρ - 1 / 2) * (t : ℂ))‖ =
      ‖c‖ * Real.exp ((ρ.re - 1 / 2) * t) := by
  rw [norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

/-- One summable majorant works throughout the interval, even off the line. -/
theorem norm_wave_term_le (c ρ : ℂ) (hρ : 0 < ρ.re ∧ ρ.re < 1)
    {R t : ℝ} (ht : |t| ≤ R) :
    ‖c * Complex.exp ((ρ - 1 / 2) * (t : ℂ))‖ ≤ ‖c‖ * Real.exp (R / 2) := by
  rw [norm_wave_term]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h : |ρ.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith [hρ.1, hρ.2])
  calc
    _ ≤ |(ρ.re - 1 / 2) * t| := le_abs_self _
    _ = |ρ.re - 1 / 2| * |t| := abs_mul _ _
    _ ≤ 1 / 2 * R := mul_le_mul h ht (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem summable_wave {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (strip : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (t : ℝ) :
    Summable (fun i => coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ))) := by
  exact (hs.norm.mul_right (Real.exp (|t| / 2))).of_norm_bounded
    (fun i => norm_wave_term_le _ _ (strip i) le_rfl)

/-- Unordered partial sums converge uniformly on each bounded interval. -/
theorem wave_uniformOn {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (strip : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (R : ℝ) :
    TendstoUniformlyOn (fun s : Finset ι => fun t : ℝ =>
      ∑ i ∈ s, coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ)))
      (wave z m) atTop (Set.Icc (-R) R) :=
  tendstoUniformlyOn_tsum
    (f := fun i (t : ℝ) => coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ)))
    (hs.norm.mul_right (Real.exp (R / 2)))
    (fun i _ ht => norm_wave_term_le _ _ (strip i) (abs_le.mpr ht))

theorem continuous_wave {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (strip : ∀ i, 0 < (z i).re ∧ (z i).re < 1) : Continuous (wave z m) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : ContinuousOn (wave z m) (Set.Icc (-(|t| + 1)) (|t| + 1)) := by
    apply (wave_uniformOn hs strip (|t| + 1)).continuousOn (Frequently.of_forall ?_)
    intro s
    exact continuousOn_finsetSum _ fun i _ => by fun_prop
  have ht := abs_lt.mp (show |t| < |t| + 1 by linarith)
  exact hc.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- On the critical line, translating the observation time multiplies the
summand by a unit phase, so its modulus of continuity at zero works everywhere. -/
private theorem uniformContinuous_term (c ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    UniformContinuous (fun t : ℝ => c * Complex.exp ((ρ - 1 / 2) * (t : ℂ))) := by
  let E (t : ℝ) := Complex.exp ((ρ - 1 / 2) * (t : ℂ))
  have hE (t : ℝ) : ‖E t‖ = 1 := by
    simpa [E, hρ] using norm_wave_term 1 ρ t
  have hc : Continuous (fun t : ℝ => c * E t) := by unfold E; fun_prop
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have h := hd (show dist (x - y) 0 < δ by rwa [dist_zero_right, ← dist_eq_norm])
  have hsum : E (x - y) * E y = E x := by
    unfold E
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, sub_add_cancel]
  have heq : c * E x - c * E y = (c * E (x - y) - c * E 0) * E y := by
    rw [sub_mul, mul_assoc, hsum]
    simp [E]
  change dist (c * E x) (c * E y) < ε
  rw [dist_eq_norm, heq, norm_mul, hE, mul_one]
  rwa [← dist_eq_norm]

/-- Critical-line data give a uniform limit on the entire real line. -/
theorem uniformContinuous_wave_on_line {z : ι → ℂ} {m : ι → ℕ}
    (hs : Summable (coeff z m)) (line : ∀ i, (z i).re = 1 / 2) :
    UniformContinuous (wave z m) := by
  let f := fun i (t : ℝ) => coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ))
  have hlim : TendstoUniformly (fun s : Finset ι => fun t => ∑ i ∈ s, f i t)
      (wave z m) atTop :=
    tendstoUniformly_tsum (f := f) hs.norm (fun i t => by
      dsimp only [f]
      rw [norm_wave_term, line]
      simp)
  apply hlim.uniformContinuous (Frequently.of_forall ?_)
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact uniformContinuous_const
  | @insert i s hi ih =>
    have hf : UniformContinuous (f i) := uniformContinuous_term _ _ (line i)
    simpa only [Finset.sum_insert hi] using hf.add ih

theorem wave_on_line {z : ι → ℂ} (m : ι → ℕ) (line : ∀ i, (z i).re = 1 / 2) (t : ℝ) :
    wave z m t = infiniteKernel (fun i => ‖coeff z m i‖) (fun i => (z i).im) t := by
  unfold wave infiniteKernel
  apply tsum_congr
  intro i
  have den : z i * (1 - z i) = (((1 / 2 : ℝ) ^ 2 + (z i).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simp [Complex.mul_re, line]
      ring
    · rw [Complex.ofReal_im]
      simp [Complex.mul_im, line]
      <;> ring
  have hc : coeff z m i = (((m i : ℝ) / ((1 / 2 : ℝ) ^ 2 + (z i).im ^ 2) : ℝ) : ℂ) := by
    rw [coeff, den, Complex.ofReal_div, Complex.ofReal_natCast]
  have he : (z i - 1 / 2) * (t : ℂ) = ((t * (z i).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, line] <;> ring
  dsimp only
  have hp : 0 ≤ (m i : ℝ) / ((1 / 2 : ℝ) ^ 2 + (z i).im ^ 2) := by positivity
  rw [hc, Complex.norm_of_nonneg hp, he, ZeroOrdinate.phase]

theorem mass_bound {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (line : ∀ i, (z i).re = 1 / 2) (t : ℝ) :
    ‖wave z m t‖ ≤ (wave z m 0).re := by
  rw [wave_on_line m line t, wave_on_line m line 0, infiniteKernel_zero _ _ hs.norm,
    Complex.ofReal_re]
  exact infiniteKernel_mass_bound _ _ hs.norm (fun _ => norm_nonneg _) t

theorem gram {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (line : ∀ i, (z i).re = 1 / 2) (s : Finset κ) (time : κ → ℝ) (a : κ → ℂ) :
    0 ≤ (ZeroSamplingQuadratic.form s
      (fun i j => wave z m (time i - time j)) a).re := by
  simp only [wave_on_line m line]
  exact infiniteKernel_positive_definite _ _ hs.norm (fun _ => norm_nonneg _) s time a

def zetaWave := wave (fun r : ActualZero => (r : ℂ)) (fun r => zeroMult (r : ℂ))

/-- Continuity for all actual zeros with their analytic multiplicities.
Only the open strip and absolute summability enter the proof. -/
theorem continuous_zetaWave : Continuous zetaWave :=
  continuous_wave (z := fun r : ActualZero => (r : ℂ)) (m := fun r => zeroMult (r : ℂ))
    paired_reciprocal_summable (fun r => r.property.2)

/-- Equivalence of bounds, without assuming either one. -/
theorem zeta_word_bound_iff (B : ℝ) :
    (∀ w, ‖zetaWave (word w)‖ ≤ B) ↔ ∀ t, ‖zetaWave t‖ ≤ B :=
  word_bound_iff continuous_zetaWave B

theorem zeta_zero : zetaWave 0 = (reciprocalConstant : ℂ) := by
  simpa [zetaWave, wave, coeff] using paired_reciprocal_tsum

theorem zeta_bound (rh : RiemannHypothesis) (t : ℝ) : ‖zetaWave t‖ ≤ reciprocalConstant := by
  have h : ‖zetaWave t‖ ≤ (zetaWave 0).re :=
    mass_bound (z := fun r : ActualZero => (r : ℂ)) (m := fun r => zeroMult (r : ℂ))
      paired_reciprocal_summable (fun r => RH_implies_on_line rh r.property) t
  rwa [zeta_zero, Complex.ofReal_re] at h

/-- GRH upgrades continuity to uniform continuity for any summable family of
strip zeros of a Dirichlet character, including imprimitive characters. -/
theorem uniformContinuous_character_wave (grh : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ι → ℂ} {m : ι → ℕ}
    (hz : ∀ i, 0 < (z i).re ∧ (z i).re < 1 ∧ χ.LFunction (z i) = 0)
    (hs : Summable (coeff z m)) : UniformContinuous (wave z m) :=
  uniformContinuous_wave_on_line hs
    (fun i => grh q χ (z i) (hz i).1 (hz i).2.1 (hz i).2.2)

/-- The rational field suffices for this upgrade of the actual zeta trace. -/
theorem uniformContinuous_zetaWave (rh : RiemannHypothesis) : UniformContinuous zetaWave :=
  uniformContinuous_wave_on_line (z := fun r : ActualZero => (r : ℂ))
    (m := fun r => zeroMult (r : ℂ)) paired_reciprocal_summable
    (fun r => RH_implies_on_line rh r.property)

/-- The ERH input from the GRH program gives both uniform continuity
statements. The character family still needs its own summability proof. -/
theorem uniformContinuous_of_erh (erh : FieldLines) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ι → ℂ} {m : ι → ℕ}
    (hz : ∀ i, 0 < (z i).re ∧ (z i).re < 1 ∧ χ.LFunction (z i) = 0)
    (hs : Summable (coeff z m)) :
    UniformContinuous zetaWave ∧ UniformContinuous (wave z m) :=
  ⟨uniformContinuous_zetaWave (TwoPrimeMesh.rh_of_fieldLines erh),
    uniformContinuous_character_wave (AllConductorPrimorial.of_openAI_erh erh) χ hz hs⟩

theorem character_gram (grh : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ι → ℂ} {m : ι → ℕ}
    (hz : ∀ i, 0 < (z i).re ∧ (z i).re < 1 ∧ χ.LFunction (z i) = 0)
    (hs : Summable (coeff z m)) (s : Finset κ) (w : κ → ℤ × ℤ) (a : κ → ℂ) :
    0 ≤ (ZeroSamplingQuadratic.form s
      (fun i j => wave z m (word (w i) - word (w j))) a).re :=
  gram hs (fun i => grh q χ (z i) (hz i).1 (hz i).2.1 (hz i).2.2) s (word ∘ w) a

/-- The contribution of a single pole after affine subtraction at 0 and 1. -/
theorem subtract_endpoints (r s : ℂ) (hr : r ≠ 0) (hr' : 1 - r ≠ 0) (h : s - r ≠ 0) :
    1 / (s - r) + (1 - s) / r - s / (1 - r) =
      s * (1 - s) / (r * (1 - r) * (s - r)) := by
  field_simp
  ring

/-- Converse with explicit analytic obligations. The residue is taken on a punctured
neighborhood. The continuation must agree with the original transform there. -/
theorem line_of_mellin (f : ℝ → ℂ) (B : ℝ) (hf : Continuous f) (z : ι → ℂ) (m : ι → ℕ)
    (hstrip : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (hm : ∀ i, 0 < m i)
    (href : ∀ i, ∃ j, (z j).re = 1 - (z i).re)
    (R : ℂ → ℂ)
    (hres : ∀ i, 1 / 2 < (z i).re →
      Tendsto (fun s => (s - z i) * R s) (𝓝[≠] (z i)) (𝓝 (coeff z m i)))
    (hcont : (∀ t, ‖f t‖ ≤ B) → ∀ r : ℂ, 1 / 2 < r.re →
      ∃ F : ℂ → ℂ, ContinuousAt F r ∧ F =ᶠ[𝓝[≠] r] R)
    (hword : ∀ w, ‖f (word w)‖ ≤ B) : ∀ i, (z i).re = 1 / 2 := by
  have upper (i : ι) : (z i).re ≤ 1 / 2 := by
    by_contra! h
    obtain ⟨F, hF, he⟩ := hcont ((word_bound_iff hf B).mp hword) (z i) h
    have ht : Tendsto (fun s => (s - z i) * F s) (𝓝[≠] (z i)) (𝓝 0) := by
      have ha : ContinuousAt (fun s => (s - z i) * F s) (z i) :=
        (continuousAt_id.sub continuousAt_const).mul hF
      simpa using ha.continuousWithinAt (s := ({z i} : Set ℂ)ᶜ) |>.tendsto
    have hz : coeff z m i = 0 :=
      tendsto_nhds_unique (hres i h) (ht.congr' (by
        filter_upwards [he] with s hs
        simp only [hs]))
    have h0 : z i ≠ 0 := by
      intro e
      simpa [e] using (hstrip i).1
    have h1 : 1 - z i ≠ 0 := sub_ne_zero.mpr (by
      intro e
      simpa [← e] using (hstrip i).2)
    exact (div_ne_zero (Nat.cast_ne_zero.mpr (hm i).ne') (mul_ne_zero h0 h1)) hz
  intro i
  obtain ⟨j, hj⟩ := href i
  linarith [upper i, upper j]

/-- The zeta specialization of the Mellin converse. Continuity, reflection,
strip membership and positive multiplicities are discharged here. The two
analytic assertions about the same transform R remain explicit. -/
theorem rh_iff_zeta_word_bound_of_mellin (R : ℂ → ℂ)
    (hres : ∀ r : ActualZero, 1 / 2 < (r : ℂ).re →
      Tendsto (fun s => (s - (r : ℂ)) * R s) (𝓝[≠] (r : ℂ))
        (𝓝 ((zeroMult (r : ℂ) : ℂ) / ((r : ℂ) * (1 - (r : ℂ))))))
    (hcont : (∀ t, ‖zetaWave t‖ ≤ reciprocalConstant) → ∀ r : ℂ, 1 / 2 < r.re →
      ∃ F : ℂ → ℂ, ContinuousAt F r ∧ F =ᶠ[𝓝[≠] r] R) :
    RiemannHypothesis ↔ ∀ w, ‖zetaWave (word w)‖ ≤ reciprocalConstant := by
  refine ⟨fun rh w => zeta_bound rh _, fun hw => ?_⟩
  have hline := line_of_mellin zetaWave reciprocalConstant continuous_zetaWave
    (fun r : ActualZero => (r : ℂ)) (fun r => zeroMult (r : ℂ))
    (fun r => r.property.2) (fun r => zetaSeam.one_le_mult _ r.property)
    (fun r => ⟨⟨Zeta23.reflect r, zeta_reflect_zero _ r.property⟩, Zeta23.reflect_re _⟩)
    R hres hcont hw
  exact RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
    (fun s hz h0 h1 => hline ⟨s, hz, h0, h1⟩)

/-- A common comparison for regular data. The geometric construction gives a growing
lower bound even without prime excess. The arithmetic upper bound needs excess. -/
structure Comparison (Data Family : Type*) where
  primeExcess : Data → Prop
  admissible : Data → Family → Prop
  excess : Data → Family → ℕ → ℝ
  upper : ∀ d, primeExcess d → ∀ a, admissible d a → ∀ᶠ n in atTop, excess d a n ≤ 1
  lower : ∀ d, ∃ a, admissible d a ∧ Tendsto (excess d a) atTop atTop

variable {Data Family : Type*}

theorem no_prime_excess (c : Comparison Data Family) (d : Data) : ¬ c.primeExcess d := by
  intro h
  obtain ⟨a, ha, hg⟩ := c.lower d
  obtain ⟨n, hu, hl⟩ := ((c.upper d h a ha).and (hg.eventually (eventually_gt_atTop 1))).exists
  exact (not_lt_of_ge hu) hl

/-- The prime-excess implication must be supplied for the same regular data.
This interface allows a Galois extension to be chosen after a field obstruction. -/
def PrimeTarget (c : Comparison Data Family) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ContinuedZeta K Z →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re ≠ 1 / 2 → ∃ d, c.primeExcess d

theorem field_lines (c : Comparison Data Family) (h : PrimeTarget c) : FieldLines := by
  intro K _ _ Z hZ s h0 h1 hz
  by_contra hn
  obtain ⟨d, hd⟩ := h K Z hZ s h0 h1 hz hn
  exact no_prime_excess c d hd

theorem transfer (c : Comparison Data Family) (h : PrimeTarget c) :
    RiemannHypothesis ∧ Goldbach.GRH ∧ ∀ w, ‖zetaWave (word w)‖ ≤ reciprocalConstant := by
  have rh := TwoPrimeMesh.rh_of_fieldLines (field_lines c h)
  exact ⟨rh, AllConductorPrimorial.of_openAI_erh (field_lines c h), fun w => zeta_bound rh _⟩

/-- Exact type adapter for the entire pole-cleared Dedekind theorem.
The argument 'main' remains external on this toolchain. -/
theorem of_dedekind_theorem
    (main : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) :
    RiemannHypothesis ∧ Goldbach.GRH ∧
      ∀ w, 0 ≤ reciprocalConstant ^ 2 - ‖zetaWave (word w)‖ ^ 2 := by
  have fields := AllConductorPrimorial.fieldLines_of_dedekind
    (AllConductorPrimorial.continued_of_openAI main)
  have rh := TwoPrimeMesh.rh_of_fieldLines fields
  refine ⟨rh, AllConductorPrimorial.of_openAI_erh fields, fun w => sub_nonneg.mpr ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (zeta_bound rh (word w)) 2

run_cmd do
  for decl in [``dense_words, ``word_bound_iff, ``norm_wave_term, ``norm_wave_term_le,
      ``summable_wave, ``wave_uniformOn, ``continuous_wave, ``uniformContinuous_wave_on_line,
      ``wave_on_line, ``mass_bound, ``gram, ``continuous_zetaWave, ``zeta_word_bound_iff,
      ``zeta_zero, ``zeta_bound, ``uniformContinuous_character_wave,
      ``uniformContinuous_zetaWave, ``uniformContinuous_of_erh, ``character_gram,
      ``subtract_endpoints, ``line_of_mellin, ``rh_iff_zeta_word_bound_of_mellin,
      ``no_prime_excess, ``field_lines, ``transfer, ``of_dedekind_theorem] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
