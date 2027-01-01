import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.SummableOrdinateKernel
import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.RH.PrimeLogPeriodRigidity

/-!
# The two-prime trace Gram test

The weights here are the complex reciprocal pairs, including multiplicities.
The forward estimates use a critical-line input. The tensor comparison step
is separated into two hypotheses on the *same* excess, after OpenAI,
The extended Riemann hypothesis for Dedekind zeta functions (2026),
Lemma 3.3, Definition 4.1, (5.1), Theorems 5.5 and 5.6.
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

theorem zeta_zero : zetaWave 0 = (reciprocalConstant : ℂ) := by
  simpa [zetaWave, wave, coeff] using paired_reciprocal_tsum

theorem zeta_bound (rh : RiemannHypothesis) (t : ℝ) : ‖zetaWave t‖ ≤ reciprocalConstant := by
  have h : ‖zetaWave t‖ ≤ (zetaWave 0).re :=
    mass_bound (z := fun r : ActualZero => (r : ℂ)) (m := fun r => zeroMult (r : ℂ))
      paired_reciprocal_summable (fun r => RH_implies_on_line rh r.property) t
  rwa [zeta_zero, Complex.ofReal_re] at h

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
  for decl in [``dense_words, ``word_bound_iff, ``wave_on_line, ``mass_bound, ``gram,
      ``zeta_zero, ``zeta_bound, ``character_gram, ``subtract_endpoints, ``line_of_mellin,
      ``no_prime_excess, ``field_lines, ``transfer, ``of_dedekind_theorem] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
