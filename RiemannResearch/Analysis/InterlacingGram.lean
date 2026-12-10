import RiemannResearch.Analysis.InterlacingMinor
import RiemannResearch.Analysis.PrimeGramAndreief

/-!
# Signed interlacing loss for a finite frequency measure

Section 3 of `PRIME_ORDINATE_GRAM_CURVATURE.md` compares the physical
Gram determinant with the moment determinant of the same measure.
Integrating the squared-minor inequality by Andréief includes atoms,
coincident frequencies, and measures of arbitrary finite mass.
-/
noncomputable section
open Matrix Finset Set MeasureTheory Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def frequencyGram {n : ℕ} (μ : Measure ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ t, star (wave (2*Real.pi) (u i) (t-1/2)) *
    wave (2*Real.pi) (u j) (t-1/2) ∂μ

def frequencyMoment (μ : Measure ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ t, t^(i.val+j.val) ∂μ

def coalescentGram {n : ℕ} (μ : Measure ℝ) (u : Fin n → ℝ) : ℝ :=
  ‖alternantScale (2*Real.pi) u‖^2 * (∏ j : Fin n, 1/(j.val.factorial:ℝ))^2 *
    (frequencyMoment μ n).det

theorem continuous_integrable_of_compact_ae {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [NormedAddCommGroup E]
    [SecondCountableTopologyEither X E] {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hs : IsCompact s) (hμ : ∀ᵐ x ∂μ, x ∈ s) {f : X → E} (hf : Continuous f) :
    Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ:=μ) hs
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] using h

private theorem frequency_cube_support {n : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), x ∈ Set.Icc (fun _ ↦ (0:ℝ)) (fun _ ↦ 1) := by
  have h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i, x i ∈ Set.Icc (0:ℝ) 1 :=
    eventually_all.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n ↦ μ) (i:=i)).eventually hμ
  exact h.mono fun _ H ↦ ⟨fun i ↦ (H i).1, fun i ↦ (H i).2⟩

/-- Complex Andréief identity before taking real parts. -/
theorem frequencyGram_integral_identity {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (u : Fin n → ℝ) :
    (((∫ x, ‖fourierAlternant (2 * Real.pi) (fun i ↦ x i - 1 / 2) u‖ ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ μ)) : ℝ) : ℂ) = (n.factorial : ℂ) * (frequencyGram μ u).det := by
  let w := fun (j : Fin n) (t : ℝ) ↦ wave (2*Real.pi) (u j) (t-1/2)
  have hm (i j : Fin n) : Integrable (fun t ↦ star (w i t)*w j t) μ :=
    continuous_integrable_of_compact_ae isCompact_Icc hμ (by dsimp [w,wave]; fun_prop)
  have H := andreief_integral μ (fun j t ↦ star (w j t)) w hm
  have he (x : Fin n → ℝ) :
      (Matrix.of fun i j ↦ star (w i (x j))).det * (Matrix.of fun i j ↦ w i (x j)).det =
      ((‖fourierAlternant (2*Real.pi) (fun i ↦ x i-1/2) u‖^2:ℝ):ℂ) := by
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ w j (x i)
    change A.conjTranspose.det * A.transpose.det = _
    rw [Matrix.det_conjTranspose,Matrix.det_transpose,mul_comm]
    change A.det * star A.det = ((‖A.det‖^2:ℝ):ℂ)
    simp [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  simp_rw [he] at H
  rw [integral_complex_ofReal] at H
  simpa [frequencyGram, w] using H

private theorem squared_fourier_integral {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0:ℝ) 1) (u : Fin n → ℝ) :
    (∫ x, ‖fourierAlternant (2*Real.pi) (fun i ↦ x i-1/2) u‖^2 ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      n.factorial*(frequencyGram μ u).det.re := by
  simpa using congrArg Complex.re (frequencyGram_integral_identity μ hμ u)

theorem frequencyGram_det_im_zero {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (u : Fin n → ℝ) :
    (frequencyGram μ u).det.im = 0 := by
  have H : (n.factorial : ℝ) * (frequencyGram μ u).det.im = 0 := by
    simpa using (congrArg Complex.im (frequencyGram_integral_identity μ hμ u)).symm
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

private theorem squared_coalescent_integral {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0:ℝ) 1) (u : Fin n → ℝ) :
    (∫ x, coalescentMinor (2*Real.pi) (fun i ↦ x i-1/2) u ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      n.factorial * coalescentGram μ u := by
  let f : Fin n → ℝ → ℝ := fun j t ↦ t^j.val
  have H := andreief_real μ f f (fun i j ↦ continuous_integrable_of_compact_ae isCompact_Icc hμ (by dsimp [f]; fun_prop))
  have he (x : Fin n → ℝ) :
      (Matrix.of fun i j ↦ f i (x j)).det = (Matrix.vandermonde x).det :=
    Matrix.det_transpose _
  simp_rw [he, ← sq] at H
  have hM : (Matrix.of fun i j ↦ ∫ t, f i t*f j t ∂μ) = frequencyMoment μ n := by
    ext i j
    simp [f,frequencyMoment,pow_add]
  rw [hM] at H
  simp_rw [coalescentMinor, dividedAlternant_eq, Matrix.det_vandermonde_sub, mul_pow]
  rw [integral_const_mul,integral_mul_const,H]
  unfold coalescentGram
  ring

/-- The signed finite-cutoff bound with the actual moment determinant, all
real nodes and every finite positive measure supported on the unit interval. -/
theorem frequencyGram_signed_interlacing {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0:ℝ) 1) (u : Fin n → ℝ)
    {l h : ℝ} (hh : 0 ≤ h) (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    coalescentGram μ u - (frequencyGram μ u).det.re ∈
      Set.Icc 0 (coalescentGram μ u * min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2)) := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let E := fun x : Fin n → ℝ ↦ ‖fourierAlternant (2*Real.pi) (fun i ↦ x i-1/2) u‖^2
  let B := fun x : Fin n → ℝ ↦ coalescentMinor (2*Real.pi) (fun i ↦ x i-1/2) u
  let r := min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2)
  have hs := frequency_cube_support (n:=n) hμ
  have hb : Integrable B ν := continuous_integrable_of_compact_ae isCompact_Icc hs (by
    dsimp [B,coalescentMinor,dividedAlternant]; fun_prop)
  have he : Integrable E ν := continuous_integrable_of_compact_ae isCompact_Icc hs (by
    dsimp [E,fourierAlternant,wave]; fun_prop)
  have hpt : ∀ᵐ x ∂ν, B x - E x ∈ Set.Icc 0 (B x*r) := hs.mono fun x hx ↦
    fourier_minor_signed_loss _ u (fun i ↦ abs_le.mpr ⟨by linarith [hx.1 i],by linarith [hx.2 i]⟩) hh hu
  have hp := integral_nonneg_of_ae (hpt.mono fun x hx ↦ hx.1)
  have hq := integral_mono_ae (hb.sub he) (hb.mul_const r) (hpt.mono fun x hx ↦ hx.2)
  have hB : (∫ x, B x ∂ν) = n.factorial * coalescentGram μ u := squared_coalescent_integral μ hμ u
  have hE : (∫ x, E x ∂ν) = n.factorial * (frequencyGram μ u).det.re := squared_fourier_integral μ hμ u
  change (∫ x, B x-E x ∂ν) ≤ ∫ x, B x*r ∂ν at hq
  rw [integral_sub hb he,hB,hE,← mul_sub] at hp hq
  rw [integral_mul_const,hB,mul_assoc] at hq
  have hN : 0 < (n.factorial:ℝ) := by positivity
  exact ⟨nonneg_of_mul_nonneg_right hp hN, (mul_le_mul_iff_right₀ hN).mp hq⟩

end RiemannResearch.Analysis.PrimeGramCurvature
