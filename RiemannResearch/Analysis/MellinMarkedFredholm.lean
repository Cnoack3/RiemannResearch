import RiemannResearch.Probability.DeterminantalSpectralCount
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Star.Real

/-!
# A finite positive determinant for horizontal Mellin marks

Source: user-provided *Tracy–Widom, Airy/KPZ, and Mellin Rigidity*,
§7, priorities 2, 5, 7 and 8. The agenda asks for a determinant
that detects a single labelled mark. Here the finite determinant is that of a
positive Gram perturbation of the identity. Its two-dimensional formula
keeps the complete doubled-frequency correction. This construction does not
identify the matrix with an Airy correlation kernel.
-/

noncomputable section
open Matrix Filter Topology
open scoped BigOperators ComplexOrder

namespace RiemannResearch.Analysis.MellinMarkedFredholm

variable {ι κ : Type*}

private theorem sum_le_product (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      1 + (x i + ∑ j ∈ s, x j) ≤ (1 + x i) * (1 + ∑ j ∈ s, x j) := by
        nlinarith only [mul_nonneg (hx i) (Finset.sum_nonneg (fun j _ => hx j) : 0 ≤ ∑ j ∈ s, x j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hx i])

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A dimension-independent trace sandwich at every nonnegative test strength. -/
theorem det_trace_bounds {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    1 + t * Q.trace ≤ (1 + t • Q).det ∧ (1 + t • Q).det ≤ Real.exp (t * Q.trace) := by
  rw [hQ.isHermitian.det_one_add_smul_eq_prod, hQ.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.mul_sum]
  have hx (i : ι) : 0 ≤ t * hQ.isHermitian.eigenvalues i := mul_nonneg ht (hQ.eigenvalues_nonneg i)
  constructor
  · exact sum_le_product Finset.univ _ hx
  · rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _; linarith [hx i]
    · intro i _; simpa [add_comm] using Real.add_one_le_exp (t * hQ.isHermitian.eigenvalues i)

/-- The real and imaginary coordinates of a marked unit phase, with one row
per occurrence. Identical phases and repeated labels are allowed. -/
def phaseRows (w θ : κ → ℝ) : Matrix κ (Fin 2) ℝ :=
  fun i => ![w i * Real.cos (θ i), w i * Real.sin (θ i)]

def phaseGram (w θ : κ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (phaseRows w θ).conjTranspose * phaseRows w θ

theorem phaseGram_trace (w θ : κ → ℝ) : (phaseGram w θ).trace = ∑ i, (w i)^2 := by
  rw [phaseGram, Matrix.trace_mul_comm, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    star_trivial]
  change (w i * Real.cos (θ i)) * (w i * Real.cos (θ i)) +
    (w i * Real.sin (θ i)) * (w i * Real.sin (θ i)) = (w i)^2
  linear_combination (w i)^2 * Real.sin_sq_add_cos_sq (θ i)

/-- A signed sine/cosine Fourier coefficient can cancel, while the trace
keeps every squared mark. The second harmonic below accounts for all pairs. -/
theorem phaseGram_det_exact (w θ : κ → ℝ) (t : ℝ) :
    (1 + t • phaseGram w θ).det =
      1 + t * (∑ i, (w i)^2) + t^2 / 4 * ((∑ i, (w i)^2)^2 -
        (∑ i, (w i)^2 * Real.cos (2 * θ i))^2 -
        (∑ i, (w i)^2 * Real.sin (2 * θ i))^2) := by
  let G := phaseGram w θ
  have htr : G 0 0 + G 1 1 = ∑ i, (w i)^2 := by
    simpa [G, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using phaseGram_trace w θ
  have hc : G 0 0 - G 1 1 = ∑ i, (w i)^2 * Real.cos (2 * θ i) := by
    simp only [G, phaseGram, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ * (w i * Real.cos (θ i)) - _ * (w i * Real.sin (θ i)) = _
    simp [phaseRows, two_mul, Real.cos_add]
    ring
  have hs : 2 * G 0 1 = ∑ i, (w i)^2 * Real.sin (2 * θ i) := by
    simp only [G, phaseGram, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [phaseRows, two_mul, Real.sin_add]
    ring
  have hsym : G 1 0 = G 0 1 := by
    simp only [G, phaseGram, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro i _
    apply mul_comm
  change (1 + t • G).det = _
  rw [← hc, ← hs, ← htr, Matrix.det_fin_two]
  simp [Matrix.add_apply, Matrix.smul_apply, hsym]
  ring

/-- Even a completely clustered ordinate retains its entire mark energy.
In particular, reflection-odd amplitudes at one phase contribute both squares. -/
theorem coincident_phase_det (w : κ → ℝ) (φ t : ℝ) :
    (1 + t • phaseGram w (fun _ => φ)).det = 1 + t * ∑ i, (w i)^2 := by
  rw [phaseGram_det_exact, ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination -(t^2 * (∑ i, (w i)^2)^2 / 4) * Real.sin_sq_add_cos_sq (2 * φ)

theorem reflected_pair_det (a φ t : ℝ) :
    (1 + t • phaseGram (![a, -a] : Fin 2 → ℝ) (fun _ => φ)).det = 1 + 2 * t * a^2 := by
  rw [coincident_phase_det]
  simp [Fin.sum_univ_two]
  ring

/-- Unnormalised detection is uniform in the phases, multiplicities, and all
additional labels. A strength t sees at least t times any one squared mark. -/
theorem single_mark_det_gap (w θ : κ → ℝ) (j : κ) {t : ℝ} (ht : 0 ≤ t) :
    t * (w j)^2 ≤ (1 + t • phaseGram w θ).det - 1 := by
  have he := (det_trace_bounds (Matrix.posSemidef_conjTranspose_mul_self (phaseRows w θ)) ht).1
  change 1 + t * (phaseGram w θ).trace ≤ (1 + t • phaseGram w θ).det at he
  rw [phaseGram_trace] at he
  have hj : (w j)^2 ≤ ∑ i, (w i)^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ j)
  linarith [mul_le_mul_of_nonneg_left hj ht]

/-- For the reflection-odd Mellin amplitude sinh(L d), a displacement of at
least ε forces an excess of at least t(L ε)². Take L = log p for a prime. -/
theorem mellin_mark_det_gap (d θ : κ → ℝ) (j : κ) {L ε t : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hj : ε ≤ |d j|) (ht : 0 ≤ t) :
    t * (L * ε)^2 ≤ (1 + t • phaseGram (fun i => Real.sinh (L * d i)) θ).det - 1 := by
  apply le_trans _ (single_mark_det_gap (fun i => Real.sinh (L * d i)) θ j ht)
  apply mul_le_mul_of_nonneg_left _ ht
  have h : L * ε ≤ |Real.sinh (L * d j)| := by
    rw [Real.abs_sinh, abs_mul, abs_of_nonneg hL]
    exact (mul_le_mul_of_nonneg_left hj hL).trans (Real.self_le_sinh_iff.mpr (by positivity))
  simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hL hε) h 2

/-- At any fixed positive test strength, determinant convergence to one is
equivalent to vanishing total mark energy, even with varying sample sizes. -/
theorem det_tendsto_one_iff_energy_zero {α : Type*} (l : Filter α)
    {labels : α → Type*} [∀ a, Fintype (labels a)]
    (w θ : (a : α) → labels a → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a => (1 + t • phaseGram (w a) (θ a)).det) l (𝓝 1) ↔
      Tendsto (fun a => ∑ i, (w a i)^2) l (𝓝 0) := by
  have hb a := det_trace_bounds
    (Matrix.posSemidef_conjTranspose_mul_self (phaseRows (w a) (θ a))) ht.le
  change ∀ a, 1 + t * (phaseGram (w a) (θ a)).trace ≤
      (1 + t • phaseGram (w a) (θ a)).det ∧
      (1 + t • phaseGram (w a) (θ a)).det ≤ Real.exp (t * (phaseGram (w a) (θ a)).trace) at hb
  simp only [phaseGram_trace] at hb
  constructor
  · intro h
    have h0 : Tendsto (fun a => ((1 + t • phaseGram (w a) (θ a)).det - 1) / t) l (𝓝 0) := by
      simpa using (h.sub_const 1).div_const t
    apply squeeze_zero (fun a => Finset.sum_nonneg fun i _ => sq_nonneg _) _ h0
    intro a
    apply (le_div_iff₀ ht).mpr
    rw [mul_comm (∑ i, (w a i)^2) t]
    linarith only [(hb a).1]
  · intro h
    have ht0 : Tendsto (fun a => t * ∑ i, (w a i)^2) l (𝓝 0) := by simpa using h.const_mul t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ht0.const_add 1) (by simpa using ht0.rexp)
      (fun a => (hb a).1) (fun a => (hb a).2)

/-- The identity plus mass b on the first axis and a mark of mass a at
angle φ. Each nonnegative mass gives a positive semidefinite term of rank at most one. -/
def angleTest (b a φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 + b + a * Real.cos φ ^ 2, a * Real.cos φ * Real.sin φ],
    ![a * Real.cos φ * Real.sin φ, 1 + a * Real.sin φ ^ 2]]

private theorem det_angleTest (b a φ : ℝ) :
    (angleTest b a φ).det = 1 + b + a * ((1 + b) * Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [angleTest]
  ring

/-- The relative determinant for a displaced mark retains the component
perpendicular to the background and attenuates the aligned component. -/
theorem relative_det_angle_exact {b : ℝ} (hb : 0 ≤ b) (a φ : ℝ) :
    (angleTest b a φ).det / (angleTest b 0 φ).det =
      1 + a * Real.sin φ ^ 2 + (a * Real.cos φ ^ 2) / (1 + b) := by
  have hp : 0 < 1 + b := by linarith
  simp only [det_angleTest, zero_mul, add_zero]
  field_simp [hp.ne']
  ring

/-- Coincident and orthogonal spike directions give the two exact extremes. -/
theorem rank_one_relative_det {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    (angleTest b a 0).det / (angleTest b 0 0).det = 1 + a / (1 + b) ∧
    (angleTest b a (Real.pi / 2)).det / (angleTest b 0 (Real.pi / 2)).det = 1 + a := by
  constructor <;> simp [relative_det_angle_exact hb]

/-- As the background grows, only the perpendicular mark component survives
in the relative determinant. At angle zero a fixed nonzero mark disappears. -/
theorem relative_det_angle_tendsto (a φ : ℝ) :
    Tendsto (fun b : ℝ => (angleTest b a φ).det / (angleTest b 0 φ).det) atTop
      (𝓝 (1 + a * Real.sin φ ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (|a * Real.cos φ ^ 2| / ε),
    eventually_ge_atTop (0 : ℝ)] with b hB hb
  have hp : 0 < 1 + b := by linarith
  have hs : (1 + a * Real.sin φ ^ 2 + a * Real.cos φ ^ 2 / (1 + b)) -
      (1 + a * Real.sin φ ^ 2) = a * Real.cos φ ^ 2 / (1 + b) := by ring
  rw [Real.dist_eq, relative_det_angle_exact hb, hs, abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  nlinarith only [(div_le_iff₀ hε).mp hB, hε]

open ActualZeroOrdinate MontgomeryFormFactor

/-- Evaluate the analytic Mellin mark and prime angle on every copy through
height T. Take L = log p. There is no division by the occurrence count. -/
def actualDet (T L t : ℝ) : ℝ :=
  (1 + t • phaseGram (fun i : Copies T => Real.sinh (L * (i.1.1.re - 1/2)))
    (fun i : Copies T => L * i.1.1.im)).det

theorem actualDet_of_RH (h : RiemannHypothesis) (T L t : ℝ) : actualDet T L t = 1 := by
  have hc := (cofinal_fejer_critical_line_iff_RH.symm.trans cofinal_fejer_critical_line_iff).mp h
  have hz (i : Copies T) : Real.sinh (L * (i.1.1.re - 1/2)) = 0 := by
    simp [hc T _ i.1.2]
  have hw : (fun i : Copies T => Real.sinh (L * (i.1.1.re - 1/2))) = 0 := funext hz
  unfold actualDet
  rw [hw, phaseGram_det_exact]
  simp

/-- Once a fixed exceptional zero enters the cutoff it forces a positive
determinant excess at every later height. -/
theorem actualDet_persistent {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) {L t : ℝ}
    (hL : 0 ≤ L) (ht : 0 ≤ t) {T : ℝ} (hT : H ≤ T) :
    t * (L * |ρ.re - 1/2|)^2 ≤ actualDet T L t - 1 := by
  obtain ⟨hz, hi, hu⟩ := mem_cutoff.mp hρ
  have hm := mem_cutoff.mpr ⟨hz, hi, hu.trans hT⟩
  let j : Copies T := ⟨⟨ρ, hm⟩, ⟨0, multiplicity_pos hm⟩⟩
  exact mellin_mark_det_gap (fun i : Copies T => i.1.1.re - 1/2) (fun i => L * i.1.1.im)
    j hL (abs_nonneg _) le_rfl ht

/-- For a single fixed positive prime log and test strength, arbitrarily
small excess at cofinal heights already implies RH. This statement leaves
the actual arithmetic upper bound as an open input. -/
theorem riemannHypothesis_iff_cofinal_det {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ actualDet T L t < 1 + ε := by
  constructor
  · intro h ε he H
    exact ⟨H, le_rfl, by rw [actualDet_of_RH h]; linarith⟩
  · intro h
    apply (cofinal_fejer_critical_line_iff_RH.symm.trans cofinal_fejer_critical_line_iff).mpr
    intro H ρ hρ
    by_contra hoff
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    have he : 0 < t * (L * |ρ.re - 1/2|)^2 := by positivity
    obtain ⟨T, hT, hs⟩ := h _ he H
    linarith only [hs, actualDet_persistent hρ hL.le ht.le hT]

/-- info: 'RiemannResearch.Analysis.MellinMarkedFredholm.riemannHypothesis_iff_cofinal_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_iff_cofinal_det
/-- info: 'RiemannResearch.Analysis.MellinMarkedFredholm.phaseGram_det_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseGram_det_exact
/-- info: 'RiemannResearch.Analysis.MellinMarkedFredholm.mellin_mark_det_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mellin_mark_det_gap
/-- info: 'RiemannResearch.Analysis.MellinMarkedFredholm.det_tendsto_one_iff_energy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms det_tendsto_one_iff_energy_zero

end RiemannResearch.Analysis.MellinMarkedFredholm
