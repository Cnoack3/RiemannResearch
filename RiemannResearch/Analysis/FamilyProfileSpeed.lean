import RiemannResearch.Analysis.ParabolicGrowth

/-!
# Fixed member penalties in the countable-family speed test

Source: C. Noack, Prime phases and the Airy sheet, Corollary 11.
The aggregate profile can have arbitrarily small positive member
weights. Each individual peak estimate is used only after that member
is fixed. No conductor-uniform limit is assumed.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ArithmeticKPZ

variable {ι : Type*} {Z : ℝ → ℝ} {Y : ι → ℝ → ℝ} {d : ι → ℝ} {D : ℝ}

theorem dominated_family_peaks
    (upper : ∀ i, d i ≤ D)
    (near : ∀ p : ℝ, 0 < p → p < D → ∃ i, p < d i)
    (peaks : ∀ i, Peaks (Y i) (d i))
    (dom : ∀ i, ∃ k : ℝ, ∀ v, Y i v ≤ Real.exp k * Z v) :
    Peaks Z D := by
  intro p hp hpD
  obtain ⟨i,hi⟩ := near p hp hpD
  obtain ⟨q,hpq,hqi⟩ := exists_between hi
  obtain ⟨k,hk⟩ := dom i
  filter_upwards [peaks i q (hp.trans hpq) hqi, eventually_ge_atTop (k / (q-p)),
    eventually_ge_atTop 0] with U hU hU' hu
  obtain ⟨u,hu1,hu2,hh⟩ := hU
  refine ⟨u,hu1,hu2,?_⟩
  intro v hv
  have hlen : Real.exp (-(4 * (D-p))*U) ≤ Real.exp (-(4 * (d i-q))*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [upper i]) hu)
  have hv' := hh v ⟨(sub_le_sub_left hlen u).trans hv.1,hv.2⟩
  refine ⟨hv'.1,?_⟩
  have hl := (div_le_iff₀ (sub_pos.mpr hpq)).mp hU'
  apply le_of_mul_le_mul_left _ (Real.exp_pos k)
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show k + p*U ≤ q*U by linarith only [hl])).trans
    (hv'.2.trans (hk v))

/-- The same limiting slope for the two evolutions in matched clocks. -/
theorem dominated_family_speeds
    (hD : 0 ≤ D) (upper : ∀ i, d i ≤ D)
    (near : ∀ p : ℝ, 0 < p → p < D → ∃ i, p < d i)
    (peaks : ∀ i, Peaks (Y i) (d i))
    (dom : ∀ i, ∃ k : ℝ, ∀ v, Y i v ≤ Real.exp k * Z v)
    (henv : Envelope Z D) (hm : Measurable Z)
    {K : ℝ → ℝ → ℝ} (hk : Shape K) (hmk : ∀ t, Measurable (K t)) :
    Speed (airy Z K) (D^2/4) ∧ Speed (kpz Z K) (D^2/4) := by
  have hh := dominated_family_peaks upper near peaks dom
  exact ⟨airy_speed hD henv hh hk,kpz_speed hD henv hh hk hm hmk⟩

/-- info: 'RiemannResearch.Analysis.ArithmeticKPZ.dominated_family_peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dominated_family_peaks
/-- info: 'RiemannResearch.Analysis.ArithmeticKPZ.dominated_family_speeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dominated_family_speeds

end RiemannResearch.Analysis.ArithmeticKPZ
