import RiemannResearch.Analysis.FMZCriticalSignedRate
import RiemannResearch.Analysis.FMZSplitFrequencyTails

/-! # A translated-line bound for arbitrary real angular frequencies -/
noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem real_axis_fifth {d : ℕ} (v : Mode d →+ ℝ) (i : Fin d)
    {T L A Q b : ℝ} (hb : 1/(Real.pi*Real.exp 1) ≤ b) (hT : 0 < T) (hL : 1 ≤ L) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hcount : ‖rawMode T 0‖ ≤ A * L)
    (haxis : ∀ j : Mode d, (∃ n : ℤ, n ≠ 0 ∧ axisLine i n = j) →
      ‖rawMode T (v j)‖ ≤ b+(Q/L)*(1+‖j‖)^2)
    (a : Mode d → ℂ) (ha : Summable (energy a))
    (Z : Mode d → ℝ) (hZ : ∀ k, 0 ≤ Z k) (hZs : Summable fun k => ‖a k‖*Z k)
    (herr : ∀ k, ‖signedMode T (v k)‖ ≤ Z k+(Q/L)*(1+‖k‖)^2) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖*Z k) + axisConstant d *
      ((A + b + 50 * Q) / L ^ (1 / 5 : ℝ)) * energyNorm a := by
  let x := L ^ (1 / 5 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  have hpow : x ^ 5 = L := by
    change (L ^ (1 / 5 : ℝ)) ^ 5 = L
    rw [← Real.rpow_natCast (L ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hL0.le]
    norm_num
  let h := ⌊x ^ 4⌋₊ + 1
  have hh : 1 ≤ h := Nat.le_add_left 1 _
  have hl : x ^ 4 ≤ (h : ℝ) := by
    dsimp only [h]
    push_cast
    exact (Nat.lt_floor_add_one (x ^ (4 : ℕ))).le
  have hu : (h : ℝ) ≤ 2 * x ^ 4 := by
    change ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ x ^ 4), one_le_pow₀ hx (n := 4)]
  have hb0 : 0 ≤ b := (show 0 ≤ 1/(Real.pi*Real.exp 1) by positivity).trans hb
  have hE := div_nonneg hQ hL0.le
  have H := fifth_scale hx hA hb0 hQ hE (norm_nonneg (rawMode T 0))
    (by simpa only [hpow] using hcount) (by rw [hpow, div_mul_cancel₀ _ hL0.ne']) hl hu
  apply real_signed_with_envelope hh v i hT hE (by positivity) hb0 hb H.1 H.2 _ a ha Z hZ hZs (fun k _ => herr k)
  intro j hj hne
  obtain ⟨n,_,_,hn⟩ := mem_lineSegment.mp hj
  have hn0 : n ≠ 0 := by rintro rfl; exact hne (hn.symm.trans (map_zero _))
  have hr : ‖j‖ ≤ 4*(h:ℝ) := by simpa using norm_mem_axisLine i hj
  apply le_trans _ H.2
  exact (haxis j ⟨n,hn0,hn⟩).trans (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖j‖) (by linarith : 1+‖j‖ ≤ 1+4*(h:ℝ)) 2) hE))

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
