import RiemannResearch.Analysis.FZNearGram
import RiemannResearch.Analysis.FZFiniteTrace
import Mathlib.Tactic

/-!
# Uniform localization of the finite arithmetic test

The total omitted mass is at most 32400 (1+δ)^2 / S. There is no
lower bound on the spacing of the frequencies in this argument.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem lineAmplitude_le {n : ℕ} (hn : 1 ≤ n) : ‖lineAmplitude n‖ ≤ 1 := by
  rw [lineAmplitude, Complex.norm_exp, Real.exp_le_one_iff]
  have hh := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  rw [show -(1 / 2:ℂ) * (Real.log n : ℂ) = ↑(-Real.log n / 2 : ℝ) by push_cast; ring,
    Complex.ofReal_re]
  linarith

theorem spectrum_card (α : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :
    (retainedSpectrum α X N v M).support.card = M * ((5*N) * X) := by
  simp [retainedSpectrum, FrequencyList.product, eulerSpectrum, phaseSpectrum, taperSpectrum,
    Finset.card_disjSum, show 4*N+N = 5*N by omega]

theorem spectrum_weight (α : ℝ) {X : ℕ} (hx : 1 < X) (N : ℕ) (v : ℝ) (M : ℕ)
    (i : ℕ × (ℕ ⊕ ℕ) × ℕ) (hi : i ∈ (retainedSpectrum α X N v M).support) :
    ‖(retainedSpectrum α X N v M).weight i‖ ≤ 4 := by
  rcases i with ⟨m,j,k⟩
  obtain ⟨_,hk⟩ := Finset.mem_product.mp hi
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp hk
  have ht : ‖(taperSpectrum α X).weight k‖ ≤ 1 := by
    change k ∈ Finset.Icc 1 X at hk
    simp only [taperSpectrum, norm_mul]
    exact mul_le_one₀ (norm_taperEntry hx hk) (norm_nonneg _)
      (lineAmplitude_le (Finset.mem_Icc.mp hk).1)
  have he : ‖(eulerSpectrum α N).weight j‖ ≤ 4 := by
    cases j with
    | inl n =>
      have hn : 1 ≤ n := (Finset.mem_Icc.mp (show n ∈ Finset.Icc 1 (4*N) by
        simpa [eulerSpectrum] using hj)).1
      exact (lineAmplitude_le hn).trans (by norm_num)
    | inr n =>
      have hn : 1 ≤ n := (Finset.mem_Icc.mp (show n ∈ Finset.Icc 1 N by
        simpa [eulerSpectrum] using hj)).1
      simp only [eulerSpectrum, Sum.elim_inr, norm_mul, norm_neg, Complex.norm_ofNat]
      have hh : 1 ≤ 4*n := by omega
      have h := lineAmplitude_le hh
      nlinarith
  change ‖(phaseSpectrum v M).weight m *
    ((eulerSpectrum α N).weight j * (taperSpectrum α X).weight k)‖ ≤ 4
  rw [norm_mul, norm_mul, show ‖(phaseSpectrum v M).weight m‖ = 1 from Circle.norm_coe _, one_mul]
  simpa using mul_le_mul he ht (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)


theorem spectrum_total_weight (α : ℝ) {S δ : ℝ} (hs : 2 ≤ S) (hd : 0 < δ)
    {X : ℕ} (hx : 1 < X) (hX : (X : ℝ) ^ 2 ≤ S) (v : ℝ) :
    let p := retainedSpectrum α X (sectionLength S) v ⌈δ * Real.log S⌉₊
    (∑ i ∈ p.support, ‖p.weight i‖) ≤ 180 * (δ+1) * S^4 := by
  let M := ⌈δ * Real.log S⌉₊
  let N := sectionLength S
  have hs' : 0 < S := by linarith
  have hl := Real.log_nonneg (show 1 ≤ S by linarith)
  have hl' := Real.log_le_sub_one_of_pos hs'
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hxS : (X:ℝ) ≤ S := by nlinarith
  have hM : (M : ℝ) ≤ (δ+1)*S := by
    have := Nat.ceil_lt_add_one (show 0 ≤ δ * Real.log S by positivity)
    unfold M
    nlinarith
  have hN : (N : ℝ) ≤ 9*S^2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * (S * Real.log S) by positivity)
    unfold N sectionLength
    nlinarith
  dsimp only
  refine (Finset.sum_le_sum (s := (retainedSpectrum α X N v M).support)
    (fun i hi => spectrum_weight α hx N v M i hi)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, spectrum_card]
  push_cast
  calc
    _ ≤ ((δ+1)*S) * ((5 * (9*S^2)) * S) * 4 := by gcongr
    _ = _ := by ring

def nearTrace (α S δ : ℝ) (X : ℕ) (v : ℝ) :=
  (retainedSpectrum α X (sectionLength S) v ⌈δ * Real.log S⌉₊).nearGram (1 / (α*S)^2) S

theorem prescribed_far_error (α : ℝ) {S δ : ℝ} (hs : 2 ≤ S) (hd : 0 < δ)
    {X : ℕ} (hx : 1 < X) (hX : (X : ℝ) ^ 2 ≤ S) (v : ℝ) :
    |signedGram α S X (sectionLength S) v ⌈δ * Real.log S⌉₊ - nearTrace α S δ X v| ≤
      32400 * (δ+1)^2 / S := by
  have hs' : 0 < S := by linarith
  let p := retainedSpectrum α X (sectionLength S) v ⌈δ * Real.log S⌉₊
  refine (p.gram_tail (1 / (α*S)^2) hs').trans ?_
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _)
      (spectrum_total_weight α hs hd hx hX v) 2) (by positivity : 0 ≤ S^9)).trans_eq ?_
  field_simp
  ring

def NearTwists (α δ l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
    ∀ v : ℝ, nearTrace α S δ X v ≤ (⌈δ * Real.log S⌉₊ : ℝ) * B


theorem finite_iff_near {α δ l u : ℝ} (hd : 0 < δ) (hu : u ≤ 1 / 2) :
    FiniteTwists α δ l u ↔ NearTwists α δ l u := by
  let C := 32400 * (δ+1)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have he (S : ℝ) (hs : 2 ≤ S) (X : ℕ) (hx : 1 < X) (h : Real.log X ≤ u * Real.log S)
      (v : ℝ) : |signedGram α S X (sectionLength S) v ⌈δ * Real.log S⌉₊ - nearTrace α S δ X v| ≤
      (⌈δ * Real.log S⌉₊ : ℝ) * C := by
    have hl := Real.log_pos (show 1 < S by linarith)
    have hm : 1 ≤ ⌈δ * Real.log S⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact (prescribed_far_error α hs hd hx (square_length_bound hs hx hu h) v).trans
      ((div_le_self hc (by linarith : 1 ≤ S)).trans
        (le_mul_of_one_le_left hc (by exact_mod_cast hm)))
  constructor <;> rintro ⟨B,hb,hB⟩ <;> refine ⟨B+C, add_nonneg hb hc, ?_⟩
  · filter_upwards [hB, eventually_ge_atTop (2:ℝ)] with S hS hs
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    linarith only [h v, (abs_le.mp (he S hs X hx hX v)).1]
  · filter_upwards [hB, eventually_ge_atTop (2:ℝ)] with S hS hs
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    linarith only [h v, (abs_le.mp (he S hs X hx hX v)).2]

theorem signed_iff_near {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hd' : δ ≤ 10 / twistRate α) (hu : u ≤ 1 / 2) :
    SignedTwists α l u ↔ NearTwists α δ l u :=
  (signed_iff_finite ha hd hd' hu).trans (finite_iff_near hd hu)

theorem phaseSelberg_of_near {α δ l u v w b W : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hu : u < v) (hu' : u ≤ 1 / 2) (hw : w ≤ 1 / 2) (hW : 0 ≤ W) (hb : 0 ≤ b)
    (hb' : b < 1) (hl : b < 2 * l) (h1 : NearTwists α δ l u) (h2 : NearTwists α δ v w) :
    PhaseSelberg α W b :=
  phaseSelberg_of_finite ha hd hu hu' hw hW hb hb' hl
    ((finite_iff_near hd hu').mpr h1) ((finite_iff_near hd hw).mpr h2)

#print axioms prescribed_far_error
#print axioms signed_iff_near
#print axioms phaseSelberg_of_near


end RiemannResearch.Analysis.FZInterval
