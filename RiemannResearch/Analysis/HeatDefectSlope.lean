import RiemannResearch.Analysis.TwoScalePrimeSign
import RiemannResearch.Analysis.HeatPrimeGrowth

/-!
# Exact strip threshold of the two-scale Gaussian determinant

Rescale the heat cloud before applying the conjugate product argument.
The positive allowance at 2m fits inside its perturbation budget. At the
endpoint the ordinate damping absorbs the entire count of occurrences,
including when the closed strip has width zero.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor ConjugatePowerDefect
open PrimePhasePassage.SharedArray

def TwoScaleBound (P : ℕ → ℕ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k^4 → P k m ^ 2 ≤ P k (2*m) + heatScale b k (2*m) / 4

theorem heatScale_double (b : ℝ) (k m : ℕ) :
    heatScale b k (2*m) = heatScale b k m ^ 2 := by
  rw [heatScale_pow, heatScale_pow, two_mul m, pow_add, sq (Real.exp _ ^ m)]

private theorem trace_scale_defect_upper {b : ℝ} (hb : maximalDisplacement ≤ b) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → |trace k m| ≤ 1 / 32 * heatScale b k m := by
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)^2 / 16) atTop atTop from
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0:ℝ) < 16))).const_mul 64
  simp only [Function.comp_def, mul_zero, pow_one] at hs
  filter_upwards [short_count, hs.eventually_lt_const zero_lt_one] with k hn hk m hm
  have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  have hc : (Ncount 0 (2*(k:ℝ)) : ℝ) * Real.exp (-((k:ℝ)^2 / 16)) ≤ 1 / 32 := by
    linarith only [mul_le_mul_of_nonneg_right hnr (Real.exp_pos (-((k:ℝ)^2 / 16))).le, hk]
  have ha (c : Copies (2*(k:ℝ))) : |(heatAtom k c.1.1 ^ m).re| ≤
      Real.exp (-((k:ℝ)^2 / 16)) * heatScale b k m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hz := c.1.2
    have hi := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
    obtain ⟨_,h₀,h₁⟩ := (mem_cutoff.mp hz).1
    have hh : c.1.1.re^2 ≤ c.1.1.im^2 := by nlinarith only [h₀,h₁,hi]
    have hd := (le_abs_self _).trans ((displacement_le_maximal hz).trans hb)
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [norm_pow, heatAtom_norm, ← Real.exp_nat_mul, heatScale, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (m:ℝ)*(k:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ)*(k:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right hm' (sq_nonneg (k:ℝ))]
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

private theorem two_scale_upper {p q u v E : ℝ}
    (hp : |p - 2 * u - 1 / 2| ≤ 1 / 16) (hq : |q - 2 * v - 1 / 2| ≤ 1 / 16)
    (hu : |u| ≤ 1 / 32 * E) (hv : |v| ≤ 1 / 32 * E ^ 2) :
    p^2 ≤ q + E^2 / 4 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hp
  obtain ⟨hc,hd⟩ := abs_le.mp hu
  have h₁ : 0 ≤ (E + 9) / 16 - p := by linarith only [hb,hd]
  have h₂ : 0 ≤ (E + 9) / 16 + p := by linarith only [ha,hc]
  linarith only [mul_nonneg h₁ h₂, (abs_le.mp hq).1, (abs_le.mp hv).1,
    sq_nonneg (E-1), sq_nonneg E]

theorem eventually_twoScaleBound {P : ℕ → ℕ → ℝ} (hs : SquareComparison P)
    {b : ℝ} (hb : maximalDisplacement ≤ b) :
    ∀ᶠ k : ℕ in atTop, TwoScaleBound P b k := by
  filter_upwards [hs,trace_scale_defect_upper hb] with k h ht m hm hM
  have hu := ht (2*m) (by omega)
  rw [heatScale_double] at hu ⊢
  exact two_scale_upper (h m hm (by omega)) (h (2*m) (by omega) (by omega)) (ht m hm) hu

private theorem scaled_power_sum {ι : Type*} [Fintype ι] (z : ι → ℂ) (r : ℕ)
    {s : ℝ} (hs : 0 < s) :
    2 * (∑ j, ((z j / (s:ℂ)) ^ r).re) = (2 * ∑ j, (z j ^ r).re) / s^r := by
  apply (eq_div_iff (pow_pos hs r).ne').mpr
  rw [mul_comm _ (s^r),mul_left_comm (s^r) 2]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hid : z j = (s:ℂ) * (z j / (s:ℂ)) := by
    field_simp [show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne']
  conv_rhs => rw [hid, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem scaled_power_error {x t s : ℝ} (hs : 1 ≤ s)
    (hx : |x - 2 * t - 1 / 2| ≤ 1 / 16) :
    |x / s - (2*t) / s| ≤ 9/16 := by
  have hp := zero_lt_one.trans_le hs
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  constructor <;> linarith

theorem twoScaleBound_fails {P : ℕ → ℕ → ℝ} (hs : SquareComparison P)
    {T b : ℝ} (hb : 0 ≤ b) {ρ : ℂ} (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1/2) :
    ∀ᶠ k : ℕ in atTop, ¬TwoScaleBound P b k := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [hs,short_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 1, hh.eventually_ge_atTop 200] with k hs' hn hk hk' hu
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  let z := fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1 / (Real.exp (b * (k:ℝ)^4) : ℂ)
  have hl : 100 * ((Fintype.card (Copies (2*(k:ℝ))) : ℝ) + 1) < ‖z a‖ := by
    change _ < ‖heatAtom k ρ / (Real.exp (b * (k:ℝ)^4) : ℂ)‖
    rw [card_copies,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      heatAtom_norm, ← Real.exp_sub]
    dsimp only [c] at hu
    have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', hnr, mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  obtain ⟨m,hm,hM,hbad⟩ := power_defect z a hl
  rw [card_copies] at hM
  have hm4 : m ≤ k^4 := by
    have hsq := Nat.pow_le_pow_left hn 2
    nlinarith only [hsq,hM,sq_nonneg (Ncount 0 (2*(k:ℝ)))]
  let Q := fun r => P k r / heatScale b k r + if r = 2*m then (1:ℝ)/4 else 0
  have he (r : ℕ) : 2 * (∑ j, (z j ^ r).re) = 2 * trace k r / heatScale b k r := by
    rw [heatScale_pow]
    exact scaled_power_sum (fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1) r (Real.exp_pos _)
  have hQ (r : ℕ) (hr : 0 < r) (hr' : r ≤ 2*k^4) :
      |Q r - 2 * (∑ j, (z j ^ r).re)| ≤ 1 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp (scaled_power_error (heatScale_one_le hb k r) (hs' r hr hr'))
    rw [he,abs_le]
    unfold Q
    split_ifs <;> constructor <;> linarith only [ha,hb']
  have h := hbad Q (hQ m hm (by omega)) (hQ (2*m) (by omega) (by omega))
  have hne : m ≠ 2*m := by omega
  simp only [Q, if_pos trivial, if_neg hne, add_zero, heatScale_double, div_pow] at h
  have hp : 0 < heatScale b k m := Real.exp_pos _
  have hv := mul_lt_mul_of_pos_right h (pow_pos hp 2)
  rw [add_mul,div_mul_cancel₀ _ (pow_pos hp 2).ne',div_mul_cancel₀ _ (pow_pos hp 2).ne'] at hv
  intro hgood
  have hle := hgood m hm hm4
  rw [heatScale_double] at hle
  linarith only [hv,hle]

/-- Exact closed-strip test with the same k⁴ horizon for every slope. -/
theorem cofinal_twoScaleBound_iff {P : ℕ → ℕ → ℝ} (hs : SquareComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, TwoScaleBound P b k) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    have hright {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) : ρ.re - 1/2 ≤ b := by
      by_contra! hd
      obtain ⟨_,h₁,h₂⟩ := (h.and_eventually (twoScaleBound_fails hs hb hz hd)).exists
      exact h₂ h₁
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · exact hb
    · have hr := hright (reflect_mem hρ)
      rw [Zeta23.reflect_re] at hr
      exact abs_le.mpr ⟨by linarith only [hr],hright hρ⟩
  · exact fun hd => (eventually_twoScaleBound hs hd).frequently

theorem cofinal_trace_twoScaleBound_iff {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, TwoScaleBound (fun k m => 2 * trace k m + 1/2) b k) ↔
      maximalDisplacement ≤ b := by
  apply cofinal_twoScaleBound_iff _ hb
  exact Filter.Eventually.of_forall (fun _ _ _ _ => by
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    norm_num)

theorem cofinal_prime_twoScaleBound_iff (hs : SquareComparison primeReading)
    {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, TwoScaleBound primeReading b k) ↔ maximalDisplacement ≤ b :=
  cofinal_twoScaleBound_iff hs hb

#print axioms cofinal_trace_twoScaleBound_iff
#print axioms cofinal_prime_twoScaleBound_iff

end RiemannResearch.Analysis.GaussianPrimePowerTest
