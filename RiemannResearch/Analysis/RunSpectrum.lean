import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite spectrum for one fixed Gaussian slope

The real part of the heat exponent selects a finite leading family.
On that family the imaginary parts are strictly positive and distinct.
Keeping the entire multiplicity as a coefficient avoids a simplicity
hypothesis. The height cutoff 2j only has to be fixed at each slope.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage.SharedArray

def rate (j : ℕ) (z : ℂ) : ℝ :=
  z.re - 1/2 + (z.re^2-z.im^2-1/4) / (4 * (j:ℝ))

def freq (j : ℕ) (z : ℂ) : ℝ := z.im * (1 + z.re / (2 * (j:ℝ)))

def modes (j : ℕ) : Finset ℂ := cutoff (2 * (j:ℝ))

def wave (j : ℕ) (t : ℝ) (z : ℂ) : ℝ :=
  2 * (zeroMult z : ℝ) * Real.cos (t * freq j z)

def runTrace (j : ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ modes j, Real.exp (t * rate j z) * wave j t z

def leaders (j : ℕ) (d : ℝ) : Finset ℂ :=
  (modes j).filter (fun z => rate j z = d)

def leadingWave (j : ℕ) (d t : ℝ) : ℝ :=
  ∑ z ∈ leaders j d, wave j t z

theorem freq_pos {j : ℕ} (hj : 4 ≤ j) {z : ℂ} (hz : z ∈ modes j) :
    0 < freq j z := by
  obtain ⟨⟨_,hb,_⟩,hg,_⟩ := mem_cutoff.mp hz
  have hp : 0 < j := by omega
  unfold freq
  positivity

theorem rate_lt {j : ℕ} (hj : 4 ≤ j) {z : ℂ} (hz : z ∈ modes j) :
    rate j z < z.re - 1/2 := by
  obtain ⟨hx,hg,_⟩ := mem_cutoff.mp hz
  have h := one_lt_im_of_positive_zero hx hg
  obtain ⟨_,h₀,h₁⟩ := hx
  have hp : 0 < j := by omega
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by nlinarith) (by positivity))

private theorem rate_strict {j : ℕ} (hj : 4 ≤ j) {x y : ℂ} (hx : x ∈ modes j)
    (hy : y ∈ modes j) (hf : freq j x = freq j y) (hr : x.re < y.re) :
    rate j x < rate j y := by
  obtain ⟨⟨_,a,_⟩,b,_⟩ := mem_cutoff.mp hx
  obtain ⟨⟨_,c,_⟩,d,_⟩ := mem_cutoff.mp hy
  have hp : 0 < j := by omega
  have hi : y.im < x.im := by
    by_contra! he
    have hden : (0:ℝ) < 2 * (j:ℝ) := by positivity
    have hh := div_lt_div_of_pos_right hr hden
    have hs : freq j x < freq j y := by
      unfold freq
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
        (mul_lt_mul_of_pos_left (by linarith only [hh]) d)
    exact hs.ne hf
  unfold rate
  exact add_lt_add (sub_lt_sub_right hr _) (div_lt_div_of_pos_right
    (by nlinarith) (by positivity))

theorem leading_injective (j : ℕ) (hj : 4 ≤ j) (d : ℝ) :
    Function.Injective (fun z : ↥(leaders j d) => freq j z.1) := by
  intro x y hf
  obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp x.2
  obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp y.2
  have he : x.1.re = y.1.re := by
    rcases lt_trichotomy x.1.re y.1.re with h|h|h
    · exact False.elim ((rate_strict hj hx hy hf h).ne (h₁.trans h₂.symm))
    · exact h
    · exact False.elim ((rate_strict hj hy hx (Eq.symm hf) h).ne (h₂.trans h₁.symm))
  apply Subtype.ext
  refine Complex.ext he ?_
  change freq j x.1 = freq j y.1 at hf
  have hpos := (mem_cutoff.mp hy).1.2.1
  unfold freq at hf
  rw [he] at hf
  have hp : 0 < j := by omega
  exact mul_right_cancel₀ (by positivity) hf

theorem fixed_mode_above {b : ℝ} {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T)
    (hb : b < z.re - 1 / 2) :
    ∀ᶠ j : ℕ in atTop, z ∈ modes j ∧ b < rate j z := by
  have hlim : Tendsto (fun j : ℕ => 4 * (j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  have hzero := tendsto_const_nhds (x := z.re - 1/2) |>.add
    (tendsto_const_nhds (x := z.re^2-z.im^2-1/4) |>.div_atTop hlim)
  rw [add_zero] at hzero
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hzero.eventually (Ioi_mem_nhds hb)] with j hj he
  exact ⟨ActualZeroCoshMass.cutoff_subset_of_le
     (show T ≤ 2 * (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j]) hz,he⟩

theorem leading_above {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ j : ℕ, 4 ≤ j ∧ ∃ d : ℝ, b < d ∧ (leaders j d).Nonempty ∧
      ∀ z ∈ modes j, rate j z ≤ d := by
  classical
  obtain ⟨T,ρ,hρ,h⟩ : ∃ T : ℝ, ∃ ρ ∈ cutoff T, b < |ρ.re-1/2| := by
    by_contra! hall
    apply hd.not_ge
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨T,ρ,hρ,rfl⟩)
    · exact hb
    · exact hall T ρ hρ
  obtain ⟨z,hz,hb'⟩ : ∃ z ∈ cutoff T, b < z.re-1/2 := by
    rcases le_total (1/2) ρ.re with hr | hl
    · rw [abs_of_nonneg (sub_nonneg.mpr hr)] at h
      exact ⟨ρ,hρ,h⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h
      refine ⟨reflect ρ,reflect_mem hρ,?_⟩
      rw [Zeta23.reflect_re]
      linarith only [h]
  obtain ⟨j,hj,hz',hb''⟩ := ((eventually_ge_atTop (4:ℕ)).and (fixed_mode_above hz hb')).exists
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (modes j) (rate j) ⟨z,hz'⟩
  exact ⟨j,hj,rate j u,hb''.trans_le (hm z hz'),⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩,hm⟩

private theorem mode_decay (j : ℕ) (z : ℂ) {b : ℝ} (h : rate j z < b) :
    Tendsto (fun t : ℝ => Real.exp (t * (rate j z - b)) * wave j t z) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t * (b - rate j z)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr h)
  have hs := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (2*(zeroMult z:ℝ))
  simp only [Function.comp_def, zero_mul] at hs
  apply squeeze_zero_norm (fun t => ?_) hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show t * (rate j z-b) = -(t*(b-rate j z)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold wave
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(zeroMult z:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem runTrace_scaled (j : ℕ) (b t : ℝ) :
    Real.exp (-(t*b)) * runTrace j t =
      ∑ z ∈ modes j, Real.exp (t * (rate j z - b)) * wave j t z := by
  rw [runTrace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc, ← Real.exp_add,show -(t*b) + t * rate j z = t*(rate j z-b) by ring]

theorem runTrace_small {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : maximalDisplacement ≤ b) :
    Tendsto (fun t : ℝ => Real.exp (-(t*b)) * runTrace j t) atTop (𝓝 0) := by
  simp_rw [runTrace_scaled]
  have he (z : ℂ) (hz : z ∈ modes j) : rate j z < b :=
    (rate_lt hj hz).trans_le ((le_abs_self _).trans ((displacement_le_maximal hz).trans hb))
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (modes j) (fun z hz => mode_decay j z (he z hz))

theorem leaders_approx {j : ℕ} {d : ℝ} (h : ∀ z ∈ modes j, rate j z ≤ d) :
    Tendsto (fun t : ℝ => Real.exp (-(t*d)) * runTrace j t - leadingWave j d t)
      atTop (𝓝 0) := by
  classical
  let S := (modes j).filter (fun z => ¬rate j z = d)
  have he (z : ℂ) (hz : z ∈ S) : rate j z < d :=
    lt_of_le_of_ne (h z (Finset.mem_filter.mp hz).1) (Finset.mem_filter.mp hz).2
  have hlim := tendsto_finsetSum S (fun z hz => mode_decay j z (he z hz))
  simp only [Finset.sum_const_zero] at hlim
  apply hlim.congr'
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [runTrace_scaled]
  have split (f : ℂ → ℝ) : (∑ z ∈ modes j, f z) =
      (∑ z ∈ (modes j).filter (fun z => rate j z = d), f z) + ∑ z ∈ S, f z := by
    unfold S
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : rate j z = d <;> simp [hz]
  rw [split]
  have hl : (∑ z ∈ (modes j).filter (fun z => rate j z = d),
      Real.exp (t * (rate j z - d)) * wave j t z) = leadingWave j d t := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2,sub_self,mul_zero,Real.exp_zero,one_mul]
  rw [hl,add_sub_cancel_left]

#print axioms leading_above
#print axioms leading_injective
#print axioms leaders_approx

end RiemannResearch.Analysis.PrimeRuns
