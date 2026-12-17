import RiemannResearch.Analysis.AuxiliaryPrimeGram
import RiemannResearch.Analysis.ParetoPrimeHaar
import RiemannResearch.Analysis.ActualRationalFMZDomination
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.ThresholdHilbertMean
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One observation height per Pareto truncation

Source: user-provided proposal for reconstructing Pareto geometry from
Haar–FMZ readings. Use the odd character labels 1,3,5,... so the auxiliary
prime 2 stays fixed. The actual samples use finite polynomials only.
The input Hilbert coordinates already incorporate the square root of the
physical Pareto weight.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.ParetoOrdinate
open RiemannResearch.RH.Pareto AuxiliaryPrime ActualZeroOrdinate
open ParetoPrimeHaar ActualInfinitePrimeTorus

def label (i : ℕ) := 2 * i + 1

def sample (N : ℕ) (T : ℝ) (f g : ThresholdHilbert) : ℂ :=
  reading 2 (Finset.range N) label (fun i => f i) (fun i => g i) T

def prefixGram (N : ℕ) (f g : ThresholdHilbert) : ℝ :=
  ∑ i ∈ Finset.range N, f i * g i

private theorem prefixGram_cast (N : ℕ) (f g : ThresholdHilbert) :
    (prefixGram N f g : ℂ) =
      ∑ i ∈ Finset.range N, (f i : ℂ) * conj (g i : ℂ) := by
  simp [prefixGram]

/-- Uniform width for all shifted rational frequencies at stage N. -/
def width (N : ℕ) : ℝ := 1 + 2 * Real.log (4 * (N : ℝ) + 1)

theorem width_ge_one (N : ℕ) : 1 ≤ width N :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))

private theorem label_weight {i j N : ℕ} (hi : i < N) (hj : j < N) :
    rationalModeWeight (2 * label i) (label j) ^ 2 ≤ width N ^ 2 := by
  let a := 2 * label i
  let b := label j
  have ha : 1 ≤ a := by unfold a label; omega
  have hb : 1 ≤ b := by unfold b label; omega
  have hla : 0 ≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hlb : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  have hea : (a:ℝ) ≤ 4 * (N:ℝ) + 1 := by
    exact_mod_cast (show a ≤ 4*N+1 by unfold a label; omega)
  have heb : (b:ℝ) ≤ 4 * (N:ℝ) + 1 := by
    exact_mod_cast (show b ≤ 4*N+1 by unfold b label; omega)
  have hw : rationalModeWeight a b = 1 + Real.log (a:ℝ) + Real.log (b:ℝ) := by
    simp only [rationalModeWeight, abs_of_nonneg (add_nonneg hla hlb)]
    ring
  change rationalModeWeight a b ^ 2 ≤ _
  rw [hw]
  apply pow_le_pow_left₀ (by positivity)
  unfold width
  linarith [Real.log_le_log (by positivity) hea, Real.log_le_log (by positivity) heb]

private theorem prefix_l1 (N : ℕ) (f : ThresholdHilbert) :
    ∑ i ∈ Finset.range N, ‖(f i : ℂ)‖ ≤ Real.sqrt N * ‖f‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun _ => (1:ℝ)) (fun i => ‖(f i : ℂ)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hle : (∑ i ∈ Finset.range N, (f i)^2) ≤ ‖f‖^2 := by
    rw [hilbert_norm_sq]
    exact (hilbert_coordinate_square_summable f).sum_le_tsum _ (fun i _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    h.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N))

/-- Uniform over the entire Pareto space, including vectors chosen after
the height. The comparison target is the truncated Gram form. -/
theorem sample_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (N : ℕ) (f g : ThresholdHilbert),
      ‖sample N T f g - (prefixGram N f g : ℂ)‖ ≤
        C * ((N : ℝ) * width N ^ 2 / Real.log T) * ‖f‖ * ‖g‖ := by
  obtain ⟨C,hC,h⟩ := entry_rate Nat.prime_two
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hL N f g
  have ho (i) : ¬ 2 ∣ label i := by unfold label; omega
  have hE : 0 ≤ C / Real.log T * width N ^ 2 := by positivity
  rw [sample, prefixGram_cast]
  have he (i) (hi : i ∈ Finset.range N) (j) (hj : j ∈ Finset.range N) :
      ‖entry 2 (label i) (label j) T - (if i = j then 1 else 0)‖ ≤
        C / Real.log T * width N ^ 2 := by
    have hiff : label i = label j ↔ i = j := by unfold label; omega
    have hh := hT _ _ (ho i) (ho j)
    simp only [hiff] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (label_weight (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)) (by positivity))
  apply (reading_bound Nat.prime_two.pos _ _ (fun i _ => by unfold label; omega)
    (fun i => (f i : ℂ)) (fun i => (g i : ℂ)) T _ he).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (prefix_l1 N f) hE) (prefix_l1 N g)
    (by positivity) (by positivity)).trans_eq
  rw [show (C / Real.log T * width N ^ 2) * (Real.sqrt N * ‖f‖) * (Real.sqrt N * ‖g‖) =
    C * ((Real.sqrt N)^2 * width N ^ 2 / Real.log T) * ‖f‖ * ‖g‖ by ring,
    Real.sq_sqrt (by positivity)]

theorem prefix_limit (f g : ThresholdHilbert) :
    Tendsto (fun N => prefixGram N f g) atTop (𝓝 (inner ℝ f g)) := by
  have hs : Summable (fun i => f i * g i) := by
    apply ((hilbert_coordinate_square_summable f).add
      (hilbert_coordinate_square_summable g)).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f i| - |g i|), sq_abs (f i), sq_abs (g i),
      mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))]
  have he : inner ℝ f g = ∑' i, f i * g i := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [RCLike.inner_apply']
    rfl
  rw [he]
  exact hs.hasSum.tendsto_sum_nat

/-- A simultaneous limit, with no smoothness or boundedness assumption
on the physical Pareto sequences other than finite squared norm. -/
theorem sample_limit (f g : ThresholdHilbert) {T : ℕ → ℝ}
    (ht : Tendsto T atTop atTop)
    (hr : Tendsto (fun N : ℕ => (N : ℝ) * width N ^ 2 / Real.log (T N)) atTop (𝓝 0)) :
    Tendsto (fun N => sample N (T N) f g) atTop (𝓝 (inner ℝ f g : ℂ)) := by
  obtain ⟨C,_,h⟩ := sample_bound
  have hz : Tendsto (fun N => sample N (T N) f g - (prefixGram N f g : ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ((ht.eventually h).mono fun N hN => hN N f g)
    simpa only [mul_zero, zero_mul] using ((hr.const_mul C).mul_const ‖f‖).mul_const ‖g‖
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hz.add
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (prefix_limit f g))

/-- A parameter-free observation schedule. -/
def height (N : ℕ) := Real.exp ((N : ℝ) * width N ^ 3)

theorem height_tendsto : Tendsto height atTop atTop := by
  apply Real.tendsto_exp_atTop.comp
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  exact fun N => le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_pow₀ (width_ge_one N))

theorem height_ratio :
    Tendsto (fun N : ℕ => (N : ℝ) * width N ^ 2 / Real.log (height N)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ => 4 * (N:ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hw : Tendsto width atTop atTop := by
    apply tendsto_atTop_mono' _ _ (Real.tendsto_log_atTop.comp h0)
    filter_upwards with N
    change Real.log (4 * (N:ℝ) + 1) ≤ _
    unfold width
    linarith [Real.log_nonneg (show 1 ≤ 4 * (N:ℝ) + 1 by
      exact le_add_of_nonneg_left (by positivity))]
  apply hw.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hw0 : 0 < width N := zero_lt_one.trans_le (width_ge_one N)
  rw [height, Real.log_exp]
  change (width N)⁻¹ = _
  field_simp

theorem pareto_reconstruction (f g : ThresholdHilbert) :
    Tendsto (fun N => sample N (height N) f g) atTop
      (𝓝 (paretoInner (hilbertSequence f) (hilbertSequence g) : ℂ)) := by
  rw [← hilbert_inner_weighted]
  exact sample_limit f g height_tendsto height_ratio

/-- Haar interpretation of the finite formula. The complex inner product
in Lean is conjugate-linear in the first argument, so b comes first. -/
theorem haar_gram_limit {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (u : ι → ℕ) (hu : ∀ i ∈ s, ¬ p ∣ u i) (hi : Set.InjOn u s)
    (a b : ι → ℂ) :
    Tendsto (reading p s u a b) atTop
      (𝓝 (inner ℂ (∑ i ∈ s, b i • vector ParetoPrimeHaar.haar (u i - 1))
                  (∑ i ∈ s, a i • vector ParetoPrimeHaar.haar (u i - 1)))) := by
  classical
  have hv (i) (hmem : i ∈ s) : 0 < u i :=
    Nat.pos_of_ne_zero fun e => hu i hmem (by simp [e])
  have h := orthonormal_iff_ite.mp (ParetoPrimeHaar.orthonormal ParetoPrimeHaar.haar)
  have he : inner ℂ (∑ i ∈ s, b i • vector ParetoPrimeHaar.haar (u i - 1))
          (∑ i ∈ s, a i • vector ParetoPrimeHaar.haar (u i - 1)) =
          ∑ i ∈ s, a i * conj (b i) := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i h₁
    rw [inner_smul_right, sum_inner, Finset.sum_eq_single_of_mem i h₁]
    · rw [inner_smul_left, h, if_pos rfl, mul_one]
    · intro j h₂ hne
      have huv : u j - 1 ≠ u i - 1 := by
        intro heq
        apply hne
        apply hi h₂ h₁
        have := hv i h₁
        have := hv j h₂
        omega
      simp [inner_smul_left, h, huv]
  rw [he]
  exact gram_limit hp s u hu hi a b

/-- The character used in the Haar inner product above evaluates to the
integer phase on each actual orbit point. -/
theorem label_phase {n : ℕ} (hn : 0 < n) (t : ℝ) :
    chi (n - 1) (phasePoint t) = ZeroOrdinate.phase (Real.log n) t := by
  rw [chi_orbit, show ((n - 1 : ℕ) : ℝ) + 1 = (n:ℝ) by
    exact_mod_cast (show n - 1 + 1 = n by omega)]

end RiemannResearch.Analysis.ParetoOrdinate
