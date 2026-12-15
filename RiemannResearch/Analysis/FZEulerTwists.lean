import RiemannResearch.Analysis.FZEulerDensity
import RiemannResearch.Analysis.FZTraceConvolution
import Mathlib.Tactic

/-!
# The exact equivalence with a finite polynomial criterion

The comparison is uniform over translates and both taper lengths.
The common error allowance covers all of the real line.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def sectionBlock (α S : ℝ) (X N : ℕ) (v : ℝ) (M : ℕ) :=
  ∫ x, ‖phaseVector v M x‖^2 * sectionDensity α S X N x

theorem phaseVector_bound (v : ℝ) (M : ℕ) (x : ℝ) : ‖phaseVector v M x‖ ≤ (M : ℝ) := by
  refine (_root_.norm_sum_le _ _).trans ?_
  simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, le_refl]

theorem phaseVector_cont (v : ℝ) (M : ℕ) : Continuous (phaseVector v M) := by
  unfold phaseVector
  simp_rw [fourier_coe_apply]
  fun_prop

theorem sectionProduct_cont {N : ℕ} (hn : 1 ≤ N) (X : ℕ) : Continuous (sectionProduct X N) := by
  have hz (k : ℕ) (hk : 1 ≤ k) :
      Continuous fun t => EulerCorrectedZeta.zetaApprox k (linePoint t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (EulerCorrectedZeta.analyticAt_zetaApprox hk
      (by norm_num [linePoint] : 0 < (linePoint t).re) (critical_point_ne _)).continuousAt.comp
        (by unfold linePoint; fun_prop)
  have hc : Continuous quadruplePhase := by
    unfold quadruplePhase
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (4:ℂ) ≠ 0)]
    unfold linePoint
    fun_prop
  unfold sectionProduct
  simp_rw [eulerSection_eq]
  exact ((hz _ (by omega : 1 ≤ 4*N)).sub (hc.mul (hz N hn))).mul (critical_taper_continuous X)

theorem block_allowance {α S : ℝ} (ha : 0 < α) (hs : 2 ≤ S) (hl : 8 ≤ Real.log S)
    (v : ℝ) {M : ℕ} {D : ℝ} (hm : (M : ℝ) ≤ D * Real.log S)
    {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (h : ∀ x, f x ≤ 18 * g x + densityAllowance α S x) :
    (∫ x, ‖phaseVector v M x‖^2 * f x) ≤ 18 * (∫ x, ‖phaseVector v M x‖^2 * g x) +
      (M : ℝ) * (D * 2304 * Real.sqrt (4 * π) * α * S) := by
  have ht : 0 < S := by linarith
  have hL : 0 < Real.log S := by linarith
  have hgi : Integrable (fun x => ‖phaseVector v M x‖^2 * g x) :=
    (hg.norm.const_mul ((M : ℝ) ^ 2)).mono'
      (((phaseVector_cont v M).norm.pow 2).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (by
        filter_upwards with x
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (phaseVector_bound _ _ _) 2) (norm_nonneg _))
  obtain ⟨hi,he⟩ := densityAllowance_integral ha ht
  have hu := (hgi.const_mul 18).add (hi.const_mul ((M : ℝ) ^ 2))
  have hi' := integral_mono_of_nonneg (f := fun x => ‖phaseVector v M x‖^2 * f x)
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hf x)) hu (by
      filter_upwards with x
      refine (mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)).trans ?_
      simp only [Pi.add_apply, mul_add]
      rw [mul_left_comm _ (18:ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (phaseVector_bound _ _ _) 2)
        (by unfold densityAllowance; positivity)))
  simp only [Pi.add_apply] at hi'
  rw [integral_add (hgi.const_mul 18) (hi.const_mul ((M : ℝ) ^ 2)), integral_const_mul,
    integral_const_mul, he] at hi'
  refine hi'.trans (add_le_add le_rfl ?_)
  have he' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr hm)
    (show 0 ≤ (M : ℝ) * 2304 * Real.sqrt (4*π) * α * S by positivity)
  convert he' using 1 <;> ring

theorem block_comparison {α S : ℝ} (ha : 0 < α) (hs : 2 ≤ S) (hl : 8 ≤ Real.log S)
    {N X : ℕ} (hn : 8 * (S * Real.log S) ≤ (N : ℝ)) (hx : 1 < X) (hX : (X : ℝ) ^ 2 ≤ S)
    (v : ℝ) {M : ℕ} {D : ℝ} (hm : (M : ℝ) ≤ D * Real.log S) :
    twistBlock α S X v M 0 ≤ 18 * sectionBlock α S X N v M +
        (M : ℝ) * (D * 2304 * Real.sqrt (4 * π) * α * S) ∧
    sectionBlock α S X N v M ≤ 18 * twistBlock α S X v M 0 +
        (M : ℝ) * (D * 2304 * Real.sqrt (4 * π) * α * S) := by
  obtain ⟨_,_,h⟩ := gaussian_taper_mean
  have hi := (h ha hs hx hX).1
  have he := density_comparison (α := α) hs hl hn hx hX
  have hc : Continuous (sectionDensity α S X N) := by
    have hn' : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by nlinarith)
    exact (Real.continuous_exp.comp (by fun_prop :
        Continuous fun x : ℝ => -(x / (α * S)) ^ 2)).mul
      (((sectionProduct_cont hn' X).comp (continuous_id.div_const α)).norm.pow 2)
  have hpos (x : ℝ) : 0 ≤ sectionDensity α S X N x := by unfold sectionDensity; positivity
  have hi' : Integrable (sectionDensity α S X N) :=
    ((hi.const_mul 18).add (densityAllowance_integral ha (by linarith : 0 < S)).1).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpos _)]
        exact (he x).2)
  rw [twistBlock_zero hi, sectionBlock]
  exact ⟨block_allowance ha hs hl v hm (density_nonneg _ _ _) hi' fun x => (he x).1,
    block_allowance ha hs hl v hm hpos hi fun x => (he x).2⟩

def sectionLength (S : ℝ) := ⌈8 * (S * Real.log S)⌉₊

def EulerTwists (α δ l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
    ∀ v : ℝ, sectionBlock α S X (sectionLength S) v ⌈δ * Real.log S⌉₊ ≤
      (⌈δ * Real.log S⌉₊ : ℝ) * (B*S)


theorem square_length_bound {S u : ℝ} {X : ℕ} (hs : 2 ≤ S) (hx : 1 < X)
    (hu : u ≤ 1 / 2) (h : Real.log X ≤ u * Real.log S) : (X : ℝ) ^ 2 ≤ S := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ S)
  have hx' : 0 < (X : ℝ) := by exact_mod_cast zero_lt_one.trans hx
  apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  nlinarith

theorem short_iff_euler {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ) (hu : u ≤ 1 / 2) :
    ShortTwists α δ l u ↔ EulerTwists α δ l u := by
  have he (S : ℝ) (hs : 2 ≤ S) (hl : 8 ≤ Real.log S) (X : ℕ) (hx : 1 < X)
      (hX : Real.log X ≤ u * Real.log S) (v : ℝ) :=
    block_comparison ha hs hl (N := sectionLength S) (Nat.le_ceil _) hx
      (square_length_bound hs hx hu hX) v (M := ⌈δ * Real.log S⌉₊) (D := δ+1)
      (by have hh := Nat.ceil_lt_add_one (show 0 ≤ δ * Real.log S by
            have : 0 ≤ Real.log S := by linarith
            positivity)
          linarith)
  constructor
  · rintro ⟨B,hb,hB⟩
    refine ⟨18*B + (δ+1)*2304*Real.sqrt (4*π)*α, by positivity, ?_⟩
    filter_upwards [hB, eventually_ge_atTop (2:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8)] with S hS hs hl
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    exact (he S hs hl X hx hX v).2.trans
      ((add_le_add (mul_le_mul_of_nonneg_left (h v) (by norm_num : (0:ℝ) ≤ 18)) le_rfl).trans_eq
        (by ring))
  · rintro ⟨B,hb,hB⟩
    refine ⟨18*B + (δ+1)*2304*Real.sqrt (4*π)*α, by positivity, ?_⟩
    filter_upwards [hB, eventually_ge_atTop (2:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8)] with S hS hs hl
    obtain ⟨X,hx,hx',hX,h⟩ := hS
    refine ⟨X,hx,hx',hX,fun v => ?_⟩
    exact (he S hs hl X hx hX v).1.trans
      ((add_le_add (mul_le_mul_of_nonneg_left (h v) (by norm_num : (0:ℝ) ≤ 18)) le_rfl).trans_eq
        (by ring))

theorem signed_iff_euler {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hd' : δ ≤ 10 / twistRate α) (hu : u ≤ 1 / 2) :
    SignedTwists α l u ↔ EulerTwists α δ l u :=
  (signed_iff_short ha hd hd' hu).trans (short_iff_euler ha hd hu)

#print axioms signed_iff_euler


end RiemannResearch.Analysis.FZInterval
