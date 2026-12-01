import RiemannResearch.Analysis.DyadicJointBinTransport
import RiemannResearch.Analysis.PrimeTorusFourierSeries

/-!
# Angular smoothing of the actual occurrence measure in a physical dyadic bin

The constant coefficient gives the bin's share of the entire window.
Translation of each nonconstant term contributes the conjugate of its raw
labelled character sum. The first and last endpoints follow the convention
`(l,r]` of the dyadic height counts.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.DyadicBinSmoothing
open PrimeTorusHaar DyadicZeroWasserstein ActualZeroOrdinate ActualDyadicJointLaws

variable {ι : Type*} [Fintype ι]

/-- The period-one angular coordinates in the actual scale law. -/
def scaleAngle (a : ι → ℝ) (γ : ℝ) : Torus ι :=
  fun j => ((a j * γ : ℝ) : AddCircle (1 : ℝ))

/-- The corresponding physical ordinate frequency, in radians. -/
def radianFrequency (a : ι → ℝ) (k : ι → ℤ) : ℝ :=
  ∑ j, (2 * Real.pi * (k j : ℝ)) * a j

theorem character_scaleAngle (a : ι → ℝ) (k : ι → ℤ) (γ : ℝ) :
    character k (scaleAngle a γ) = ZeroOrdinate.phase (radianFrequency a k) γ := by
  classical
  have hsingle (j : ι) :
      fourier (k j) ((a j * γ : ℝ) : AddCircle (1 : ℝ)) =
        ZeroOrdinate.phase (2 * Real.pi * (k j : ℝ) * a j) γ := by
    rw [fourier_coe_apply]
    unfold ZeroOrdinate.phase
    congr 1
    push_cast
    ring
  calc
    _ = ∏ j, ZeroOrdinate.phase (2 * Real.pi * (k j : ℝ) * a j) γ := by
      rw [character_apply]
      exact Finset.prod_congr rfl (fun j _ => hsingle j)
    _ = _ := by
      simp only [ZeroOrdinate.phase, radianFrequency, ← Complex.exp_sum,
        Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]

private theorem character_sub_point (k : ι → ℤ) (x y : Torus ι) :
    character k (x - y) = character k x * conj (character k y) := by
  classical
  have hs (j : ℤ) (u v : AddCircle (1 : ℝ)) :
      fourier j (u - v) = fourier j u * conj (fourier j v) := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
      AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [character_apply, character_apply, character_apply, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => hs (k j) (x j) (y j))

/-- A finite torus polynomial with constant term one; the listed frequencies
are intended to be its nonzero frequencies. -/
def packet (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) : C(Torus ι, ℂ) :=
  1 + ∑ k ∈ s, c k • character k

theorem packet_haar (s : Finset (ι → ℤ)) (h0 : (0 : ι → ℤ) ∉ s)
    (c : (ι → ℤ) → ℂ) : haarIntegral (packet s c) = 1 := by
  classical
  rw [packet, map_add, map_sum]
  have hz : (∑ k ∈ s, haarIntegral (c k • character k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h : k ≠ 0 := fun he => h0 (he ▸ hk)
    simp only [map_smul, haarIntegral_character_eq, if_neg h, smul_zero]
  rw [hz, add_zero]
  simp [haarIntegral_apply]

theorem packet_sub_apply (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (x y : Torus ι) :
    packet s c (x - y) =
      1 + ∑ k ∈ s, (c k * character k x) * conj (character k y) := by
  classical
  simp only [packet, ContinuousMap.add_apply, ContinuousMap.one_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    character_sub_point, mul_assoc]

/-- An occurrence is a multiplicity label. Equal heights give distinct labels
when the zero has multiplicity greater than one. -/
def physicalBin (U l r : ℝ) : Finset (Occ U) :=
  Finset.univ.filter fun i => height U i.1.val.im ∈ Ioc l r

def binWeight (U l r : ℝ) : ℝ := (physicalBin U l r).card / mass U

/-- The number of labels in the physical bin equals the endpoint
zero count, with analytic multiplicity. -/
theorem card_physicalBin_eq {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r) :
    (physicalBin U l r).card = Ncount (U * (1 + l)) (U * (1 + r)) := by
  classical
  have hz : ((physicalBin U l r).card : ℂ) =
      ordinateSum (U * (1 + r)) 0 - ordinateSum (U * (1 + l)) 0 := by
    calc
      _ = ∑ _i ∈ physicalBin U l r, (1 : ℂ) := by simp
      _ = _ := by
        rw [physicalBin, Finset.sum_filter]
        simpa only [ZeroOrdinate.phase_zero] using bin_mode_eq_copies hU hl hr hlr 0
  have hL : 0 ≤ U * (1 + l) := mul_nonneg hU.le (by linarith [hl.1])
  have hLR : U * (1 + l) ≤ U * (1 + r) :=
    mul_le_mul_of_nonneg_left (by linarith) hU.le
  rw [ordinateSum_zero, ordinateSum_zero, Ncount_add hL hLR, Nat.cast_add,
    add_sub_cancel_left] at hz
  exact_mod_cast hz

/-- The Fourier bin weight is the length of its target rank interval. -/
theorem binWeight_eq_rank_increment {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r) :
    binWeight U l r = relativeHeightRank U r - relativeHeightRank U l := by
  rw [relativeHeightRank_sub hU.le hl.1 hlr, binWeight, card_physicalBin_eq hU hl hr hlr]

/-- Empirical smoothing by `K`, with one normalization for the entire window. -/
def binDensity (U l r : ℝ) (a : ι → ℝ) (K : C(Torus ι, ℂ)) (x : Torus ι) : ℂ :=
  (∑ i ∈ physicalBin U l r, K (x - scaleAngle a i.1.val.im)) / (mass U : ℂ)

omit [Fintype ι] in
theorem continuous_binDensity (U l r : ℝ) (a : ι → ℝ) (K : C(Torus ι, ℂ)) :
    Continuous (binDensity U l r a K) := by
  unfold binDensity
  fun_prop

theorem bin_character_eq_ordinateSum {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r)
    (a : ι → ℝ) (k : ι → ℤ) :
    (∑ i ∈ physicalBin U l r, character k (scaleAngle a i.1.val.im)) =
      ordinateSum (U * (1 + r)) (radianFrequency a k) -
        ordinateSum (U * (1 + l)) (radianFrequency a k) := by
  classical
  rw [physicalBin, Finset.sum_filter]
  simp_rw [character_scaleAngle]
  exact bin_mode_eq_copies hU hl hr hlr (radianFrequency a k)

/-- Exact raw endpoint expansion, including empty bins. -/
theorem binDensity_sub_weight {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r)
    (a : ι → ℝ) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (x : Torus ι) :
    binDensity U l r a (packet s c) x - (binWeight U l r : ℂ) =
      (∑ k ∈ s, (c k * character k x) *
        conj (ordinateSum (U * (1 + r)) (radianFrequency a k) -
          ordinateSum (U * (1 + l)) (radianFrequency a k))) / (mass U : ℂ) := by
  classical
  have hsum :
      (∑ i ∈ physicalBin U l r, packet s c (x - scaleAngle a i.1.val.im)) =
        ((physicalBin U l r).card : ℂ) + ∑ k ∈ s, (c k * character k x) *
          conj (ordinateSum (U * (1 + r)) (radianFrequency a k) -
            ordinateSum (U * (1 + l)) (radianFrequency a k)) := by
    simp_rw [packet_sub_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := physicalBin U l r) (t := s)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, ← map_sum, bin_character_eq_ordinateSum hU hl hr hlr a k]
  rw [binDensity, binWeight, hsum, Complex.ofReal_div, Complex.ofReal_natCast,
    ← sub_div, add_sub_cancel_left]

/-- Uniform angular error with total-window denominator. -/
theorem binDensity_deviation_le {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r)
    (a : ι → ℝ) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) (x : Torus ι) :
    ‖binDensity U l r a (packet s c) x - (binWeight U l r : ℂ)‖ ≤
      (∑ k ∈ s, ‖ordinateSum (U * (1 + r)) (radianFrequency a k) -
        ordinateSum (U * (1 + l)) (radianFrequency a k)‖) / mass U := by
  classical
  have hm : 0 ≤ mass U := by unfold mass; positivity
  rw [binDensity_sub_weight hU hl hr hlr, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hm]
  apply div_le_div_of_nonneg_right _ hm
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [← Complex.star_def, norm_mul, norm_mul, norm_star, norm_character_apply, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc k hk)

/-- The same budget controls the integrated excess of the unnormalized
bin density from its uniform bin weight, even for a zero-weight bin. -/
theorem integral_binDensity_deviation_le {U l r : ℝ} (hU : 0 < U)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hlr : l ≤ r)
    (a : ι → ℝ) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) :
    (∫ x : Torus ι, ‖binDensity U l r a (packet s c) x - (binWeight U l r : ℂ)‖ ∂haar ι) ≤
      (∑ k ∈ s, ‖ordinateSum (U * (1 + r)) (radianFrequency a k) -
        ordinateSum (U * (1 + l)) (radianFrequency a k)‖) / mass U := by
  let B := (∑ k ∈ s, ‖ordinateSum (U * (1 + r)) (radianFrequency a k) -
    ordinateSum (U * (1 + l)) (radianFrequency a k)‖) / mass U
  have h := ((continuous_binDensity U l r a (packet s c)).sub
    (continuous_const (y := (binWeight U l r : ℂ)))).norm
  calc
    _ ≤ ∫ _x : Torus ι, B ∂haar ι :=
      integral_mono (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const B) (fun x => binDensity_deviation_le hU hl hr hlr a s c hc x)
    _ = _ := by simp [B]

/-- Kernel density normalized inside a bin. In an empty bin it is zero. -/
def conditionalDensity (U l r : ℝ) (a : ι → ℝ) (K : C(Torus ι, ℂ)) (x : Torus ι) : ℂ :=
  (∑ i ∈ physicalBin U l r, K (x - scaleAngle a i.1.val.im)) /
    ((physicalBin U l r).card : ℂ)

omit [Fintype ι] in
theorem weighted_conditionalDensity (U l r : ℝ) (a : ι → ℝ) (K : C(Torus ι, ℂ))
    (x : Torus ι) :
    (binWeight U l r : ℂ) * conditionalDensity U l r a K x = binDensity U l r a K x := by
  classical
  by_cases hz : (physicalBin U l r).card = 0
  · have he : physicalBin U l r = ∅ := Finset.card_eq_zero.mp hz
    simp [binWeight, conditionalDensity, binDensity, he]
  · have hcard : ((physicalBin U l r).card : ℂ) ≠ 0 := by exact_mod_cast hz
    unfold binWeight conditionalDensity binDensity
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    simp only [div_eq_mul_inv]
    rw [show ∀ z w : ℂ, ((physicalBin U l r).card : ℂ) * w * (z *
      ((physicalBin U l r).card : ℂ)⁻¹) = (((physicalBin U l r).card : ℂ) *
        ((physicalBin U l r).card : ℂ)⁻¹) * (z * w) by intro z w; ring]
    rw [mul_inv_cancel₀ hcard, one_mul]

/-- Bin probability times conditional angular L¹ error is exactly the
angular L¹ error of the globally weighted bin density. This identity also
holds for zero-probability bins. -/
theorem weighted_conditional_l1 (U l r : ℝ) (a : ι → ℝ) (K : C(Torus ι, ℂ)) :
    binWeight U l r * (∫ x : Torus ι, ‖conditionalDensity U l r a K x - 1‖ ∂haar ι) =
      ∫ x : Torus ι, ‖binDensity U l r a K x - (binWeight U l r : ℂ)‖ ∂haar ι := by
  have hweight : 0 ≤ binWeight U l r := by
    unfold binWeight mass
    positivity
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  calc
    _ = ‖(binWeight U l r : ℂ) * (conditionalDensity U l r a K x - 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hweight]
    _ = _ := by rw [mul_sub, mul_one, weighted_conditionalDensity]

/-- The integer Fourier cube underlying the repository's radian frequency grid,
with its constant mode removed. -/
def cubeModes (d n : ℕ) : Finset (Fin d → ℤ) := by
  classical
  let H : ℤ := ((n + 1 : ℕ) : ℤ) ^ 2
  exact (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-H) H)).erase 0

theorem mem_cubeModes {d n : ℕ} (k : Fin d → ℤ) :
    k ∈ cubeModes d n ↔ k ≠ 0 ∧ ∀ j, |k j| ≤ ((n + 1 : ℕ) : ℤ) ^ 2 := by
  classical
  simp [cubeModes, abs_le]

def radianMode (k : ι → ℤ) (j : ι) : ℝ := 2 * Real.pi * (k j : ℝ)

omit [Fintype ι] in
private theorem radianMode_injective :
    Function.Injective (radianMode : (ι → ℤ) → ι → ℝ) := by
  intro k k' he
  funext j
  have h : 2 * Real.pi * (k j : ℝ) = 2 * Real.pi * (k' j : ℝ) := congrFun he j
  have hp : 2 * Real.pi ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ hp h)

theorem image_cubeModes (d n : ℕ) :
    (cubeModes d n).image radianMode = frequencyGrid d n := by
  classical
  rfl

/-- Passing from an integer Fourier support to the full radian grid preserves
the weight of each frequency exactly once. -/
theorem endpoint_budget_le_grid {d n : ℕ} (L R : ℝ) (a : Fin d → ℝ)
    (s : Finset (Fin d → ℤ)) (hs : s ⊆ cubeModes d n) :
    (∑ k ∈ s, ‖ordinateSum R (radianFrequency a k) -
      ordinateSum L (radianFrequency a k)‖) ≤
      ∑ h ∈ frequencyGrid d n, ‖ordinateSum R (∑ j, h j * a j) -
        ordinateSum L (∑ j, h j * a j)‖ := by
  classical
  let f := fun h : Fin d → ℝ =>
    ‖ordinateSum R (∑ j, h j * a j) - ordinateSum L (∑ j, h j * a j)‖
  calc
    _ = ∑ h ∈ s.image radianMode, f h := by
      rw [Finset.sum_image (fun _ _ _ _ he => radianMode_injective he)]
      rfl
    _ ≤ ∑ h ∈ frequencyGrid d n, f h :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.image_mono radianMode hs).trans (image_cubeModes d n).le)
        (fun _ _ _ => norm_nonneg _)

/-- Sum the unnormalized bin excesses with a single division by the full
window mass. The endpoints need not have positive bin counts. -/
theorem summed_deviation_le_grid {d n B : ℕ} {U : ℝ} (hU : 0 < U)
    (l r : Fin B → ℝ) (hl : ∀ j, l j ∈ Icc (0 : ℝ) 1)
    (hr : ∀ j, r j ∈ Icc (0 : ℝ) 1) (hlr : ∀ j, l j ≤ r j)
    (a : Fin d → ℝ) (s : Finset (Fin d → ℤ)) (hs : s ⊆ cubeModes d n)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) :
    (∑ j, ∫ x : Torus (Fin d), ‖binDensity U (l j) (r j) a (packet s c) x -
      (binWeight U (l j) (r j) : ℂ)‖ ∂haar (Fin d)) ≤
      (∑ j, ∑ h ∈ frequencyGrid d n, ‖ordinateSum (U * (1 + r j)) (∑ k, h k * a k) -
        ordinateSum (U * (1 + l j)) (∑ k, h k * a k)‖) / mass U := by
  classical
  have hm : 0 ≤ mass U := by unfold mass; positivity
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact (integral_binDensity_deviation_le hU (hl j) (hr j) (hlr j) a s c hc).trans
    (div_le_div_of_nonneg_right (endpoint_budget_le_grid _ _ a s hs) hm)

/-- For almost every scale vector, all physical windows, all bin endpoints
and all kernels in the relevant cube obey the existing inverse-log-square
Fourier budget. -/
theorem ae_summed_deviation_le (d : ℕ) :
    ∀ᵐ a : (Fin d → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop, ∃ n : ℕ,
      (256 : ℝ) ^ n ≤ U ∧ U < (256 : ℝ) ^ (n + 1) ∧
      ∀ (l r : Fin ((n + 1) ^ 2) → ℝ),
        (∀ j, l j ∈ Icc (0 : ℝ) 1) → (∀ j, r j ∈ Icc (0 : ℝ) 1) →
        (∀ j, l j ≤ r j) → ∀ (s : Finset (Fin d → ℤ)), s ⊆ cubeModes d n →
        ∀ (c : (Fin d → ℤ) → ℂ), (∀ k ∈ s, ‖c k‖ ≤ 1) →
        (∑ j, ∫ x : Torus (Fin d), ‖binDensity U (l j) (r j) a (packet s c) x -
          (binWeight U (l j) (r j) : ℂ)‖ ∂haar (Fin d)) ≤
            (Real.log 256) ^ 2 / (Real.log U) ^ 2 := by
  filter_upwards [ae_all_real_normalized_bin_modes d] with a ha
  filter_upwards [ha, eventually_gt_atTop (0 : ℝ)] with U h hU
  obtain ⟨n, hn, hnext, hraw⟩ := h
  refine ⟨n, hn, hnext, ?_⟩
  intro l r hl hr hlr s hs c hc
  have hendpoint (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : U * (1 + v) ∈ Icc U (2 * U) := by
    constructor <;> nlinarith [mul_nonneg hU.le hv.1, mul_nonneg hU.le (sub_nonneg.mpr hv.2)]
  exact (summed_deviation_le_grid hU l r hl hr hlr a s hs c hc).trans
    (hraw (fun j => U * (1 + l j)) (fun j => U * (1 + r j))
      (fun j => hendpoint _ (hl j)) (fun j => hendpoint _ (hr j)))

end RiemannResearch.Analysis.DyadicBinSmoothing
