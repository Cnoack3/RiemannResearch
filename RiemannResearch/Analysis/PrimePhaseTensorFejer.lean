import RiemannResearch.Analysis.PrimePhasePassageSchedules
import RiemannResearch.Analysis.PrimeTorusMoments
import RiemannResearch.Analysis.PrimePassageFejerMoment

/-!
# A finite tensor Fejér comparison on the actual growing prime torus

The Fourier expansion is written as a sum over **pairs** of modes in a
one-sided cube. Its normalization cancels one factor of the cardinality.
It applies to arbitrary bounded continuous tests, independently of how they
were obtained from a calibrated passage observable.
-/
noncomputable section
open MeasureTheory Filter Zeta23
open scoped BigOperators ComplexConjugate Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.TensorFejer
open PrimeTorusHaar ActualPrimeTorusFMZ PrimeOrbitCosine
variable {ι B : Type*} [Fintype ι] [Fintype B]

/-- Fourier coefficient of the test with respect to product Haar. -/
def coefficient (f : C(Torus ι, ℂ)) (k : ι → ℤ) : ℂ :=
  haarIntegral (f * star (character k))

theorem coefficient_norm_le (f : C(Torus ι, ℂ)) (k : ι → ℤ) :
    ‖coefficient f k‖ ≤ ‖f‖ := by
  classical
  rw [coefficient, haarIntegral_apply]
  calc
    _ ≤ ∫ y, ‖(f * star (character k)) y‖ ∂haar ι := norm_integral_le_integral_norm _
    _ ≤ ∫ _y : Torus ι, ‖f‖ ∂haar ι := by
      apply integral_mono
        (((f * star (character k)).continuous.norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      intro y
      simpa only [ContinuousMap.mul_apply, ContinuousMap.star_apply, norm_mul, norm_star,
        norm_character_apply, mul_one] using (f.norm_coe_le_norm y)
    _ = _ := by simp

/-- Fourier form of convolution by the squared Dirichlet sum. -/
def smooth (k : B → ι → ℤ) (f : C(Torus ι, ℂ)) : C(Torus ι, ℂ) :=
  (Fintype.card B : ℂ)⁻¹ •
    ∑ i : B, ∑ j : B, coefficient f (k i - k j) • character (k i - k j)

/-- The signed differences between all modes are the only characters queried
by the smoothed test. The normalizing factor is the Dirichlet mass. -/
theorem smooth_character_bound [Nonempty B] (Δ : C(Torus ι, ℂ) →ₗ[ℂ] ℂ)
    (k : B → ι → ℤ) (f : C(Torus ι, ℂ)) {ε : ℝ}
    (h : ∀ i j, ‖Δ (character (k i - k j))‖ ≤ ε) :
    ‖Δ (smooth k f)‖ ≤ Fintype.card B * ‖f‖ * ε := by
  classical
  have hc : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have term (i j : B) :
      ‖coefficient f (k i - k j) • Δ (character (k i - k j))‖ ≤ ‖f‖ * ε := by
    rw [norm_smul]
    exact mul_le_mul (coefficient_norm_le f _) (h i j) (norm_nonneg _) (norm_nonneg _)
  simp only [smooth, map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card B : ℝ)⁻¹ *
        (∑ _i : B, ∑ _j : B, ‖f‖ * ε) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => term i j))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- The actual one-sided prime-frequency cube; using H + 1 includes degrees 0,...,H. -/
def boxMode {P : Finset ℕ} {H : ℕ} (i : P → Fin (H + 1)) (p : P) : ℤ :=
  ((i p).val : ℤ)

theorem eventually_smooth_comparison {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ f : C(Torus P, ℂ),
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (smooth (boxMode (P := P) (H := cutoff n)) f)‖ ≤
        ‖f‖ * C * modeError n m T := by
  obtain ⟨C, hC, hbox⟩ := eventually_fourier_box_character_bound hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbox, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hb hL
  dsimp only
  let n := rowCount α T
  let m := powerMesh β n
  let P := firstPrimes (dimension n m)
  let H := cutoff n
  let Δ := (Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)
  intro f
  have hmode (i j : P → Fin (H + 1)) :
      ‖Δ (character (boxMode i - boxMode j))‖ ≤ C / Real.log T := by
    let v : ℕ → ℤ := fun p => if hp : p ∈ P then (boxMode i - boxMode j) ⟨p, hp⟩ else 0
    have he : (fun p : P => v p) = boxMode i - boxMode j := by
      funext p
      simp [v, p.property]
    have hv : ∀ p ∈ P, |(v p : ℝ)| ≤ H := by
      intro p hp
      simp only [v, dif_pos hp, Pi.sub_apply, boxMode, Int.cast_sub, Int.cast_natCast]
      have hi : (i ⟨p, hp⟩).val ≤ H := Nat.le_of_lt_succ (i ⟨p, hp⟩).isLt
      have hj : (j ⟨p, hp⟩).val ≤ H := Nat.le_of_lt_succ (j ⟨p, hp⟩).isLt
      rw [abs_le]
      exact_mod_cast (by omega :
        (-(H : ℤ) ≤ ((i ⟨p, hp⟩).val : ℤ) - (j ⟨p, hp⟩).val) ∧
        (((i ⟨p, hp⟩).val : ℤ) - (j ⟨p, hp⟩).val ≤ H))
    have h := hb v hv
    rw [he] at h
    exact h
  have hcard : Fintype.card (P → Fin (H + 1)) = (H + 1) ^ dimension n m := by
    simp [P, (firstPrimes_spec (dimension n m)).1]
  have hcount : ((H + 1 : ℕ) : ℝ) ^ dimension n m ≤ (2 * (H : ℝ) + 1) ^ dimension n m := by
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H]
  have h := smooth_character_bound Δ (boxMode (P := P) (H := H)) f hmode
  rw [hcard, Nat.cast_pow] at h
  change ‖Δ (smooth (boxMode (P := P) (H := H)) f)‖ ≤
    ‖f‖ * C * ((2 * (H : ℝ) + 1) ^ dimension n m / Real.log T)
  calc
    _ ≤ _ := h
    _ ≤ (2 * (H : ℝ) + 1) ^ dimension n m * ‖f‖ * (C / Real.log T) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (norm_nonneg f))
        (div_nonneg hC.le hL.le)
    _ = _ := by ring
/-- The translated rectangular Dirichlet sum in the integration variable. -/
def translatedPacket (k : B → ι → ℤ) (x : Torus ι) : C(Torus ι, ℂ) :=
  ∑ i : B, character (k i) x • star (character (k i))

private theorem character_at_difference (u v : ι → ℤ) (x : Torus ι) :
    character (u - v) x = character u x * conj (character v x) := by
  classical
  rw [← character_mul_star]
  rfl

theorem translatedPacket_power (k : B → ι → ℤ) (x : Torus ι) :
    translatedPacket k x * star (translatedPacket k x) =
    ∑ i : B, ∑ j : B, character (k i - k j) x • star (character (k i - k j)) := by
  classical
  ext y
  simp only [translatedPacket, ContinuousMap.mul_apply, ContinuousMap.star_apply,
    ContinuousMap.smul_apply, ContinuousMap.sum_apply, Complex.star_def, smul_eq_mul, map_sum,
    map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, character_at_difference]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact nonnegative convolution identity. The kernel is the normalized absolute
square of the translated Dirichlet sum. -/
theorem smooth_apply_eq_convolution (k : B → ι → ℤ) (f : C(Torus ι, ℂ)) (x : Torus ι) :
    smooth k f x = (Fintype.card B : ℂ)⁻¹ *
      haarIntegral (f * (translatedPacket k x * star (translatedPacket k x))) := by
  classical
  rw [translatedPacket_power]
  simp only [smooth, coefficient, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem star_character_eq (k : ι → ℤ) : star (character k) = character (-k) := by
  classical
  have hzero : character (0 : ι → ℤ) = 1 := by
    ext x
    simp [character_apply]
  simpa only [hzero, one_mul, zero_sub] using (character_mul_star (0 : ι → ℤ) k)

theorem translatedPacket_mass (k : B → ι → ℤ) (hk : Function.Injective k) (x : Torus ι) :
    haarIntegral (translatedPacket k x * star (translatedPacket k x)) = Fintype.card B := by
  classical
  simp_rw [translatedPacket,star_character_eq]
  rw [haarIntegral_finite_gram]
  have hneg (i j : B) : -k i = -k j ↔ i = j := neg_inj.trans hk.eq_iff
  simp only [hneg, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_character_apply, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Complex.ofReal_one, mul_one]

theorem injective_boxMode (P : Finset ℕ) (H : ℕ) :
    Function.Injective (boxMode (P := P) (H := H)) := by
  intro i j h
  funext p
  apply Fin.ext
  exact_mod_cast (show ((i p).val : ℤ) = ((j p).val : ℤ) from congrFun h p)


/-- The average over actual zero occurrences contracts the supremum norm. -/
theorem normalized_sample_norm_le (P : Finset ℕ) (T : ℝ) (f : C(Torus P, ℂ)) :
    ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T) f‖ ≤ ‖f‖ := by
  classical
  change ‖(Ncount 0 T : ℂ)⁻¹ * sampleFunctional P T f‖ ≤ ‖f‖
  rw [norm_mul, norm_inv, Complex.norm_natCast, sampleFunctional_apply,
    ActualZeroOrdinate.sum_eq_copies]
  by_cases h : Ncount 0 T = 0
  · simp [h]
  · have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    calc
      _ ≤ (Ncount 0 T : ℝ)⁻¹ * ∑ _c : ActualZeroOrdinate.Copies T, ‖f‖ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
        exact (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => f.norm_coe_le_norm _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, ActualZeroOrdinate.card_copies, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- Mass-one Haar averaging contracts the supremum norm. -/
theorem haar_norm_le (f : C(Torus ι, ℂ)) : ‖haarIntegral f‖ ≤ ‖f‖ := by
  classical
  rw [haarIntegral_apply]
  calc
    _ ≤ ∫ y, ‖f y‖ ∂haar ι := norm_integral_le_integral_norm _
    _ ≤ ∫ _y : Torus ι, ‖f‖ ∂haar ι := by
      exact integral_mono (f.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) f.norm_coe_le_norm
    _ = _ := by simp

/-- Exact transfer to the original observable: the smoothing error is paid once
for each probability law. The empirical measure samples the actual zero orbit. -/
theorem eventually_test_comparison {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ f : C(Torus P, ℂ),
      let g := smooth (boxMode (P := P) (H := cutoff n)) f
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ ≤
      2 * ‖f - g‖ + ‖f‖ * C * modeError n m T := by
  obtain ⟨C, hC, hs⟩ := eventually_smooth_comparison hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs] with T hT
  dsimp only
  let n := rowCount α T
  let m := powerMesh β n
  let P := firstPrimes (dimension n m)
  let Δ := (Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)
  intro f
  let g := smooth (boxMode (P := P) (H := cutoff n)) f
  have herr : ‖Δ (f - g)‖ ≤ 2 * ‖f - g‖ := by
    exact (norm_sub_le _ _).trans (by
      linarith [normalized_sample_norm_le P T (f - g), haar_norm_le (f - g)])
  change ‖Δ f‖ ≤ 2 * ‖f - g‖ + ‖f‖ * C * modeError n m T
  calc
    _ = ‖Δ (f - g) + Δ g‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖Δ (f - g)‖ + ‖Δ g‖ := norm_add_le _ _
    _ ≤ _ := add_le_add herr (hT f)

private theorem fourier_sub_argument (j : ℤ) (u v : FractionalFejer.Circle₁) :
    fourier j (u - v) = fourier j u * conj (fourier j v) := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The complete packet factors pointwise into the one-circle Dirichlet sums,
one for each coordinate. -/
theorem box_translatedPacket (P : Finset ℕ) (H : ℕ) (x y : Torus P) :
    translatedPacket (boxMode (P := P) (H := H)) x y =
      ∏ p, FractionalFejer.dirichlet (H + 1) (x p - y p) := by
  classical
  simp only [translatedPacket, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.star_apply, Complex.star_def, smul_eq_mul, character_apply, map_prod,
    ← Finset.prod_mul_distrib, ← fourier_sub_argument]
  change (∑ a : P → Fin (H + 1), ∏ p, fourier ((a p).val : ℤ) (x p - y p)) = _
  rw [← Fintype.prod_sum (fun (p : P) (j : Fin (H + 1)) => fourier (j.val : ℤ) (x p - y p))]
  apply Finset.prod_congr rfl
  intro p _
  exact Fin.sum_univ_eq_sum_range (fun j => fourier (j : ℤ) (x p - y p)) (H + 1)

/-- The normalized tensor density at the displacement from y to x. -/
def circleWeight (H : ℕ) (t : FractionalFejer.Circle₁) : ℝ :=
  ‖FractionalFejer.dirichlet (H + 1) t‖ ^ 2 / ((H + 1 : ℕ) : ℝ)

def boxDensity (P : Finset ℕ) (H : ℕ) (x y : Torus P) : ℝ :=
  ∏ p, circleWeight H (x p - y p)

theorem boxDensity_nonneg (P : Finset ℕ) (H : ℕ) (x y : Torus P) :
    0 ≤ boxDensity P H x y := by
  apply Finset.prod_nonneg
  intro p _
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Normalized energy factorization, including its width to the number-of-primes power. -/
theorem box_translatedPacket_norm (P : Finset ℕ) (H : ℕ) (x y : Torus P) :
    ‖translatedPacket (boxMode (P := P) (H := H)) x y‖ ^ 2 /
      (Fintype.card (P → Fin (H + 1)) : ℝ) = boxDensity P H x y := by
  rw [box_translatedPacket, norm_prod, ← Finset.prod_pow]
  simp only [boxDensity, circleWeight, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- The original Fourier polynomial equals convolution against the product of the
normalized one-circle Fejér densities on the displacement torus. -/
theorem smooth_box_apply (P : Finset ℕ) (H : ℕ) (x : Torus P) (f : C(Torus P, ℂ)) :
    smooth (boxMode (P := P) (H := H)) f x = ∫ y, (boxDensity P H x y : ℂ) * f y ∂haar P := by
  rw [smooth_apply_eq_convolution, haarIntegral_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← box_translatedPacket_norm]
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

/-- Haar normalization on every coordinate gives normalization for the product. -/
theorem boxDensity_mass (P : Finset ℕ) (H : ℕ) (x : Torus P)
    (hm : ∫ t : FractionalFejer.Circle₁, circleWeight H t ∂AddCircle.haarAddCircle = 1) :
    ∫ y, boxDensity P H x y ∂haar P = 1 := by
  unfold boxDensity haar
  rw [integral_fintype_prod_eq_prod
    (fun (p : P) (t : FractionalFejer.Circle₁) => circleWeight H (x p - t))]
  simp_rw [integral_sub_left_eq_self (circleWeight H) AddCircle.haarAddCircle, hm]
  simp

/-- All coordinates except the observed one integrate to one. This equality
allows a different Lipschitz coefficient for each prime. -/
theorem boxDensity_marginal (P : Finset ℕ) (H : ℕ) (x : Torus P) (p : P)
    (g : FractionalFejer.Circle₁ → ℝ)
    (hm : ∫ t : FractionalFejer.Circle₁, circleWeight H t ∂AddCircle.haarAddCircle = 1) :
    ∫ y, boxDensity P H x y * g (x p - y p) ∂haar P =
      ∫ t : FractionalFejer.Circle₁, circleWeight H t * g t ∂AddCircle.haarAddCircle := by
  classical
  let q (i : P) (t : FractionalFejer.Circle₁) :=
    circleWeight H (x i - t) * (if i = p then g (x i - t) else 1)
  have he (y : Torus P) : boxDensity P H x y * g (x p - y p) = ∏ i, q i (y i) := by
    simp only [q, Finset.prod_mul_distrib, boxDensity]
    simp
  simp_rw [he, haar]
  rw [integral_fintype_prod_eq_prod]
  have hi (i : P) : (∫ t, q i t ∂AddCircle.haarAddCircle) =
      if i = p then (∫ t, circleWeight H t * g t ∂AddCircle.haarAddCircle) else 1 := by
    by_cases h : i = p
    · subst i
      simpa only [q, if_true] using
        (integral_sub_left_eq_self (fun t => circleWeight H t * g t)
          AddCircle.haarAddCircle (x p))
    · simp only [q, if_neg h, mul_one, integral_sub_left_eq_self, hm]
  simp_rw [hi]
  simp

def chord (t : FractionalFejer.Circle₁) : ℝ := ‖fourier 1 t - 1‖

private theorem continuous_circleWeight (H : ℕ) : Continuous (circleWeight H) := by
  unfold circleWeight FractionalFejer.dirichlet
  fun_prop

private theorem continuous_boxDensity (P : Finset ℕ) (H : ℕ) (x : Torus P) :
    Continuous (boxDensity P H x) := by
  apply continuous_finsetProd
  intro p _
  exact (continuous_circleWeight H).comp (continuous_const.sub (continuous_apply p))

private theorem continuous_chord : Continuous chord := by
  exact ((fourier (T := (1 : ℝ)) 1).continuous.sub continuous_const).norm

private theorem continuous_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [SecondCountableTopology E]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → E) (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Tensor Fejér smoothing of a coordinate-Lipschitz test. The remaining input is
the one-circle chord moment, independently of dimension and of the test. -/
theorem smooth_box_error (P : Finset ℕ) (H : ℕ) (f : C(Torus P, ℂ)) (L : P → ℝ)
    (hL : ∀ p, 0 ≤ L p)
    (hf : ∀ x y : Torus P, ‖f x - f y‖ ≤ ∑ p, L p * chord (x p - y p))
    (hm : ∫ t : FractionalFejer.Circle₁, circleWeight H t ∂AddCircle.haarAddCircle = 1)
    {e : ℝ} (he : (∫ t : FractionalFejer.Circle₁, circleWeight H t * chord t
      ∂AddCircle.haarAddCircle) ≤ e) :
    ‖f - smooth (boxMode (P := P) (H := H)) f‖ ≤ (∑ p, L p) * e := by
  classical
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  let w := boxDensity P H x
  have hw : Continuous w := continuous_boxDensity P H x
  have hc (p : P) : Continuous (fun y : Torus P => chord (x p - y p)) :=
    continuous_chord.comp (continuous_const.sub (continuous_apply p))
  have hs (p : P) : Integrable (fun y => L p * (w y * chord (x p - y p))) (haar P) :=
    continuous_integrable _ _ (continuous_const.mul (hw.mul (hc p)))
  have hmass : (∫ y, (w y : ℂ) ∂haar P) = 1 := by
    rw [integral_complex_ofReal]
    exact_mod_cast boxDensity_mass P H x hm
  have hfirst : f x = ∫ y, (w y : ℂ) * f x ∂haar P := by
    rw [integral_mul_const, hmass, one_mul]
  have hi : f x - smooth (boxMode (P := P) (H := H)) f x =
      ∫ y, (w y : ℂ) * (f x - f y) ∂haar P := by
    calc
      _ = (∫ y, (w y : ℂ) * f x ∂haar P) - ∫ y, (w y : ℂ) * f y ∂haar P :=
        congrArg₂ (· - ·) hfirst (smooth_box_apply P H x f)
      _ = _ := by
        simp_rw [mul_sub]
        rw [integral_sub]
        · exact continuous_integrable _ _ ((Complex.continuous_ofReal.comp hw).mul continuous_const)
        · exact continuous_integrable _ _ ((Complex.continuous_ofReal.comp hw).mul f.continuous)
  change ‖f x - smooth (boxMode (P := P) (H := H)) f x‖ ≤ _
  rw [hi]
  calc
    _ ≤ ∫ y, ‖(w y : ℂ) * (f x - f y)‖ ∂haar P := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ∑ p, L p * (w y * chord (x p - y p)) ∂haar P := by
      apply integral_mono
      · exact continuous_integrable _ _ (((Complex.continuous_ofReal.comp hw).mul
          (continuous_const.sub f.continuous)).norm)
      · exact integrable_finsetSum _ fun p _ => hs p
      · intro y
        change ‖(w y : ℂ) * (f x - f y)‖ ≤ ∑ p, L p * (w y * chord (x p - y p))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (boxDensity_nonneg P H x y)]
        calc
          _ ≤ w y * ∑ p, L p * chord (x p - y p) :=
            mul_le_mul_of_nonneg_left (hf x y) (boxDensity_nonneg P H x y)
          _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = ∑ p, L p * ∫ t, circleWeight H t * chord t ∂AddCircle.haarAddCircle := by
      rw [integral_finsetSum _ (fun p _ => hs p)]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_const_mul]
      exact congrArg (L p * ·) (boxDensity_marginal P H x p chord hm)
    _ ≤ (∑ p, L p) * e := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left he (hL p)

/-- The displacement chord is the Euclidean distance between the two prime phases. -/
theorem chord_difference (u v : FractionalFejer.Circle₁) :
    chord (u - v) = ‖fourier 1 u - fourier 1 v‖ := by
  have hnorm : ‖fourier 1 v‖ = 1 := Circle.norm_coe _
  have hmass : fourier 1 v * conj (fourier 1 v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  calc
    chord (u - v) = ‖(fourier 1 u - fourier 1 v) * conj (fourier 1 v)‖ := by
      simp only [chord, fourier_sub_argument, sub_mul, hmass]
    _ = _ := by rw [norm_mul, Complex.norm_conj, hnorm, mul_one]

/-- The real cosine coordinate used in every row has chord Lipschitz constant √2. -/
theorem scaled_cosine_difference (u v : FractionalFejer.Circle₁) :
    |Real.sqrt 2 * (fourier 1 u).re - Real.sqrt 2 * (fourier 1 v).re| ≤
      Real.sqrt 2 * chord (u - v) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), chord_difference]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (fourier 1 u - fourier 1 v))
    (Real.sqrt_nonneg _)

/-- Explicit tensor approximation for every coordinate-Lipschitz test. -/
theorem smooth_box_error_explicit (P : Finset ℕ) (H : ℕ) (f : C(Torus P, ℂ)) (L : P → ℝ)
    (hL : ∀ p, 0 ≤ L p)
    (hf : ∀ x y : Torus P, ‖f x - f y‖ ≤ ∑ p, L p * chord (x p - y p)) :
    ‖f - smooth (boxMode (P := P) (H := H)) f‖ ≤
      (∑ p, L p) * (6 * Real.log (1 + ((H + 1 : ℕ) : ℝ) / 2) / ((H + 1 : ℕ) : ℝ)) :=
  smooth_box_error P H f L hL hf (FractionalFejer.normalized_dirichlet_mass (Nat.succ_pos H))
    (FractionalFejer.normalized_dirichlet_chordMoment_le (Nat.succ_pos H))

/-- The actual normalized multiplicity-weighted zero sample versus product Haar:
a dimension-uniform arithmetic bound plus a fully explicit analytic remainder. -/
theorem eventually_coordinate_test_comparison {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      let W : ℝ := ((cutoff n + 1 : ℕ) : ℝ)
      ∀ (f : C(Torus P, ℂ)) (L : P → ℝ), (∀ p, 0 ≤ L p) →
      (∀ x y : Torus P, ‖f x - f y‖ ≤ ∑ p, L p * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ ≤
        2 * ((∑ p, L p) * (6 * Real.log (1 + W / 2) / W)) + ‖f‖ * C * modeError n m T := by
  obtain ⟨C, hC, hc⟩ := eventually_test_comparison hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with T h
  dsimp only
  intro f L hL hf
  exact (h f).trans (add_le_add (mul_le_mul_of_nonneg_left
    (smooth_box_error_explicit _ (cutoff (rowCount α T)) f L hL hf)
    (show 0 ≤ (2 : ℝ) by norm_num)) le_rfl)

/-- Per-coordinate Lipschitz constant for a bounded test of the joint scalar
and endpoint field built from variance-one cosine steps. -/
def passageCoordinateConstant (n m : ℕ) : ℝ :=
  Real.sqrt 2 * (1 / Real.sqrt (dimension n m) + (n : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt m)

private theorem moment_le_schedule {H : ℕ} (hH : 0 < H) :
    6 * Real.log (1 + ((H + 1 : ℕ) : ℝ) / 2) / ((H + 1 : ℕ) : ℝ) ≤
      6 * (Real.log (2 + (H : ℝ)) / (H : ℝ)) := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  push_cast
  have hg : Real.log (1 + ((H : ℝ) + 1) / 2) ≤ Real.log (2 + H) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog : 0 ≤ Real.log (2 + (H : ℝ)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 6 * Real.log (2 + (H : ℝ)) / (H + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ 6 * Real.log (2 + (H : ℝ)) / H :=
      div_le_div_of_nonneg_left (by positivity) hp (by linarith)
    _ = _ := by ring

/-- Uniform arithmetic and analytic budgets for tests of arbitrary fixed or varying
supremum bounds and coordinate Lipschitz scales. -/
theorem eventually_scaled_passage_test_bound {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ A M : ℝ, 0 ≤ A → 0 ≤ M → ∀ f : C(Torus P, ℂ), ‖f‖ ≤ M →
      (∀ x y : Torus P, ‖f x - f y‖ ≤
        ∑ p, (A * passageCoordinateConstant n m) * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ ≤
        12 * Real.sqrt 2 * A * fejerError n m + M * C * modeError n m T := by
  obtain ⟨C, hC, h⟩ := eventually_coordinate_test_comparison hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, (rowCount_tendsto hα).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hn ht
  dsimp only
  let n := rowCount α T
  let m := powerMesh β n
  let P := firstPrimes (dimension n m)
  let L := passageCoordinateConstant n m
  have hL : 0 ≤ L := by dsimp [L, passageCoordinateConstant]; positivity
  have hJ : 0 < cutoff n := pow_pos (lt_of_lt_of_le Nat.zero_lt_one hn) 4
  have hm : 0 ≤ modeError n m T := by unfold modeError; positivity
  intro A M hA _hM f hu hf
  have hcard : (∑ _p : P, A * L) = (dimension n m : ℝ) * (A * L) := by
    simp [P, (firstPrimes_spec (dimension n m)).1]
  have hterm : 0 ≤ A * L := mul_nonneg hA hL
  have htest := hT f (fun _ => A * L) (fun _ => hterm) hf
  rw [hcard] at htest
  refine htest.trans (add_le_add ?_ ?_)
  · have hmoment := mul_le_mul_of_nonneg_left (moment_le_schedule hJ)
        (show 0 ≤ (dimension n m : ℝ) * (A * L) from mul_nonneg (Nat.cast_nonneg _) hterm)
    calc
      _ ≤ 2 * ((dimension n m : ℝ) * (A * L) * (6 * (Real.log (2 + (cutoff n : ℝ)) / cutoff n))) :=
        mul_le_mul_of_nonneg_left hmoment (show 0 ≤ (2 : ℝ) by norm_num)
      _ = _ := by unfold L passageCoordinateConstant fejerError; ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hC.le) hm

/-- The schedule's original smoothing budget applies to every normalized test
with the joint scalar/field coordinate sensitivity. -/
theorem eventually_passage_test_bound {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ f : C(Torus P, ℂ), ‖f‖ ≤ 1 →
      (∀ x y : Torus P, ‖f x - f y‖ ≤ ∑ p, passageCoordinateConstant n m * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ ≤
        12 * Real.sqrt 2 * fejerError n m + C * modeError n m T := by
  obtain ⟨C, hC, h⟩ := eventually_scaled_passage_test_bound hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with T hT
  dsimp only
  intro f hu hf
  have hb := hT 1 1 (by norm_num) (by norm_num) f hu (by simpa only [one_mul] using hf)
  simpa only [mul_one, one_mul] using hb

/-- Uniform bounded-test convergence from actual zero sampling to Haar on the
valid schedule, for tests satisfying the verified array sensitivity budget. -/
theorem eventually_scaled_passage_test_lt {α β : ℝ} (hα : 0 < α) (hβ : 7 / 3 < β)
    (hf : β < 17 / 3) (hm : α * (1 + β) < 1) {A M e : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ f : C(Torus P, ℂ), ‖f‖ ≤ M →
      (∀ x y : Torus P, ‖f x - f y‖ ≤
        ∑ p, (A * passageCoordinateConstant n m) * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ < e := by
  have hs := power_schedule hα hβ hf hm
  obtain ⟨C, _, hc⟩ := eventually_scaled_passage_test_bound hα (show 2 ≤ β by linarith)
  have hlim := (hs.smoothing.const_mul (12 * Real.sqrt 2 * A)).add (hs.modes.const_mul (M * C))
  simp only [mul_zero, zero_add] at hlim
  filter_upwards [hc, hlim.eventually_lt_const he] with T hT ht
  dsimp only
  intro f hnorm hcoord
  exact (hT A M hA hM f hnorm hcoord).trans_lt ht

/-- Uniform bounded-test convergence from actual zero sampling to Haar on the
valid schedule, for tests satisfying the verified array sensitivity budget. -/
theorem eventually_passage_test_lt {α β : ℝ} (hα : 0 < α) (hβ : 7 / 3 < β)
    (hf : β < 17 / 3) (hm : α * (1 + β) < 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ f : C(Torus P, ℂ), ‖f‖ ≤ 1 →
      (∀ x y : Torus P, ‖f x - f y‖ ≤ ∑ p, passageCoordinateConstant n m * chord (x p - y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ < e := by
  have h := eventually_scaled_passage_test_lt hα hβ hf hm
    (A := 1) (M := 1) (by norm_num) (by norm_num) he
  filter_upwards [h] with T hT
  dsimp only
  intro f hu hcoord
  exact hT f hu (by simpa only [one_mul] using hcoord)

end RiemannResearch.Analysis.PrimePhasePassage.TensorFejer
