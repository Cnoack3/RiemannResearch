import RiemannResearch.Analysis.PrimeGramNewton
import RiemannResearch.Analysis.PrimeGramVolterra

/-!
# Shrinking clusters of physical prime columns

All matrices below use the original finite prime weights. Translating every node
by the same amount preserves the Gram entries. The integral columns extend the
Vandermonde quotient to repeated and arbitrarily near-coincident nodes.
-/
noncomputable section
open Finset Matrix Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace

def integralRows (k : ℕ) (T : ℝ) (u : ℕ → ℝ) : Matrix (Fin (⌊T⌋₊+1)) (Fin k) ℂ :=
  Matrix.of fun n j ↦ volterra (2*Real.pi) (nodePrefix u j.val) (u j.val) (freq T n)

def integralGram (k : ℕ) (T : ℝ) (u : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  (integralRows k T u).conjTranspose * rowWeights T * integralRows k T u

def derivativeScale (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ (Complex.I * ((2*Real.pi:ℝ):ℂ)) ^ i.val

def centeringScale (k : ℕ) (u : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun j ↦ wave (2*Real.pi) (u j.val) (-1/2)

private theorem newtonEval_prefix {k : ℕ} (u : ℕ → ℝ) (i j : Fin k) :
    newtonEval (fun a : Fin k ↦ u a.val) i j = prefixProduct u i.val (u j.val) := by
  classical
  unfold newtonEval prefixProduct
  simp only [Matrix.of_apply]
  apply Finset.prod_bij (fun a _ ↦ a.val)
  · exact fun a ha ↦ Finset.mem_range.mpr (show a < i from Finset.mem_Iio.mp ha)
  · exact fun a _ b _ he ↦ Fin.ext he
  · intro n hn
    have hn' := Finset.mem_range.mp hn
    exact ⟨⟨n,hn'.trans i.isLt⟩, Finset.mem_Iio.mpr (show (⟨n,hn'.trans i.isLt⟩ : Fin k) < i from hn'), rfl⟩
  · intro _ _
    rfl

theorem phaseRows_volterra (k : ℕ) (T : ℝ) (u : ℕ → ℝ) :
    phaseRows T (fun j : Fin k ↦ u j.val) =
      integralRows k T u * derivativeScale k * newtonEval (fun j : Fin k ↦ u j.val) *
      centeringScale k u := by
  classical
  ext n j
  simp only [phaseRows,Matrix.of_apply,centeringScale,Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp only [derivativeScale,Matrix.mul_diagonal,integralRows,Matrix.of_apply,newtonEval_prefix]
  have he := wave_newton_at_node (2*Real.pi) (freq T n) u j.isLt
  rw [← Fin.sum_univ_eq_sum_range _ k] at he
  have hcol : (∑ i : Fin k, volterra (2*Real.pi) (nodePrefix u i.val) (u i.val) (freq T n) *
    (Complex.I*((2*Real.pi:ℝ):ℂ))^i.val * prefixProduct u i.val (u j.val)) =
    wave (2*Real.pi) (u j.val) (freq T n) := by
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcol]
  unfold centeredLogPhase wave freq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gram_weighted_change {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℂ)
    (W : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    ((Q*B).conjTranspose * W * (Q*B)).det =
      (‖B.det‖^2 : ℝ) * (Q.conjTranspose * W * Q).det := by
  rw [Matrix.conjTranspose_mul]
  have hh : B.conjTranspose * Q.conjTranspose * W * (Q*B) =
      B.conjTranspose * (Q.conjTranspose * W * Q) * B := by simp only [Matrix.mul_assoc]
  rw [hh,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  rw [show star B.det*(Q.conjTranspose*W*Q).det*B.det =
      (B.det*star B.det)*(Q.conjTranspose*W*Q).det by ring]
  simp [Complex.star_def, Complex.mul_conj, Complex.sq_norm]

theorem primeGram_integral_factor (k : ℕ) (T : ℝ) (u : ℕ → ℝ) :
    (primeGram T (fun j : Fin k ↦ u j.val)).det =
      ((∏ j : Fin k, (2*Real.pi)^j.val)^2 * (vandermondeFactor (fun j : Fin k ↦ u j.val))^2 : ℝ) *
      (integralGram k T u).det := by
  classical
  rw [primeGram_matrix,phaseRows_volterra]
  have hg : integralRows k T u * derivativeScale k * newtonEval (fun j : Fin k ↦ u j.val) *
      centeringScale k u = integralRows k T u *
        (derivativeScale k * newtonEval (fun j : Fin k ↦ u j.val) * centeringScale k u) := by
    simp only [Matrix.mul_assoc]
  rw [hg,gram_weighted_change,Matrix.det_mul,Matrix.det_mul,newtonEval_det]
  simp only [centeringScale,derivativeScale,Matrix.det_diagonal,norm_mul,norm_prod,norm_wave,
    Finset.prod_const_one,mul_one,norm_pow,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity), mul_pow,sq_abs,integralGram]
  simp [abs_of_pos Real.pi_pos]

private theorem monoNorm {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (r : ℕ) :
    ‖((x^r / r.factorial:ℝ):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg hx.1 _) (Nat.cast_nonneg _))]
  apply (div_le_one (by exact_mod_cast Nat.factorial_pos r)).mpr
  exact (pow_le_one₀ hx.1 hx.2).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))

private theorem prefix_bound {k : ℕ} {u : ℕ → ℝ} {h : ℝ} (hs : ∀ j < k, |u j| ≤ h)
    (j : Fin k) : ∀ v ∈ nodePrefix u j.val, |v| ≤ h := by
  intro v hv
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
  exact hs n ((List.mem_range.mp hn).trans j.isLt)

private theorem row_approx {k : ℕ} (u : ℕ → ℝ) (j : Fin k) {h x : ℝ}
    (hh : 0 ≤ h) (hs : ∀ i < k, |u i| ≤ h) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖volterra (2*Real.pi) (nodePrefix u j.val) (u j.val) x - ((x^j.val / j.val.factorial:ℝ):ℂ)‖ ≤
      ((j.val:ℝ)+1)*(2*Real.pi)*h := by
  simpa [nodePrefix,Nat.cast_add,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] using
    volterra_uniform_error hh (2*Real.pi) (nodePrefix u j.val) (u j.val)
      (prefix_bound hs j) (hs j.val j.isLt) hx

theorem integralGram_entry_error {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hs : ∀ i < k, |u i| ≤ h) (i j : Fin k) :
    ‖integralGram k T u i j -
      ((moment T (i.val+j.val) / (i.val.factorial*j.val.factorial:ℝ) : ℝ):ℂ)‖ ≤
      moment T 0 * (((i.val:ℝ)+j.val+2)*(2*Real.pi)*h) := by
  classical
  let f := fun (l : Fin k) (n : ℕ) ↦ volterra (2*Real.pi) (nodePrefix u l.val) (u l.val) (freq T n)
  let p := fun (l : Fin k) (n : ℕ) ↦ (freq T n)^l.val / (l.val.factorial : ℝ)
  let e := fun n : ℕ ↦ star (f i n) * f j n - ((p i n * p j n : ℝ):ℂ)
  have hb (n : ℕ) (hn : n ∈ rows T) : ‖e n‖ ≤ ((i.val:ℝ)+j.val+2)*(2*Real.pi)*h := by
    have hx := row_frequency_bounds ht hn
    have hi := row_approx u i hh hs hx
    have hj := row_approx u j hh hs hx
    have hni : ‖f i n‖ ≤ 1 := volterra_norm_le_one _ _ _ hx
    have he : e n = star (f i n) * (f j n - (p j n : ℂ)) +
        star (f i n - (p i n:ℂ)) * (p j n : ℂ) := by
      simp only [e,Complex.ofReal_mul,star_sub,Complex.star_def,Complex.conj_ofReal]
      ring
    rw [he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1*(((j.val:ℝ)+1)*(2*Real.pi)*h) + (((i.val:ℝ)+1)*(2*Real.pi)*h)*1 := by
        simp only [norm_mul,norm_star]
        exact add_le_add (mul_le_mul hni hj (norm_nonneg _) zero_le_one)
          (mul_le_mul hi (monoNorm hx j.val) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hG : integralGram k T u i j = ∑ n ∈ rows T, (weight T n:ℂ) * (star (f i n)*f j n) := by
    change (∑ n : Fin (⌊T⌋₊+1), ((integralRows k T u).conjTranspose * rowWeights T) i n *
      integralRows k T u n j) = _
    simp only [rowWeights,Matrix.mul_diagonal,Matrix.conjTranspose_apply,integralRows, Matrix.of_apply]
    change (∑ n : Fin (⌊T⌋₊+1), star (f i n) * (weight T n:ℂ) * f j n) = _
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ star (f i n) * (weight T n:ℂ) * f j n) (⌊T⌋₊ + 1)]
    apply Finset.sum_congr rfl
    intro n _; ring
  have hP : ((moment T (i.val+j.val)/(i.val.factorial*j.val.factorial:ℝ):ℝ):ℂ) =
      ∑ n ∈ rows T, (weight T n : ℂ) * ((p i n * p j n:ℝ):ℂ) := by
    unfold moment
    rw [Finset.sum_div]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    simp [p,pow_add]
    <;> ring
  rw [hG,hP,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ n ∈ rows T, weight T n * (((i.val:ℝ)+j.val+2)*(2*Real.pi)*h) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (row_weight_nonneg ht _)]
      exact mul_le_mul_of_nonneg_left (hb n hn) (row_weight_nonneg ht _)
    _ = _ := by rw [← Finset.sum_mul]; simp [moment]

def dividedHilbert (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ ((1 / (((i.val:ℝ)+j.val+1)*i.val.factorial*j.val.factorial) : ℝ):ℂ)

theorem integralGram_tendsto {k : ℕ} {h : ℝ → ℝ} (u : ℝ → ℕ → ℝ)
    (hl : Tendsto h atTop (𝓝 0)) (hh : ∀ᶠ T in atTop, 0 ≤ h T)
    (hs : ∀ᶠ T in atTop, ∀ i < k, |u T i| ≤ h T) :
    Tendsto (fun T ↦ integralGram k T (u T)) atTop (𝓝 (dividedHilbert k)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let a := fun T : ℝ ↦ ((moment T (i.val+j.val) / (i.val.factorial*j.val.factorial:ℝ):ℝ):ℂ)
  have ha : Tendsto a atTop (𝓝 (dividedHilbert k i j)) := by
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((moment_tendsto (i.val+j.val)).div_const (i.val.factorial*j.val.factorial:ℝ))
    convert H using 1 <;> simp [dividedHilbert,a,Nat.cast_add,Function.comp_def] <;> ring
  have hz : Tendsto (fun T ↦ integralGram k T (u T) i j - a T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _
      (show Tendsto (fun T ↦ moment T 0 * ((((i.val:ℝ)+j.val+2)*(2*Real.pi))*h T)) atTop (𝓝 0) by
        simpa using (moment_tendsto 0).mul (hl.const_mul (((i.val:ℝ)+j.val+2)*(2*Real.pi))))
    filter_upwards [eventually_gt_atTop (1:ℝ),hh,hs] with T ht ht₀ hS
    exact integralGram_entry_error ht (u T) ht₀ hS i j
  simpa only [sub_add_cancel,zero_add] using hz.add ha

theorem integralGram_det_tendsto {k : ℕ} {h : ℝ → ℝ} (u : ℝ → ℕ → ℝ)
    (hl : Tendsto h atTop (𝓝 0)) (hh : ∀ᶠ T in atTop, 0 ≤ h T)
    (hs : ∀ᶠ T in atTop, ∀ i < k, |u T i| ≤ h T) :
    Tendsto (fun T ↦ (integralGram k T (u T)).det) atTop (𝓝 (dividedHilbert k).det) :=
  (continuous_id.matrix_det.continuousAt).tendsto.comp (integralGram_tendsto u hl hh hs)


theorem dividedHilbert_det (k : ℕ) :
    (dividedHilbert k).det =
      (((∏ i : Fin k, 1 / (i.val.factorial:ℝ))^2 * (hilbertMoment 1 k).det : ℝ):ℂ) := by
  classical
  let d : Fin k → ℂ := fun i ↦ ((1 / (i.val.factorial : ℝ) : ℝ):ℂ)
  let H := (hilbertMoment 1 k).map Complex.ofReal
  have hmat : dividedHilbert k = diagonal d * H * diagonal d := by
    ext i j
    simp [dividedHilbert,Matrix.mul_diagonal,Matrix.diagonal_mul,H,hilbertMoment,d]
    <;> ring
  rw [hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  have hdet : H.det = ((hilbertMoment 1 k).det : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  rw [hdet]
  push_cast
  simp only [d,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  ring

def confluentCoefficient (k : ℕ) : ℝ :=
  (∏ j : Fin k, (2*Real.pi)^j.val)^2 * (∏ j : Fin k, 1/(j.val.factorial:ℝ))^2 *
    (hilbertMoment 1 k).det

theorem confluentCoefficient_pos (k : ℕ) : 0 < confluentCoefficient k := by
  have h₁ : 0 < ∏ j : Fin k, (2*Real.pi)^j.val := Finset.prod_pos fun _ _ ↦ by positivity
  have h₂ : 0 < ∏ j : Fin k, 1 / (j.val.factorial:ℝ) := Finset.prod_pos fun _ _ ↦ by positivity
  exact mul_pos (mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)) (hilbert_det_pos _ zero_lt_one)

theorem confluentCoefficient_two : confluentCoefficient 2 = Real.pi^2/3 := by
  rw [confluentCoefficient,hilbert_det_two]
  norm_num [Fin.prod_univ_succ, Fin.isValue]
  <;> ring

theorem confluentCoefficient_three : confluentCoefficient 3 = Real.pi^6/135 := by
  rw [confluentCoefficient,hilbert_det_three]
  norm_num [Fin.prod_univ_succ, Fin.isValue,Nat.factorial]
  <;> ring

theorem shrinking_cluster_quotient {k : ℕ} {h : ℝ → ℝ} (u : ℝ → ℕ → ℝ)
    (hl : Tendsto h atTop (𝓝 0)) (hh : ∀ᶠ T in atTop, 0 ≤ h T)
    (hs : ∀ᶠ T in atTop, ∀ i < k, |u T i| ≤ h T)
    (hne : ∀ᶠ T in atTop, vandermondeFactor (fun j : Fin k ↦ u T j.val) ≠ 0) :
    Tendsto (fun T ↦ (primeGram T (fun j : Fin k ↦ u T j.val)).det /
      (vandermondeFactor (fun j : Fin k ↦ u T j.val):ℂ)^2)
      atTop (𝓝 (confluentCoefficient k : ℂ)) := by
  let a : ℂ := (((∏ j : Fin k, (2*Real.pi)^j.val)^2:ℝ):ℂ)
  have hm := (integralGram_det_tendsto u hl hh hs).const_mul a
  have he : a * (dividedHilbert k).det = (confluentCoefficient k:ℂ) := by
    rw [dividedHilbert_det]
    dsimp [a,confluentCoefficient]
    push_cast
    ring
  rw [he] at hm
  apply hm.congr'
  filter_upwards [hne] with T ht
  rw [primeGram_integral_factor]
  have hz : (vandermondeFactor (fun j : Fin k ↦ u T j.val):ℂ) ≠ 0 := by exact_mod_cast ht
  dsimp only [a]
  push_cast
  field_simp [hz]
  <;> ring

/-- A drifting cluster center cancels exactly from every Gram entry. -/
theorem primeGram_translate {k : ℕ} (T a : ℝ) (u : Fin k → ℝ) :
    primeGram T (fun i ↦ a+u i) = primeGram T u := by
  ext i j; simp [primeGram]

theorem vandermonde_translate {k : ℕ} (a : ℝ) (u : Fin k → ℝ) :
    vandermondeFactor (fun i ↦ a+u i) = vandermondeFactor u := by
  simp [vandermondeFactor]

end RiemannResearch.Analysis.PrimeGramCurvature
