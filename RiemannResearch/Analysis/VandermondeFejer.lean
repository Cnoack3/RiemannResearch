import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.Analysis.SineGaussianMoment
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.LinearAlgebra.DeterminantTraceBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RiemannResearch.Analysis.OrdinateDeterminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic

/-!
# One-sided Fourier comparison at a collision

For the application to zeta factorial measures see VANDERMONDE_FEJER.md.
For the normalization of unfolded ordinates and the restricted-support
comparison problem see Lagarias and Rodgers, arXiv:1905.12123, §§2–3.
The phase convention here uses radians. We prove the transfer below,
without invoking the restricted-support theorem as a Lean result.
The comparison transform has a bounded second-difference primitive because
the weighted sine determinant contains a factor 1 - cos of the gap phase.
The actual cosine transform only needs positivity of a finite square.
No limiting correlation law is assumed by the finite estimates.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.VandermondeFejer

variable {G : Type*} [AddCommGroup G]

def band (m : ℕ) (a u : G) (F : G → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, F (u + i • a - j • a)

def packet (m : ℕ) (a u : G) (F : G → ℝ) : ℝ :=
  band m a 0 F + band m a u F

def diff (a : G) (C : G → ℝ) (v : G) : ℝ :=
  2 * C v - C (v + a) - C (v - a)

/-- The entire double sum has just three boundary terms. -/
theorem band_diff (m : ℕ) (a u : G) (C : G → ℝ) :
    band m a u (diff a C) = 2 * C u - C (u + m • a) - C (u - m • a) := by
  let f (i j : ℕ) := C (u + i • a - j • a)
  have aux (i j : ℕ) :
      diff a C (u + i • a - j • a) =
        (f (i+1) (j+1) - f (i+1) j) - (f i (j+1) - f i j) := by
    have e₁ : u + (i+1) • a - (j+1) • a = u + i • a - j • a := by
      simp only [add_smul, one_smul]
      abel
    have e₂ : u + (i+1) • a - j • a = u + i • a - j • a + a := by
      simp only [add_smul, one_smul]
      abel
    have e₃ : u + i • a - (j+1) • a = u + i • a - j • a - a := by
      simp only [add_smul, one_smul]
      abel
    simp only [f, e₁, e₂, e₃, diff]
    ring
  unfold band
  simp_rw [aux]
  have row (i : ℕ) :
      (∑ j ∈ range m, ((f (i+1) (j+1) - f (i+1) j) - (f i (j+1) - f i j))) =
        (f (i+1) m - f (i+1) 0) - (f i m - f i 0) := by
    rw [sum_sub_distrib, sum_range_sub (f (i+1)), sum_range_sub (f i)]
  simp_rw [row]
  rw [sum_range_sub (fun i => f i m - f i 0)]
  simp [f]
  ring

theorem packet_diff_le (m : ℕ) (a u : G) {C : G → ℝ} {W : ℝ}
    (h : ∀ v, |C v| ≤ W) : packet m a u (diff a C) ≤ 8 * W := by
  have h₁ (v : G) : band m a v (diff a C) ≤ 4 * W := by
    rw [band_diff]
    linarith [(abs_le.mp (h v)).2, (abs_le.mp (h (v+m • a))).1,
      (abs_le.mp (h (v-m • a))).1]
  unfold packet
  linarith [h₁ 0, h₁ u]

theorem diagonal_le (m : ℕ) (a u : G) {F : G → ℝ} (h : ∀ v, 0 ≤ F v) :
    (m : ℝ) * F u ≤ packet m a u F := by
  have h₀ : 0 ≤ band m a 0 F :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _
  refine le_add_of_nonneg_of_le h₀ ?_
  calc
    (m : ℝ) * F u = ∑ _i ∈ range m, F u := by simp
    _ ≤ band m a u F := by
      apply sum_le_sum
      intro i hi
      simpa using (single_le_sum (f := fun j : ℕ => F (u + i • a - j • a))
        (fun j _ => h _) hi)

theorem packet_sub (m : ℕ) (a u : G) (F B : G → ℝ) :
    packet m a u (fun v => F v - B v) = packet m a u F - packet m a u B := by
  simp only [packet, band, sum_sub_distrib]
  ring

/-- Only the positive part of the empirical excess is charged. -/
def excess (A B : G → ℝ) (v : G) : ℝ := max (A v - B v) 0

theorem signed_balance (m : ℕ) (a u : G) (A B : G → ℝ) :
    packet m a u A - packet m a u B =
      packet m a u (excess A B) - packet m a u (excess B A) := by
  rw [← packet_sub, ← packet_sub]
  congr 1
  funext v
  unfold excess
  rcases le_total (A v) (B v) with h | h
  · rw [max_eq_right (by linarith : A v - B v ≤ 0),
        max_eq_left (by linarith : 0 ≤ B v - A v)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ A v - B v),
        max_eq_right (by linarith : B v - A v ≤ 0)]
    ring

/-- A one-sided estimate on two arithmetic progressions controls both signs. -/
theorem comparison (m : ℕ) (a u : G) {W : ℝ} {A C : G → ℝ}
    (hA : 0 ≤ packet m a u A) (hC : ∀ v, |C v| ≤ W) :
    (m : ℝ) * |A u - diff a C u| ≤
      8 * W + packet m a u (excess A (diff a C)) := by
  let B := diff a C
  have hW := (abs_nonneg _).trans (hC u)
  have p := diagonal_le m a u (F := excess A B) (fun _ => le_max_right _ _)
  have q := diagonal_le m a u (F := excess B A) (fun _ => le_max_right _ _)
  have e := signed_balance m a u A B
  have b : packet m a u B ≤ 8 * W := packet_diff_le m a u hC
  change (m : ℝ) * |A u - B u| ≤ 8 * W + packet m a u (excess A B)
  rcases le_total (B u) (A u) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have r : excess A B u = A u - B u := max_eq_left (sub_nonneg.mpr h)
    rw [r] at p
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have r : excess B A u = B u - A u := max_eq_left (sub_nonneg.mpr h)
    rw [r] at q
    linarith

/-- A single atom gives a nonnegative packet even when the added phase
has negative cosine. The two squares come from a geometric sum. -/
theorem cos_square (m : ℕ) (x y : ℝ) :
    (∑ i ∈ range m, ∑ j ∈ range m,
      Real.cos (y + (i : ℝ) * x - (j : ℝ) * x)) =
    Real.cos y * ((∑ i ∈ range m, Real.cos ((i : ℝ) * x)) ^ 2 +
      (∑ i ∈ range m, Real.sin ((i : ℝ) * x)) ^ 2) := by
  simp only [Real.cos_sub, Real.cos_add, Real.sin_add, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

variable {Ω : Type*}

def transform [Fintype Ω] (w : Ω → ℝ) (p : Ω → G →+ ℝ) (v : G) : ℝ :=
  ∑ x, w x * Real.cos (p x v)

theorem band_transform [Fintype Ω] (w : Ω → ℝ) (p : Ω → G →+ ℝ) (m : ℕ) (a u : G) :
    band m a u (transform w p) =
      ∑ x, w x * (Real.cos (p x u) *
        ((∑ i ∈ range m, Real.cos ((i : ℝ) * p x a)) ^ 2 +
          (∑ i ∈ range m, Real.sin ((i : ℝ) * p x a)) ^ 2)) := by
  unfold band transform
  simp only [map_sub, map_add, map_nsmul, nsmul_eq_mul]
  rw [show (∑ x, w x * (Real.cos (p x u) *
        ((∑ i ∈ range m, Real.cos ((i : ℝ) * p x a)) ^ 2 +
          (∑ i ∈ range m, Real.sin ((i : ℝ) * p x a)) ^ 2))) =
      ∑ x, ∑ i ∈ range m, ∑ j ∈ range m, w x *
        Real.cos (p x u + (i : ℝ) * p x a - (j : ℝ) * p x a) by
    simp only [← Finset.mul_sum, cos_square]]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem packet_transform [Fintype Ω] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (p : Ω → G →+ ℝ) (m : ℕ) (a u : G) : 0 ≤ packet m a u (transform w p) := by
  unfold packet
  rw [band_transform, band_transform, ← sum_add_distrib]
  apply sum_nonneg
  intro x _
  rw [map_zero, Real.cos_zero, ← mul_add, ← add_mul]
  exact mul_nonneg (hw x) (mul_nonneg (by linarith [Real.neg_one_le_cos (p x u)])
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem packet_limit {ι : Type*} {l : Filter ι} {A : ι → G → ℝ} {B : G → ℝ}
    (h : ∀ v, Tendsto (fun t => excess (A t) B v) l (𝓝 0)) (m : ℕ) (a u : G) :
    Tendsto (fun t => packet m a u (excess (A t) B)) l (𝓝 0) := by
  have h₁ (v : G) : Tendsto (fun t => band m a v (excess (A t) B)) l (𝓝 0) := by
    unfold band
    simpa using (tendsto_finsetSum (range m) (fun i _ =>
      tendsto_finsetSum (range m) (fun j _ => h (v + i • a - j • a))))
  simpa [packet] using (h₁ 0).add (h₁ u)

/-- No uniform estimate in the frequency is required. Choose the packet size
first, then let the observation cutoff tend to infinity. -/
theorem tendsto_of_excess {ι : Type*} {l : Filter ι} {A : ι → G → ℝ} {C : G → ℝ}
    {W : ℝ} (a u : G) (hpos : ∀ t m, 0 ≤ packet m a u (A t))
    (hC : ∀ v, |C v| ≤ W)
    (h : ∀ v, Tendsto (fun t => excess (A t) (diff a C) v) l (𝓝 0)) :
    Tendsto (fun t => A t u) l (𝓝 (diff a C u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * W / ε)
  have hm' : 8 * W < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hW := (abs_nonneg _).trans (hC u)
  have hm0 : 0 < (m : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * ε) hε.le
  filter_upwards [(packet_limit h m a u).eventually
    (gt_mem_nhds (sub_pos.mpr hm'))] with t ht
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ hm0.le
  exact lt_of_le_of_lt (comparison m a u (hpos t m) hC) (by linarith)

open OrdinateDeterminant Zeta23

/-- Ordered distinct occurrence labels. Equal ordinates are never deduplicated. -/
abbrev Tuple (T : ℝ) (k : ℕ) := Fin (k+1) ↪ Fin (Ncount 0 T)

def unfolded (γ : ℝ) := γ * Real.log |γ| / (2 * Real.pi)

def gaps {k : ℕ} {T : ℝ} (x : Tuple T k) (i : Fin k) : ℝ :=
  unfolded (heights T (x i.succ)) - unfolded (heights T (x 0))

def phase {k : ℕ} (x : Fin k → ℝ) : (Fin k → ℝ) →+ ℝ where
  toFun v := ∑ i, v i * x i
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, sum_add_distrib]

/-- Anchor at the first label and divide by the number of possible anchors. -/
def actual {k : ℕ} (w : (Fin k → ℝ) → ℝ) (T : ℝ) (v : Fin k → ℝ) : ℝ :=
  transform (fun x : Tuple T k => w (gaps x) / (Ncount 0 T : ℝ))
    (fun x => phase (gaps x)) v

theorem actual_packet {k : ℕ} {w : (Fin k → ℝ) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (T : ℝ) (m : ℕ) (a u : Fin k → ℝ) :
    0 ≤ packet m a u (actual w T) := by
  exact packet_transform (w := fun x : Tuple T k => w (gaps x) / (Ncount 0 T : ℝ))
    (fun x => div_nonneg (hw _) (by positivity)) (fun x => phase (gaps x)) m a u

/-- Conditional comparison for the actual zero factorial sums. The one-sided
hypothesis must be established arithmetically. -/
theorem actual_limit {k : ℕ} {w C : (Fin k → ℝ) → ℝ} {W : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hC : ∀ v, |C v| ≤ W) (a u : Fin k → ℝ)
    (h : ∀ v, Tendsto (fun T => excess (actual w T) (diff a C) v) atTop (𝓝 0)) :
    Tendsto (fun T => actual w T u) atTop (𝓝 (diff a C u)) :=
  tendsto_of_excess a u (fun T m => actual_packet hw T m a u) hC h

open MeasureTheory Matrix SinePalmRankTail
open scoped Matrix
open RiemannResearch.RH.Pareto.ResidueMellin
variable {k : ℕ}

/-- The rank k reduced Palm density, with the anchor at zero. -/
def rho (x : Fin k → ℝ) : ℝ :=
  (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det

theorem rho_zero {x : Fin k → ℝ} {i : Fin k} (h : x i = 0) : rho x = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [reducedSineKernel, h, Real.sinc_neg]

/-- Rescale just one row and column. The remaining gaps are unrestricted. -/
theorem quotient_bound (i : Fin k) (x : Fin k → ℝ) :
    |rho x / x i ^ 2| ≤ Real.exp (Real.pi ^ 2 / 3) := by
  let A := Matrix.of (fun j l => reducedSineKernel (x j) (x l))
  let d (j : Fin k) := if j = i then (x i)⁻¹ else 1
  let D := Matrix.diagonal d
  let R := D * A * Dᴴ
  have ps : A.PosSemidef := reducedSineKernel_posSemidef x
  have pr : R.PosSemidef := ps.mul_mul_conjTranspose_same D
  have de : D.det = (x i)⁻¹ := by simp [D, d, Matrix.det_diagonal]
  have rd : R.det = rho x / x i ^ 2 := by
    change (D * A * Dᴴ).det = A.det / x i ^ 2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, de, star_trivial]
    simp only [div_eq_mul_inv]
    ring
  have bound (j : Fin k) : -(1 - R) j j ≤ if j = i then Real.pi ^ 2 / 3 else 0 := by
    have hD : Dᴴ = D := by simp [D]
    unfold R
    rw [hD]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, D,
      Matrix.diagonal_mul, Matrix.mul_diagonal, A, Matrix.of_apply,
      reducedSineKernel_diag]
    by_cases he : j = i
    · subst j
      simp only [d, if_true]
      by_cases hx : x i = 0
      · simp only [hx, _root_.inv_zero, mul_zero, sub_zero]
        nlinarith [sq_nonneg Real.pi]
      have hv := GaussianGapTests.one_sub_sinc_sq_le (Real.pi * x i)
      have hs := mul_le_mul_of_nonneg_right hv (sq_nonneg (x i)⁻¹)
      have hid : (Real.pi * x i) ^ 2 / 3 * ((x i)⁻¹) ^ 2 = Real.pi ^ 2 / 3 := by
        field_simp
      rw [hid] at hs
      linarith
    · simp only [d, if_neg he, one_mul, mul_one]
      linarith [sq_nonneg (Real.sinc (Real.pi * x j))]
  have ht : -(1 - R).trace ≤ Real.pi ^ 2 / 3 := by
    rw [Matrix.trace, ← Finset.sum_neg_distrib]
    simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => bound j)
  rw [← rd, abs_of_nonneg pr.det_nonneg]
  exact pr.det_le_exp_neg_trace_defect.trans (Real.exp_le_exp.mpr ht)

def primitive (i : Fin k) (b : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  b x * (rho x / x i ^ 2)

theorem primitive_integrable (i : Fin k) {b : (Fin k → ℝ) → ℝ} (hb : Integrable b) :
    Integrable (primitive i b) := by
  have hc : Continuous (rho (k := k)) := by
    unfold rho
    apply Continuous.matrix_det
    exact continuous_pi fun j => continuous_pi fun l =>
      (Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply j).sub (continuous_apply l)))).sub
      ((Real.continuous_sinc.comp (continuous_const.mul (continuous_apply j))).mul
        (Real.continuous_sinc.comp (continuous_const.mul (continuous_apply l))))
  have hq : Measurable (fun x : Fin k → ℝ => rho x / x i ^ 2) :=
    hc.measurable.div ((measurable_pi_apply i).pow_const 2)
  apply (hb.norm.mul_const (Real.exp (Real.pi ^ 2 / 3))).mono'
    (hb.aestronglyMeasurable.mul hq.aestronglyMeasurable)
  filter_upwards with x
  change ‖b x * (rho x / x i ^ 2)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (rho x / x i ^ 2)]
  exact mul_le_mul_of_nonneg_left (quotient_bound i x) (norm_nonneg _)

def wave (v x : Fin k → ℝ) : ℝ := Real.cos (phase x v)

def cosineIntegral (q : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) : ℝ :=
  ∫ x, q x * wave v x

theorem wave_integrable {q : (Fin k → ℝ) → ℝ} (hq : Integrable q) (v : Fin k → ℝ) :
    Integrable (fun x => q x * wave v x) := by
  have hw : Continuous (wave v) := by
    change Continuous (fun x : Fin k → ℝ => Real.cos (∑ i, v i * x i))
    fun_prop
  apply hq.norm.mono' (hq.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  filter_upwards with x
  change ‖q x * wave v x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (wave v x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem cosine_bound (q : (Fin k → ℝ) → ℝ) (hq : Integrable q) (v : Fin k → ℝ) :
    |cosineIntegral q v| ≤ ∫ x, ‖q x‖ := by
  rw [cosineIntegral, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hq.norm
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (wave v x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

def mask (i : Fin k) (b : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :=
  b x * Real.sinc (x i / 2) ^ 2

def step (i : Fin k) (j : Fin k) : ℝ := if j = i then 1 else 0

def sine (i : Fin k) (b : (Fin k → ℝ) → ℝ) :=
  cosineIntegral (fun x => mask i b x * rho x)

theorem sine_diff (i : Fin k) {b : (Fin k → ℝ) → ℝ} (hb : Integrable b) :
    sine i b = diff (step i) (cosineIntegral (primitive i b)) := by
  have h := wave_integrable (primitive_integrable i hb)
  funext v
  have hsub : Integrable (fun x => 2 * (primitive i b x * wave v x) -
      primitive i b x * wave (v + step i) x) :=
    ((h v).const_mul (2:ℝ)).sub (h (v + step i))
  unfold sine diff cosineIntegral
  rw [← integral_const_mul, ← integral_sub ((h v).const_mul _) (h _),
    ← integral_sub hsub (h (v - step i))]
  apply integral_congr_ae
  filter_upwards with x
  have hs : phase x (step i) = x i := by simp [phase, step]
  simp only [wave, map_add, map_sub, hs, Real.cos_add, Real.cos_sub, mask, primitive]
  by_cases hx : x i = 0
  · simp [rho_zero hx]
  have he : Real.sinc (x i / 2) ^ 2 = (2 - 2 * Real.cos (x i)) / (x i)^2 := by
    rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num : (2:ℝ) ≠ 0))]
    have hc : Real.cos (x i) = 1 - 2 * Real.sin (x i / 2) ^ 2 := by
      have ht := Real.cos_two_mul_eq_one_sub (x i / 2)
      rw [show 2 * (x i / 2) = x i by ring] at ht
      exact ht
    rw [hc]
    field_simp
    ring
  rw [he]
  ring

/-- At every fixed rank, an upper bound on each real cosine coefficient
implies agreement with the reduced sine determinant on every cosine mode. -/
theorem actual_sine_limit (i : Fin k) {b : (Fin k → ℝ) → ℝ}
    (hb : Integrable b) (hp : ∀ x, 0 ≤ b x)
    (upper : ∀ v, Tendsto (fun T => excess (actual (mask i b) T) (sine i b) v)
      atTop (𝓝 0)) (u : Fin k → ℝ) :
    Tendsto (fun T => actual (mask i b) T u) atTop (𝓝 (sine i b u)) := by
  rw [sine_diff i hb] at upper ⊢
  exact actual_limit (fun x => mul_nonneg (hp x) (sq_nonneg _))
    (cosine_bound _ (primitive_integrable i hb)) (step i) u upper

end RiemannResearch.Analysis.VandermondeFejer
