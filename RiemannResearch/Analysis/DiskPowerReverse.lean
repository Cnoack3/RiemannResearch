import RiemannResearch.Analysis.DiskPowerBlocks
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-!
# Backward detection and the odd-power transform

Source: The Critical Line, finite late blocks of Gaussian prime jumps.
Reverse a retained annulus about a prescribed last index, paying a single
radial loss. The half-step transform keeps the pole at minus one explicit.
No distinctness, phase gaps or simple-root hypotheses enter the reversal.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.DiskPowerDetection

variable {ι : Type*}

/-- Exact reversal on the entire prefix ending at T. -/
theorem trace_reverse (S : Finset ι) (z c : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (r : ℝ) {k T : ℕ} (hk : k ≤ T) :
    traceAt S (fun i => (r : ℂ) / z i) (fun i => c i * z i ^ T) k =
      (r : ℂ)^k * traceAt S z c (T - k) := by
  rw [traceAt, traceAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, ← Nat.sub_add_cancel hk, Nat.add_sub_cancel, pow_add]
  have h := hz i
  field_simp

/-- Bounds on the final |S| readings control every earlier reading.
The price r^k on the left depends on distance to the last reading. -/
theorem backward_power_bound (S : Finset ι) (z c : ι → ℂ)
    {r B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : ∀ i, r ≤ ‖z i‖)
    (T : ℕ) (hT : S.card ≤ T + 1)
    (h : ∀ j < S.card, ‖traceAt S z c (T - j)‖ ≤ B) :
    ∀ k ≤ T, r^k * ‖traceAt S z c (T - k)‖ ≤
      binomialLoss S.card k * B := by
  have hn (i : ι) : z i ≠ 0 := norm_pos_iff.mp (hr.trans_le (hz i))
  let w := fun i => (r : ℂ) / z i
  let d := fun i => c i * z i ^ T
  have hw (i : ι) : ‖w i‖ ≤ 1 := by
    rw [show w i = (r : ℂ) / z i from rfl, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_one (hr.trans_le (hz i))).mpr (hz i)
  have he (k : ℕ) (hk : k ≤ T) :
      ‖traceAt S w d k‖ = r^k * ‖traceAt S z c (T - k)‖ := by
    unfold w d
    rw [trace_reverse S z c hn r hk, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have hf : ∀ j < S.card, ‖traceAt S w d j‖ ≤ B := by
    intro j hj
    rw [he j (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans (h j hj)
  intro k hk
  rw [← he k hk]
  exact power_propagation S w d hw hf k

/-- The measured trace is the retained trace plus its signed residual.
The error is charged only at the detecting index. -/
theorem terminal_readout (S : Finset ι) (z c : ι → ℂ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : ∀ i, r ≤ ‖z i‖)
    {T t : ℕ} (hS : 0 < S.card) (hT : S.card ≤ T + 1) (ht : t ≤ T)
    (Y E : ℕ → ℂ) (he : ∀ j < S.card,
      Y (T-j) = traceAt S z c (T-j) + E (T-j)) :
    ∃ j < S.card, r^(T-t) * ‖traceAt S z c t‖ ≤
      binomialLoss S.card (T-t) * (‖Y (T-j)‖ + ‖E (T-j)‖) := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range S.card)
    (fun a => ‖traceAt S z c (T-a)‖) ⟨0,Finset.mem_range.mpr hS⟩
  have hj' := Finset.mem_range.mp hj
  have h := backward_power_bound S z c hr hr1 hz T hT
    (fun a ha => hmax a (Finset.mem_range.mpr ha)) (T-t) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self ht] at h
  refine ⟨j,hj',h.trans (mul_le_mul_of_nonneg_left ?_ (binomialLoss_nonneg _ _))⟩
  have hh := norm_sub_le (Y (T-j)) (E (T-j))
  rw [he j hj', add_sub_cancel_right] at hh
  rw [he j hj']
  exact hh

/-- The two incident increments recover the absolute size of the center
up to the two bounded neighbors. Both signs of the center are allowed. -/
theorem incident_rise_bound (left center right C : ℝ)
    (hl : left ≤ C) (hr : -C ≤ right) :
    |center| ≤ C + max (center-left) (right-center) := by
  rw [abs_le]
  constructor
  · linarith only [hr, le_max_right (center-left) (right-center)]
  · linarith only [hl, le_max_left (center-left) (right-center)]

/-- Finite error budget for a rotated, damped row of Gaussian readings.
Y is the real center, L and U its neighbors. A small signed remainder
and bounded neighbors imply a large positive incident jump whenever
the left side exceeds the corresponding tolerance on the right. -/
theorem terminal_jump_budget (S : Finset ι) (z c : ι → ℂ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : ∀ i, r ≤ ‖z i‖)
    {T t : ℕ} (hS : 0 < S.card) (hT : S.card ≤ T + 1) (ht : t ≤ T)
    (L Y U w : ℕ → ℝ) (phase E : ℕ → ℂ) (C : ℝ)
    (he : ∀ j < S.card, phase (T-j) * ((w (T-j) * Y (T-j) : ℝ) : ℂ) =
      traceAt S z c (T-j) + E (T-j))
    (hu : ∀ j < S.card, ‖phase (T-j)‖ = 1)
    (hw : ∀ j < S.card, 0 ≤ w (T-j))
    (hn : ∀ j < S.card, L (T-j) ≤ C ∧ -C ≤ U (T-j)) :
    ∃ j < S.card, r^(T-t) * ‖traceAt S z c t‖ ≤ binomialLoss S.card (T-t) *
      (w (T-j) * (C + max (Y (T-j) - L (T-j)) (U (T-j) - Y (T-j))) + ‖E (T-j)‖) := by
  obtain ⟨j,hj,h⟩ := terminal_readout S z c hr hr1 hz hS hT ht
    (fun a => phase a * ((w a * Y a : ℝ) : ℂ)) E he
  rw [norm_mul, hu j hj, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (hw j hj)] at h
  refine ⟨j,hj,h.trans (mul_le_mul_of_nonneg_left ?_ (binomialLoss_nonneg _ _))⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (incident_rise_bound _ _ _ C (hn j hj).1 (hn j hj).2) (hw j hj)) le_rfl

def oddKernel (z : ℂ) : ℂ := z / (1 - z^2)

/-- Exact truncation, including its complex boundary term. -/
theorem oddKernel_truncate (z : ℂ) (hz : ‖z‖ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, z^(2*k+1)) = oddKernel z - (z^2)^N * oddKernel z := by
  have hn : z^2 ≠ 1 := by
    intro he
    have h := pow_lt_one₀ (norm_nonneg z) hz (show 2 ≠ (0:ℕ) by decide)
    rw [← norm_pow, he, norm_one] at h
    exact lt_irrefl _ h
  have he (k : ℕ) : z^(2*k+1) = (z^2)^k * z := by rw [pow_succ, pow_mul]
  simp only [he, ← Finset.sum_mul]
  rw [geom_sum_eq hn]
  unfold oddKernel
  have hd := sub_ne_zero.mpr hn
  have hd' := sub_ne_zero.mpr (Ne.symm hn)
  field_simp
  ring

/-- Only the reciprocal distance to -1 is needed for a lower bound. -/
theorem oddKernel_lower (z : ℂ) (hz : ‖z‖ < 1) :
    -‖1 + z‖⁻¹ ≤ 2 * (oddKernel z).re := by
  have hm : 1-z ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at hz
    exact lt_irrefl _ hz)
  have hp : 1+z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hz
    exact lt_irrefl _ hz
  have he : (2:ℂ) * oddKernel z = (1-z)⁻¹ - (1+z)⁻¹ := by
    unfold oddKernel
    rw [show 1-z^2 = (1-z)*(1+z) by ring]
    field_simp
    ring
  have hpos : 0 ≤ ((1-z)⁻¹).re := by
    rw [Complex.inv_re, Complex.sub_re, Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz.le))
      (Complex.normSq_nonneg _)
  have hu := Complex.re_le_norm ((1+z)⁻¹)
  rw [norm_inv] at hu
  have he' := congrArg Complex.re he
  rw [Complex.sub_re, two_mul, Complex.add_re] at he'
  linarith only [he',hu,hpos]

#print axioms terminal_readout
#print axioms terminal_jump_budget
#print axioms trace_reverse
#print axioms backward_power_bound
#print axioms oddKernel_truncate
#print axioms oddKernel_lower

end RiemannResearch.Analysis.DiskPowerDetection
