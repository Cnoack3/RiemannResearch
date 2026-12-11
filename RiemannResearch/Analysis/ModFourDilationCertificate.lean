import RiemannResearch.Analysis.ModFourMellinTrial
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Finite certificates from dilations of the primitive character modulo four

Each row is the actual centered character sum at a reciprocal integer dilation.
The first cells are integrated with their exact lengths. The remainder is the
integral on the smaller reciprocal interval. Integer upper sums certify its
combination with the measured cells without floating-point arithmetic.

For the Hilbert-space zero-exclusion method see Delaunay, Fricain, Mosaki and
Robert, *Zero free regions for Dirichlet series*, Trans. Amer. Math. Soc.
365 (2013), 3227–3253. The finite witnesses below use the modulo-four row.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace RiemannResearch.ImprimitiveEuler.ModFourDilation
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman
open RiemannResearch.RH.Burnol.Volterra.NymanRange RiemannResearch.WeightedMellin
open ModFourTrial (chiFour centered_four)

/-- Value of the centered summatory function on the physical cell at n. -/
def bit (n : ℕ) : ℤ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

def rowFunction (d : ℕ) (t : ℝ) : ℂ := centered chiFour (t⁻¹ / (d : ℝ))

theorem rowFunction_eq (d : ℕ) (t : ℝ) :
    rowFunction d t = ((bit (⌊t⁻¹⌋₊ / d) : ℤ) : ℂ) := by
  rw [rowFunction, centered_four, Nat.floor_div_natCast]
  by_cases h : ⌊t⁻¹⌋₊ / d % 4 = 1 ∨ ⌊t⁻¹⌋₊ / d % 4 = 2 <;> simp [bit, h]

private theorem row_mem (d : ℕ) : MemLp (rowFunction d) 2 intervalMeasure := by
  have hm : Measurable (rowFunction d) :=
    (centered_measurable chiFour).comp (measurable_inv.div_const _)
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro t
  rw [rowFunction_eq]
  unfold bit
  split_ifs <;> norm_num

def dilationRow (d : ℕ) : Hilbert := (row_mem d).toLp _

theorem dilationRow_transform {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 0 < s.re)
    (hs' : s.re < 1) :
    intervalMellin (dilationRow d) s = (d : ℂ) ^ (-s) * (chiFour.LFunction s / s) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let f := fun x : ℝ => centered chiFour (x / (d : ℝ))
  have he := CharacterTrial.interval_as_mellin (dilationRow d) (row_mem d).coeFn_toLp s
  have hI : mellin ((Ioc (0 : ℝ) 1).indicator (rowFunction d)) s =
      mellin (fun t => f t⁻¹) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t : ℂ) ^ (s - 1) • (Ioc (0 : ℝ) 1).indicator (rowFunction d) t =
      (t : ℂ) ^ (s - 1) • f t⁻¹
    by_cases h : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h⟩)]
      rfl
    · have low : t⁻¹ / (d : ℝ) < 1 := by
        apply (div_lt_one hd').mpr
        rw [← one_div]
        exact ((div_lt_one ht).mpr (lt_of_not_ge h)).trans_le hd1
      have hz : ⌊t⁻¹ / (d : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr low
      rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun hh => h hh.2)]
      simp only [f, centered_four, hz]
      norm_num
  rw [he, hI, mellin_comp_inv]
  change mellin (fun x : ℝ => centered chiFour (x / (d : ℝ))) (-s) = _
  rw [dilation_mellin _ hd', (centered_hasMellin_LFunction chiFour hs (Or.inr hs')).2]
  simp

/-- Integer numerator of the trial on a physical unit cell. -/
def cellValue : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | p :: w, n => p.2 * bit (n / p.1) + cellValue w n

private def numerator : List (ℕ × ℤ) → Hilbert
  | [] => 0
  | p :: w => (p.2 : ℂ) • dilationRow p.1 + numerator w

def trial (w : List (ℕ × ℤ)) (D : ℕ) : Hilbert := ((D : ℂ)⁻¹) • numerator w

private theorem numerator_rep (w : List (ℕ × ℤ)) :
    ⇑(numerator w) =ᵐ[intervalMeasure] fun t : ℝ => (cellValue w ⌊t⁻¹⌋₊ : ℂ) := by
  induction w with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht
    simpa [numerator, cellValue] using ht
  | cons p w ih =>
    filter_upwards [Lp.coeFn_add ((p.2 : ℂ) • dilationRow p.1) (numerator w),
      Lp.coeFn_smul (p.2 : ℂ) (dilationRow p.1), (row_mem p.1).coeFn_toLp, ih]
      with t ha hs hr hw
    change (((p.2 : ℂ) • dilationRow p.1 + numerator w : Hilbert) t) = _
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hw]
    change (p.2 : ℂ) * dilationRow p.1 t + _ = _
    rw [show dilationRow p.1 t = rowFunction p.1 t from hr, rowFunction_eq]
    simp only [cellValue, Int.cast_add, Int.cast_mul]

private theorem trial_rep (w : List (ℕ × ℤ)) (D : ℕ) :
    ⇑(trial w D) =ᵐ[intervalMeasure] fun t : ℝ => (cellValue w ⌊t⁻¹⌋₊ : ℂ) / D := by
  filter_upwards [Lp.coeFn_smul (D : ℂ)⁻¹ (numerator w), numerator_rep w] with t hs hv
  simp only [trial, hs, Pi.smul_apply, smul_eq_mul, hv, div_eq_mul_inv, mul_comm]

theorem trial_mellin_zero (w : List (ℕ × ℤ)) (D : ℕ) (hw : ∀ p ∈ w, 0 < p.1)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) (hz : chiFour.LFunction s = 0) :
    intervalMellin (trial w D) s = 0 := by
  have hnum : inner ℂ (evaluationKernel s hs) (numerator w) = 0 := by
    induction w with
    | nil => simp [numerator]
    | cons p w ih =>
      have hrow : inner ℂ (evaluationKernel s hs) (dilationRow p.1) = 0 := by
        rw [← intervalMellin_eq_inner _ hs, dilationRow_transform
          (hw p (List.mem_cons_self)) (by linarith : 0 < s.re) hs', hz, zero_div, mul_zero]
      simp [numerator, inner_add_right, inner_smul_right, hrow,
        ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]
  simp [trial, intervalMellin_eq_inner _ hs, inner_smul_right, hnum]

theorem trial_zero_floor (w : List (ℕ × ℤ)) (D : ℕ) (hw : ∀ p ∈ w, 0 < p.1)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) (hz : chiFour.LFunction s = 0) :
    (2 * s.re - 1) / ‖s‖ ^ 2 ≤ ‖unitVector - trial w D‖ ^ 2 :=
  CharacterTrial.zero_evaluation_error_lower _ hs (trial_mellin_zero w D hw hs hs' hz)

/-- Bounds on the signed integer numerator over all choices of row bits. -/
def lowerTotal : List (ℕ × ℤ) → ℤ
  | [] => 0
  | p :: w => min p.2 0 + lowerTotal w

def upperTotal : List (ℕ × ℤ) → ℤ
  | [] => 0
  | p :: w => max p.2 0 + upperTotal w

private theorem cellValue_bounds (w : List (ℕ × ℤ)) (n : ℕ) :
    lowerTotal w ≤ cellValue w n ∧ cellValue w n ≤ upperTotal w := by
  induction w with
  | nil => simp [lowerTotal, upperTotal, cellValue]
  | cons p w ih =>
    rw [lowerTotal, upperTotal, cellValue]
    by_cases hb : n / p.1 % 4 = 1 ∨ n / p.1 % 4 = 2
    · simp only [bit, if_pos hb, mul_one]
      exact ⟨add_le_add (min_le_left _ _) ih.1, add_le_add (le_max_left _ _) ih.2⟩
    · simp only [bit, if_neg hb, mul_zero]
      exact ⟨add_le_add (min_le_right _ _) ih.1, add_le_add (le_max_right _ _) ih.2⟩

def amplitude (w : List (ℕ × ℤ)) (D : ℕ) : ℤ :=
  max ((D : ℤ) - lowerTotal w) (upperTotal w - D)

def cellLoss (w : List (ℕ × ℤ)) (D n : ℕ) : ℝ :=
  ((((D : ℤ) - cellValue w n : ℤ) : ℝ) / D) ^ 2

private theorem cellLoss_le (w : List (ℕ × ℤ)) (D n : ℕ) :
    cellLoss w D n ≤ ((amplitude w D : ℝ) / D) ^ 2 := by
  obtain ⟨hl, hu⟩ := cellValue_bounds w n
  have hab : |(D : ℤ) - cellValue w n| ≤ amplitude w D := by
    apply abs_le.mpr
    constructor
    · have h := le_max_right ((D : ℤ) - lowerTotal w) (upperTotal w - D)
      unfold amplitude
      omega
    · exact (sub_le_sub_left hl _).trans (le_max_left _ _)
  have hr : |(((D : ℤ) - cellValue w n : ℤ) : ℝ)| ≤ (amplitude w D : ℝ) := by exact_mod_cast hab
  rw [cellLoss, div_pow, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2

private def loss (w : List (ℕ × ℤ)) (D : ℕ) (t : ℝ) := cellLoss w D ⌊t⁻¹⌋₊

private theorem loss_integrable (w : List (ℕ × ℤ)) (D : ℕ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (loss w D) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (loss w D) :=
    (measurable_of_countable (cellLoss w D)).comp (by fun_prop : Measurable fun t : ℝ => ⌊t⁻¹⌋₊)
  apply (integrableOn_const (C := ((amplitude w D : ℝ) / D) ^ 2)
    (by simp : volume (Ioc a b) ≠ ⊤)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact cellLoss_le _ _ _

private theorem energy_integral (w : List (ℕ × ℤ)) {D : ℕ} (hD : 0 < D) :
    ‖unitVector - trial w D‖ ^ 2 = ∫ t in (0 : ℝ)..1, loss w D t := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub unitVector (trial w D), unitVector_ae, trial_rep w D]
    with t ht hu he
  rw [ht, Pi.sub_apply, hu, he]
  have hdc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hv : (1 : ℂ) - (cellValue w ⌊t⁻¹⌋₊ : ℂ) / D =
      ((((D : ℤ) - cellValue w ⌊t⁻¹⌋₊ : ℤ) : ℝ) / D : ℝ) := by
    push_cast
    field_simp [hdc]
  rw [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

private def edge (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem edge_antitone (j : ℕ) : edge (j + 1) ≤ edge j := by
  unfold edge
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  linarith

private theorem index_on_cell (j : ℕ) {t : ℝ} (ht : t ∈ Ioc (edge (j + 1)) (edge j)) :
    ⌊t⁻¹⌋₊ = j + 1 := by
  have hl : 1 / ((j : ℝ) + 2) < t := by
    simpa [edge, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using ht.1
  have hu : t ≤ 1 / ((j : ℝ) + 1) := ht.2
  have hp : 0 < t := (show 0 < 1 / ((j : ℝ) + 2) by positivity).trans hl
  have h₁ := (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hu
  have h₂ := (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mp hl
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (inv_nonneg.mpr hp.le)).mpr
    rw [← one_div]
    apply (div_lt_iff₀ hp).mpr
    push_cast
    linarith only [h₂, mul_comm t ((j : ℝ) + 2)]
  · apply Nat.le_floor
    rw [← one_div]
    apply (le_div_iff₀ hp).mpr
    push_cast
    linarith only [h₁, mul_comm t ((j : ℝ) + 1)]

/-- Exact weighted contribution on the reciprocal cell with physical left endpoint j+1. -/
def cellTerm (w : List (ℕ × ℤ)) (D j : ℕ) : ℝ :=
  cellLoss w D (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))

private theorem cell_integral (w : List (ℕ × ℤ)) (D j : ℕ) :
    (∫ t in edge (j + 1)..edge j, loss w D t) = cellTerm w D j := by
  rw [intervalIntegral.integral_of_le (edge_antitone j)]
  have he (t : ℝ) (ht : t ∈ Ioc (edge (j + 1)) (edge j)) :
      loss w D t = cellLoss w D (j + 1) := by rw [loss, index_on_cell j ht]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
    Real.volume_real_Ioc_of_le (edge_antitone j), smul_eq_mul]
  unfold edge cellTerm
  push_cast
  field_simp
  ring

/-- Every omitted cell is retained in the smaller interval integral. -/
theorem trial_error_split (w : List (ℕ × ℤ)) {D : ℕ} (hD : 0 < D) (K : ℕ) :
    ‖unitVector - trial w D‖ ^ 2 =
      (∑ j ∈ Finset.range K, cellTerm w D j) +
        ∫ t in (0 : ℝ)..(1 / ((K : ℝ) + 1)), cellLoss w D ⌊t⁻¹⌋₊ := by
  change _ = (∑ j ∈ Finset.range K, cellTerm w D j) + ∫ t in (0 : ℝ)..edge K, loss w D t
  induction K with
  | zero => simpa [edge] using energy_integral w hD
  | succ k ih =>
    have ha : 0 ≤ edge (k + 1) := by unfold edge; positivity
    have hr := intervalIntegral.integral_add_adjacent_intervals (loss_integrable w D ha)
      (loss_integrable w D (edge_antitone k))
    rw [ih, ← hr, cell_integral, Finset.sum_range_succ]
    ring

/-- An integer upper sum on a lattice of 1/P. Rounding is upward on each cell. -/
def upperUnits (w : List (ℕ × ℤ)) (D P j : ℕ) : ℕ :=
  P * ((D : ℤ) - cellValue w (j + 1)).natAbs ^ 2 / (D ^ 2 * (j + 1) * (j + 2)) + 1

private theorem natAbs_sq_cast (z : ℤ) : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
  cases z <;> simp [Int.natAbs] <;> ring

private theorem cellTerm_le_units (w : List (ℕ × ℤ)) {D P : ℕ} (hD : 0 < D) (hP : 0 < P)
    (j : ℕ) : cellTerm w D j ≤ (upperUnits w D P j : ℝ) / P := by
  let a := P * ((D : ℤ) - cellValue w (j + 1)).natAbs ^ 2
  let b := D ^ 2 * (j + 1) * (j + 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have h : a ≤ (a / b + 1) * b := ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)).le
  have hc : (P : ℝ) * (((D : ℤ) - cellValue w (j + 1)).natAbs : ℝ) ^ 2 ≤
      (upperUnits w D P j : ℝ) * ((D : ℝ) ^ 2 * (j + 1) * (j + 2)) := by
    exact_mod_cast h
  rw [natAbs_sq_cast] at hc
  rw [cellTerm, cellLoss, div_pow]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hP)).mpr
  field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast hD.ne']
  nlinarith only [hc]

/-- Sum the certified integers by recursion, with an independently selectable starting cell. -/
def headUnits (w : List (ℕ × ℤ)) (D P start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => headUnits w D P start k + upperUnits w D P (start + k)

theorem headUnits_add (w : List (ℕ × ℤ)) (D P start m n : ℕ) :
    headUnits w D P start (m + n) =
      headUnits w D P start m + headUnits w D P (start + m) n := by
  induction n with
  | zero => simp [headUnits]
  | succ k ih =>
    change headUnits w D P start (m + k) + upperUnits w D P (start + (m + k)) =
      headUnits w D P start m + (headUnits w D P (start + m) k + upperUnits w D P ((start + m) + k))
    rw [ih]
    simp only [Nat.add_assoc]

/-- Full Hilbert error bounded by a finite exact integer certificate and an explicit tail. -/
theorem trial_error_le_units (w : List (ℕ × ℤ)) {D P : ℕ} (hD : 0 < D) (hP : 0 < P)
    (K : ℕ) : ‖unitVector - trial w D‖ ^ 2 ≤
      (headUnits w D P 0 K : ℝ) / P + ((amplitude w D : ℝ) / D) ^ 2 / ((K : ℝ) + 1) := by
  have hsum (k : ℕ) : (∑ j ∈ Finset.range k, cellTerm w D j) ≤
      (headUnits w D P 0 k : ℝ) / P := by
    induction k with
    | zero => simp [headUnits]
    | succ k ih =>
      rw [Finset.sum_range_succ, headUnits, Nat.zero_add, Nat.cast_add, add_div]
      exact add_le_add ih (cellTerm_le_units w hD hP k)
  have h0 : 0 ≤ edge K := by unfold edge; positivity
  have ht := intervalIntegral.integral_mono_on h0 (loss_integrable w D h0)
    (intervalIntegrable_const (c := ((amplitude w D : ℝ) / D)^2))
    (fun t _ => cellLoss_le w D ⌊t⁻¹⌋₊)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht
  rw [trial_error_split w hD K]
  apply add_le_add (hsum K)
  simpa only [edge, loss, div_eq_mul_inv, one_mul, mul_one, mul_comm] using ht

end RiemannResearch.ImprimitiveEuler.ModFourDilation
