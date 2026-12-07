import RiemannResearch.Analysis.ModFourZeroFreeDisk

/-!
# Centered finite alternating heads for the Dirichlet beta function

The weighted midpoint approximation at physical cutoff 2n+1 has explicit
error on every compact subset of the open strip. All coefficients represent
the actual primitive character modulo four.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.ImprimitiveEuler.ModFourTrial
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman

def oddEdge (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 1)

def cellBit (n : ℕ) : ℂ := if n % 2 = 0 then 1 else 0

/-- Each step adds the difference between consecutive odd cutoff powers
weighted by the centered bit. -/
def centeredHead (s : ℂ) : ℕ → ℂ
  | 0 => 1 / 2
  | n + 1 => centeredHead s n + (cellBit n - 1 / 2) *
      (((oddEdge n : ℝ) : ℂ) ^ s - ((oddEdge (n + 1) : ℝ) : ℂ) ^ s)

private theorem edge_pos (n : ℕ) : 0 < oddEdge n := by unfold oddEdge; positivity

private theorem edge_le_one (n : ℕ) : oddEdge n ≤ 1 := by
  unfold oddEdge
  exact (div_le_one (by positivity : 0 < 2 * (n : ℝ) + 1)).mpr
    (by linarith only [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])

private theorem edge_step (n : ℕ) : oddEdge (n + 1) ≤ oddEdge n := by
  unfold oddEdge
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

private theorem actual_bit_on_cell (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (oddEdge (n + 1)) (oddEdge n)) :
    centered chiFour t⁻¹ = cellBit n := by
  have hpos : 0 < t := (edge_pos (n + 1)).trans ht.1
  have ha : (2 * n + 1 : ℕ) ≤ ⌊t⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [← one_div, le_div_iff₀ hpos]
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 1)).mp ht.2
    push_cast
    linarith only [h, mul_comm t (2 * (n : ℝ) + 1)]
  have hb : ⌊t⁻¹⌋₊ < 2 * n + 3 := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [← one_div, div_lt_iff₀ hpos]
    have hl : 1 / (2 * ((n : ℝ) + 1) + 1) < t := by simpa [oddEdge] using ht.1
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1) + 1)).mp hl
    push_cast
    nlinarith only [h]
  by_cases h : n % 2 = 0
  · have z : ⌊t⁻¹⌋₊ % 4 = 1 ∨ ⌊t⁻¹⌋₊ % 4 = 2 := by omega
    simp [centered_four, cellBit, h, z]
  · have z : ¬(⌊t⁻¹⌋₊ % 4 = 1 ∨ ⌊t⁻¹⌋₊ % 4 = 2) := by omega
    simp [centered_four, cellBit, h, z]

/-- A finite recipe with a bound on the *complex* error for any chosen cutoff. -/
theorem centeredHead_error {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (n : ℕ) :
    ‖chiFour.LFunction s - centeredHead s n‖ ≤ ‖s‖ * ((oddEdge n) ^ s.re / (2 * s.re)) := by
  let B := fun t : ℝ => centered chiFour t⁻¹
  let K := fun t : ℝ => (t : ℂ) ^ (s - 1)
  let F := fun t : ℝ => B t * K t
  let R := fun t : ℝ => (B t - 1 / 2) * K t
  have hb (t : ℝ) : B t = 0 ∨ B t = 1 := by
    dsimp only [B]
    rw [centered_four]
    split_ifs <;> simp
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have he : -1 < (s - 1).re := by simp; linarith
  have hK (a b : ℝ) : IntervalIntegrable K volume a b := intervalIntegral.intervalIntegrable_cpow' he
  have hB : Measurable B := (centered_measurable chiFour).comp measurable_inv
  have hF (a b : ℝ) (hle : a ≤ b) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hK a b)).bdd_mul
      (c := 1) hB.aestronglyMeasurable
    exact Eventually.of_forall fun t => by rcases hb t with h | h <;> simp [h]
  have hR (a : ℝ) (hle : 0 ≤ a) : IntervalIntegrable R volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hK 0 a)).bdd_mul
      (c := 1 / 2) (hB.sub measurable_const).aestronglyMeasurable
    exact Eventually.of_forall fun t => by rcases hb t with h | h <;> norm_num [h]
  have primitive (a b : ℝ) : (∫ t in a..b, K t) = ((b : ℂ)^s - (a : ℂ)^s) / s := by
    simp only [K, integral_cpow (Or.inl he), sub_add_cancel]
  have hcell (k : ℕ) : (∫ t in oddEdge (k+1)..oddEdge k, F t) =
      cellBit k * ((((oddEdge k) : ℂ)^s - ((oddEdge (k+1)) : ℂ)^s) / s) := by
    rw [← primitive, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (edge_step k), intervalIntegral.integral_of_le (edge_step k)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [F, B, actual_bit_on_cell k ht])
  have head (k : ℕ) : centeredHead s k = s * (∫ t in oddEdge k..1, F t) + ((oddEdge k : ℝ) : ℂ)^s / 2 := by
    induction k with
    | zero => simp [centeredHead, oddEdge]
    | succ k ih =>
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hF _ _ (edge_step k)) (hF _ _ (edge_le_one k))
      rw [hcell] at hadd
      rw [centeredHead, ih, ← hadd]
      field_simp [hs0] <;> ring
  have hrep : ⇑trial =ᵐ[intervalMeasure] B := by unfold trial; exact MemLp.coeFn_toLp _
  have total : (∫ t in (0 : ℝ)..1, F t) = chiFour.LFunction s / s := by
    rw [← trial_transform hs hs', intervalMellin, intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    simp only [F, K, ht, mul_comm]
  let b := oddEdge n
  have h0 : 0 ≤ b := (edge_pos n).le
  have half : (∫ t in (0 : ℝ)..b, F t) =
      (∫ t in (0 : ℝ)..b, R t) + (1 / 2 : ℂ) * ((b : ℂ)^s / s) := by
    have hstart := primitive 0 b
    rw [Complex.ofReal_zero, Complex.zero_cpow hs0, sub_zero] at hstart
    rw [← hstart, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hR b h0) ((hK 0 b).const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F, R]
    ring
  have split := intervalIntegral.integral_add_adjacent_intervals (hF 0 b h0) (hF b 1 (edge_le_one n))
  rw [half, total] at split
  have diff : chiFour.LFunction s - centeredHead s n = s * ∫ t in (0 : ℝ)..b, R t := by
    rw [head]
    change chiFour.LFunction s - (s * (∫ t in b..1, F t) + (b : ℂ)^s / 2) = _
    calc
      _ = s * (chiFour.LFunction s / s) - (s * (∫ t in b..1, F t) + (b : ℂ)^s / 2) := by field_simp [hs0]
      _ = _ := by rw [← split]; field_simp [hs0] <;> ring
  have major : (∫ t in (0 : ℝ)..b, (1 / 2 : ℝ) * t ^ (s.re - 1)) = b ^ s.re / (2 * s.re) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
    ring
  have bound : ‖∫ t in (0 : ℝ)..b, R t‖ ≤ b ^ s.re / (2 * s.re) := by
    rw [← major]
    apply intervalIntegral.norm_integral_le_of_norm_le h0
    · exact Eventually.of_forall fun t ht => by
        have hv : ‖B t - 1 / 2‖ = 1 / 2 := by rcases hb t with h | h <;> norm_num [h]
        dsimp only [R, K]
        rw [norm_mul, hv, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
        simp
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).const_mul _
  rw [diff, norm_mul]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)

/-- One finite head and its explicit residual can exclude a prescribed point. -/
theorem nonzero_of_centeredHead {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (n : ℕ)
    (h : ‖s‖ * ((oddEdge n) ^ s.re / (2 * s.re)) < ‖centeredHead s n‖) :
    chiFour.LFunction s ≠ 0 := by
  intro hz
  have hb := centeredHead_error hs hs' n
  rw [hz, zero_sub, norm_neg] at hb
  exact h.not_ge hb

/-- Uniform over every bounded subset with real part bounded away from zero. -/
theorem centeredHead_error_uniform {a A : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) (hs' : s.re < 1)
    (hA : ‖s‖ ≤ A) (n : ℕ) :
    ‖chiFour.LFunction s - centeredHead s n‖ ≤ A * (oddEdge n ^ a / (2 * a)) := by
  have hp := ha.trans_le hs
  have hpow := Real.rpow_le_rpow_of_exponent_ge (edge_pos n) (edge_le_one n) hs
  have hrat : oddEdge n ^ s.re / (2 * s.re) ≤ oddEdge n ^ a / (2 * a) := by
    apply div_le_div₀ (Real.rpow_nonneg (edge_pos n).le _) hpow (by positivity) (by linarith)
  exact (centeredHead_error hp hs' n).trans
    (mul_le_mul hA hrat (by positivity [edge_pos n]) ((norm_nonneg _).trans hA))

#print axioms centeredHead_error
#print axioms centeredHead_error_uniform
end RiemannResearch.ImprimitiveEuler.ModFourTrial
