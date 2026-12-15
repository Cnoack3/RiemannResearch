import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.RH.ParetoWeights
import RiemannResearch.Analysis.PrimePhaseTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive reflected Pareto rows

Source: Christian Noack, user-provided note *What the reflected Landau rows
recover about consecutive zeta gaps*, §§1–3, 15 December 2026. The sites are
zero based, so `1` and `2` stand for 2 and 3. Restrictions do not renormalize
the Pareto measure. We use a supporting quadratic for the chord to avoid
dividing by a possibly zero angular distance.
-/

noncomputable section
open scoped BigOperators ComplexConjugate Topology
open Filter RiemannResearch.Analysis
namespace RiemannResearch.RH.Pareto.ReflectedTransport

def ell (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

theorem ell_nonneg (n : ℕ) : 0 ≤ ell n :=
  Real.log_nonneg (by simp)

def row (z : ℂ) (n : ℕ) : ℂ := rootAmplitude z n * rootPhase z n

def Strip (z : ℂ) : Prop := |z.re - 1 / 2| < 1 / 2

def Central (z : ℂ) : Prop := |z.re - 1 / 2| ≤ 1 / 4

theorem amp_one_le (z : ℂ) (n : ℕ) : 1 ≤ rootAmplitude z n := by
  unfold rootAmplitude
  rw [Real.cosh_eq]
  generalize Real.log _ * _ = x
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

theorem amp_pos (z : ℂ) (n : ℕ) : 0 < rootAmplitude z n := Real.cosh_pos _

theorem norm_row (z : ℂ) (n : ℕ) : ‖row z n‖ = rootAmplitude z n := by
  rw [row, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (amp_pos _ _),
    rootPhase, ZeroOrdinate.phase_norm, mul_one]

theorem amp_le (z : ℂ) (n : ℕ) :
    rootAmplitude z n ≤ ((n : ℝ) + 1) ^ |z.re - 1 / 2| := by
  rw [Real.rpow_def_of_pos (by positivity)]
  change Real.cosh (ell n * (z.re - 1 / 2)) ≤ Real.exp (ell n * _)
  rw [Real.cosh_eq]
  have he : |ell n * (z.re - 1 / 2)| = ell n * |z.re - 1 / 2| := by
    rw [abs_mul, abs_of_nonneg (ell_nonneg n)]
  rw [← he]
  generalize ell n * _ = x
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

/- A restriction of a weighted product, also for a changing set of sites. -/
open scoped Classical in
def mass (E : Set ℕ) (z w : ℂ) (n : ℕ) : ℝ :=
  if n ∈ E then paretoWeight n * rootAmplitude z n * rootAmplitude w n else 0

theorem mass_nonneg (E : Set ℕ) (z w : ℂ) (n : ℕ) : 0 ≤ mass E z w n := by
  unfold mass
  split
  · exact (mul_pos (mul_pos (paretoWeight_pos n) (amp_pos _ _)) (amp_pos _ _)).le
  · exact le_rfl

theorem mass_lower {n : ℕ} {E : Set ℕ} (hn : n ∈ E) (z w : ℂ) :
    paretoWeight n ≤ mass E z w n := by
  rw [mass, if_pos hn]
  calc
    _ ≤ paretoWeight n * rootAmplitude z n :=
      le_mul_of_one_le_right (paretoWeight_pos n).le (amp_one_le _ _)
    _ ≤ _ := le_mul_of_one_le_right
      (mul_pos (paretoWeight_pos n) (amp_pos _ _)).le (amp_one_le _ _)

def moment (E : Set ℕ) (z w : ℂ) (k : ℕ) : ℝ :=
  ∑' n, mass E z w n * ell n ^ k

def major (d : ℝ) (k n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (d - 2) * ell n ^ k

theorem major_summable {d : ℝ} (hd : d < 1) (k : ℕ) : Summable (major d k) := by
  let a : ℝ := (1 - d) / ((k : ℝ) + 1) / 2
  have ha : 0 < a := by unfold a; have := sub_pos.mpr hd; positivity
  have hak : a * ((k : ℝ) + 1) = (1 - d) / 2 := by
    unfold a
    field_simp
  have hp : d - 2 + a * k < -1 := by linarith
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (d - 2 + a * k)) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  apply Summable.of_nonneg_of_le _ _ (hs.div_const (a ^ k))
  · intro n
    have := ell_nonneg n
    unfold major
    positivity
  intro n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := pow_le_pow_left₀ (ell_nonneg n) (Real.log_le_rpow_div hn.le ha) k
  unfold major
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le (d - 2))).trans
  rw [div_pow, ← mul_div_assoc, Real.rpow_add hn, Real.rpow_mul_natCast hn.le]

theorem mass_le_major {E : Set ℕ} {z w : ℂ} {d : ℝ}
    (hd : |z.re - 1 / 2| + |w.re - 1 / 2| ≤ d) (k n : ℕ) :
    mass E z w n * ell n ^ k ≤ major d k n := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hq : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  unfold major
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ell_nonneg n) k)
  unfold mass
  split
  · calc
      _ ≤ 1 / ((n : ℝ) + 1)^2 * ((n : ℝ) + 1) ^ |z.re - 1 / 2| *
          ((n : ℝ) + 1) ^ |w.re - 1 / 2| := by
        have h₁ := amp_pos z n
        have h₂ := amp_pos w n
        have hw : paretoWeight n ≤ 1 / ((n : ℝ) + 1)^2 := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_le_mul (mul_le_mul hw (amp_le z n) h₁.le (by positivity))
          (amp_le w n) h₂.le (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add hp, one_div, inv_mul_eq_div, Real.rpow_sub hp,
          Real.rpow_two]
        gcongr
  · positivity

theorem summable_moment (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) (k : ℕ) :
    Summable (fun n => mass E z w n * ell n ^ k) := by
  unfold Strip at hz hw
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mass_nonneg _ _ _ _) (pow_nonneg (ell_nonneg n) _))
    (mass_le_major le_rfl k) (major_summable (by linarith) k)

theorem summable_mass (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    Summable (mass E z w) := by simpa using summable_moment E hz hw 0

theorem moment_floor {E : Set ℕ} (hE : 1 ∈ E) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    Real.log 2 ^ 2 / 6 ≤ moment E z w 2 := by
  have h := (summable_moment E hz hw 2).le_tsum 1
    (fun n _ => mul_nonneg (mass_nonneg _ _ _ _) (sq_nonneg _))
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass_lower hE z w) (sq_nonneg (ell 1)))
  norm_num [paretoWeight, ell]
  linarith

theorem moment_pos {E : Set ℕ} (hE : 1 ∈ E) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    0 < moment E z w 2 := by
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  exact lt_of_lt_of_le (by positivity) (moment_floor hE hz hw)


theorem phase_difference (z w : ℂ) (n : ℕ) :
    rootPhase w n * conj (rootPhase z n) = ZeroOrdinate.phase (ell n) (w.im - z.im) := by
  unfold rootPhase ZeroOrdinate.phase ell
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  ring

theorem normalized_product (z w : ℂ) (n : ℕ) :
    row w n * conj (row z n) / ((‖row w n‖ : ℂ) * ‖row z n‖) =
      ZeroOrdinate.phase (ell n) (w.im - z.im) := by
  rw [norm_row, norm_row, ← phase_difference, row, row, map_mul, Complex.conj_ofReal]
  have hz : (rootAmplitude z n : ℂ) ≠ 0 := by exact_mod_cast (amp_pos z n).ne'
  have hw : (rootAmplitude w n : ℂ) ≠ 0 := by exact_mod_cast (amp_pos w n).ne'
  field_simp

def chord (h : ℝ) (n : ℕ) : ℝ := 2 * Real.sin (ell n * h / 2)

theorem square_split (z w : ℂ) (n : ℕ) :
    ‖row w n - row z n‖ ^ 2 = (rootAmplitude w n - rootAmplitude z n)^2 +
      rootAmplitude z n * rootAmplitude w n * chord (w.im - z.im) n ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_row, norm_row]
  have he : row w n * conj (row z n) = ((rootAmplitude z n * rootAmplitude w n : ℝ) : ℂ)
      * ZeroOrdinate.phase (ell n) (w.im - z.im) := by
    rw [← phase_difference, row, row, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [he, Complex.re_ofReal_mul, ZeroOrdinate.phase, Complex.exp_ofReal_mul_I_re, chord,
    mul_pow, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

/- Adjacent radial cost, not the two individual projection costs. -/
open scoped Classical in
def radialEdge (E : Set ℕ) (z w : ℂ) (n : ℕ) : ℝ :=
  if n ∈ E then paretoWeight n * (rootAmplitude w n - rootAmplitude z n)^2 else 0

open scoped Classical in
def spatialEdge (E : Set ℕ) (z w : ℂ) (n : ℕ) : ℝ :=
  if n ∈ E then paretoWeight n * ‖row w n - row z n‖^2 else 0

def energy (E : Set ℕ) (z w : ℂ) : ℝ :=
  (∑' n, spatialEdge E z w n) - ∑' n, radialEdge E z w n

def speed (E : Set ℕ) (z w : ℂ) : ℝ := Real.sqrt (energy E z w / moment E z w 2)

def decoded (L : ℝ) (E : Set ℕ) (z w : ℂ) : ℝ := L * speed E z w

theorem radial_summable (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    Summable (radialEdge E z w) := by
  apply Summable.of_nonneg_of_le _ _ ((summable_mass E hz hz).add (summable_mass E hw hw))
  · intro n
    unfold radialEdge
    split
    · exact mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)
    · exact le_rfl
  intro n
  simp only [radialEdge, mass]
  split
  · have := mul_pos (mul_pos (paretoWeight_pos n) (amp_pos z n)) (amp_pos w n)
    linarith
  · simp

theorem chord_summable (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) (h : ℝ) :
    Summable (fun n => mass E z w n * chord h n ^ 2) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mass_nonneg _ _ _ _) (sq_nonneg _)) _
      ((summable_mass E hz hw).mul_right 4)
  intro n
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ _ _)
  unfold chord
  nlinarith [Real.sin_le_one (ell n * h / 2), Real.neg_one_le_sin (ell n * h / 2)]

theorem spatial_eq (E : Set ℕ) (z w : ℂ) :
    spatialEdge E z w = fun n => radialEdge E z w n +
      mass E z w n * chord (w.im - z.im) n ^ 2 := by
  funext n
  simp only [spatialEdge, radialEdge, mass, square_split]
  split <;> ring

theorem spatial_summable (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    Summable (spatialEdge E z w) := by
  rw [spatial_eq]
  exact (radial_summable E hz hw).add (chord_summable E hz hw _)

theorem energy_eq (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    energy E z w = ∑' n, mass E z w n * chord (w.im - z.im) n ^ 2 := by
  rw [energy, spatial_eq, (radial_summable E hz hw).tsum_add (chord_summable E hz hw _),
    add_sub_cancel_left]

theorem energy_nonneg (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    0 ≤ energy E z w := by
  rw [energy_eq E hz hw]
  exact tsum_nonneg fun n => mul_nonneg (mass_nonneg _ _ _ _) (sq_nonneg _)

theorem chord_le (h : ℝ) (n : ℕ) : chord h n ^ 2 ≤ h ^ 2 * ell n ^ 2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_sin_le_abs (x := ell n * h / 2)) 2
  rw [sq_abs, sq_abs] at h₁
  unfold chord
  linarith

theorem energy_le (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    energy E z w ≤ (w.im - z.im)^2 * moment E z w 2 := by
  rw [energy_eq _ hz hw, moment, ← tsum_mul_left]
  apply (chord_summable _ hz hw _).tsum_le_tsum _ ((summable_moment E hz hw 2).mul_left _)
  intro n
  rw [mul_left_comm ((w.im - z.im)^2)]
  exact mul_le_mul_of_nonneg_left (chord_le _ _) (mass_nonneg _ _ _ _)

private theorem prime_zero {h : ℝ} {n : ℕ} (hc : chord h n = 0) :
    PrimePhaseTorus.primePhase (n + 1) h = PrimePhaseTorus.primePhase (n + 1) 0 := by
  have hs : Real.sin (ell n * h / 2) = 0 := by unfold chord at hc; linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  unfold PrimePhaseTorus.primePhase
  rw [mul_zero, AddCircle.coe_zero]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨k, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  unfold ell at hk
  field_simp
  linarith

theorem energy_zero_iff {E : Set ℕ} (h₂ : 1 ∈ E) (h₃ : 2 ∈ E)
    {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    energy E z w = 0 ↔ w.im - z.im = 0 := by
  rw [energy_eq _ hz hw]
  constructor
  · intro he
    have hc (n : ℕ) (hn : n ∈ E) : chord (w.im - z.im) n = 0 := by
      have h := (chord_summable E hz hw (w.im - z.im)).le_tsum n
        (fun i _ => mul_nonneg (mass_nonneg _ _ _ _) (sq_nonneg _))
      rw [he] at h
      have hp := (paretoWeight_pos n).trans_le (mass_lower hn z w)
      exact by_contra fun hne => (not_lt.mpr h) (mul_pos hp (sq_pos_of_ne_zero hne))
    apply PrimePhaseTorus.two_prime_phase_injective Nat.prime_two Nat.prime_three (by decide)
    exact Prod.ext (prime_zero (hc 1 h₂)) (prime_zero (hc 2 h₃))
  · intro he
    simp [he, chord]

theorem decoded_zero_iff {E : Set ℕ} (h₂ : 1 ∈ E) (h₃ : 2 ∈ E)
    {z w : ℂ} (hz : Strip z) (hw : Strip w) {L : ℝ} (hL : 0 < L) :
    decoded L E z w = 0 ↔ w.im - z.im = 0 := by
  have hm := moment_pos h₂ hz hw
  rw [decoded, speed, mul_eq_zero, or_iff_right hL.ne',
    Real.sqrt_eq_zero (div_nonneg (energy_nonneg _ hz hw) hm.le),
    div_eq_zero_iff, or_iff_left hm.ne', energy_zero_iff h₂ h₃ hz hw]

theorem threshold_iff {E : Set ℕ} (h₂ : 1 ∈ E) {z w : ℂ} (hz : Strip z) (hw : Strip w)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) :
    s < decoded L E z w ↔ s ^ 2 / L ^ 2 * moment E z w 2 < energy E z w := by
  rw [decoded, speed, mul_comm, ← div_lt_iff₀ hL, Real.lt_sqrt (div_nonneg hs hL.le),
    div_pow, lt_div_iff₀ (moment_pos h₂ hz hw)]

/-- Square completion against any nonnegative slope. -/
theorem support {h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (n : ℕ) :
    (2 * c * h - c^2) * ell n ^ 2 - (2 * c * h^3 / 24) * ell n ^ 4 ≤ chord h n ^ 2 := by
  have hl := ell_nonneg n
  have hs : ell n * h - (ell n * h)^3 / 24 ≤ chord h n := by
    unfold chord
    linarith [Real.sin_ge_sub_cube (show 0 ≤ ell n * h / 2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * c * ell n by positivity),
    sq_nonneg (chord h n - c * ell n)]

theorem support_energy (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w)
    (hh : 0 ≤ w.im - z.im) {c : ℝ} (hc : 0 ≤ c) :
    (2 * c * (w.im - z.im) - c^2) * moment E z w 2 -
      (2 * c * (w.im - z.im)^3 / 24) * moment E z w 4 ≤ energy E z w := by
  have h₂ := (summable_moment E hz hw 2).mul_left (2 * c * (w.im - z.im) - c^2)
  have h₄ := (summable_moment E hz hw 4).mul_left (2 * c * (w.im - z.im)^3 / 24)
  rw [energy_eq E hz hw, moment, moment, ← tsum_mul_left, ← tsum_mul_left, ← h₂.tsum_sub h₄]
  apply (h₂.sub h₄).tsum_le_tsum _ (chord_summable _ hz hw _)
  intro n

  rw [mul_left_comm _ (mass E z w n), mul_left_comm (2 * c * _ ^ 3 / 24) (mass E z w n),
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left (support hh hc n) (mass_nonneg _ _ _ _)

theorem speed_lower {E : Set ℕ} (h₂ : 1 ∈ E) {z w : ℂ} (hz : Strip z) (hw : Strip w)
    (hh : 0 ≤ w.im - z.im) :
    w.im - z.im - (w.im - z.im)^3 * moment E z w 4 / (24 * moment E z w 2) ≤
      speed E z w := by
  let h := w.im - z.im
  let c := h - h^3 * moment E z w 4 / (24 * moment E z w 2)
  have hm := moment_pos h₂ hz hw
  change c ≤ Real.sqrt _
  rcases le_total c 0 with hc | hc
  · exact hc.trans (Real.sqrt_nonneg _)
  have he : c * moment E z w 2 = h * moment E z w 2 - h^3 * moment E z w 4 / 24 := by
    unfold c
    field_simp
  apply (Real.le_sqrt hc (div_nonneg (energy_nonneg E hz hw) hm.le)).mpr
  rw [le_div_iff₀ hm]
  apply le_trans _ (support_energy E hz hw hh hc)
  change c ^ 2 * _ ≤ (2 * c * h - c^2) * _ - (2 * c * h^3 / 24) * _
  linarith only [congrArg (fun x : ℝ => 2 * c * x) he]

theorem decoded_bounds {E : Set ℕ} (h₂ : 1 ∈ E) {z w : ℂ} (hz : Strip z) (hw : Strip w)
    (hh : 0 ≤ w.im - z.im) {L : ℝ} (hL : 0 < L) :
    0 ≤ decoded L E z w ∧ decoded L E z w ≤ L * (w.im - z.im) ∧
    L * (w.im - z.im) - decoded L E z w ≤
      moment E z w 4 / (24 * moment E z w 2) * (L * (w.im - z.im))^3 / L^2 := by
  have hm := moment_pos h₂ hz hw
  refine ⟨mul_nonneg hL.le (Real.sqrt_nonneg _), mul_le_mul_of_nonneg_left ?_ hL.le, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨hh, (div_le_iff₀ hm).mpr (energy_le E hz hw)⟩
  · have h := mul_le_mul_of_nonneg_left (speed_lower h₂ hz hw hh) hL.le
    rw [mul_sub] at h
    apply (sub_le_comm.mp h).trans_eq
    field_simp

theorem two_sites_ratio {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    moment {1, 2} z w 4 ≤ Real.log 3 ^ 2 * moment {1, 2} z w 2 := by
  rw [moment, moment, ← tsum_mul_left]
  apply (summable_moment _ hz hw 4).tsum_le_tsum _ ((summable_moment _ hz hw 2).mul_left _)
  intro n
  by_cases hn : n ∈ ({1, 2} : Set ℕ)
  · have hl : ell n ≤ Real.log 3 := by
      apply Real.log_le_log (by positivity)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl <;> norm_num
    have h := pow_le_pow_left₀ (ell_nonneg n) hl 2

    rw [show ell n ^ 4 = ell n ^ 2 * ell n ^ 2 by ring,
      ← mul_assoc, mul_comm (Real.log 3 ^ 2)]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (mass_nonneg _ _ _ _) (sq_nonneg _))
  · simp [mass, hn]

def centralBound : ℝ := ∑' n, major (1 / 2) 4 n

theorem central_fourth (E : Set ℕ) {z w : ℂ} (hz : Central z) (hw : Central w) :
    moment E z w 4 ≤ centralBound := by
  unfold Central at hz hw
  have h : |z.re - 1 / 2| + |w.re - 1 / 2| ≤ 1 / 2 := by linarith
  exact (summable_moment E (z := z) (w := w) (by unfold Strip; linarith)
    (by unfold Strip; linarith) 4).tsum_le_tsum
      (mass_le_major h 4) (major_summable (by norm_num) 4)

end RiemannResearch.RH.Pareto.ReflectedTransport
