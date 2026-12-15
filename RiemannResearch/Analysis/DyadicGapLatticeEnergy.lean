import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.ConsecutivePhaseTaylor
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint integer choices and the signed response of dyadic gap tests

The rounding identity and the signed Taylor expansion are finite.
The growing-block application states its analytic moment input explicitly.
See also DYADIC_GAP_ROUNDING.md for the distinction between one adaptive
character and a predetermined linear combination.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus AriasRodgersHeight MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- The exact quadratic cost of replacing one coordinate by its two
neighboring lattice values. The linear cross term cancels identically. -/
theorem lattice_step_identity (J : ℕ) (z x : ℕ → ℝ) (w t : ℝ) :
    (1 - t) * (∑ j ∈ Finset.range J, (z j + (-t * w) * x j)^2) +
      t * (∑ j ∈ Finset.range J, (z j + ((1 - t) * w) * x j)^2) =
    (∑ j ∈ Finset.range J, (z j)^2) +
      (t * (1 - t) * w^2) * (∑ j ∈ Finset.range J, (x j)^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The algorithm can choose the better of floor and floor plus one at each
step. It outputs a single vector shared by all rows. -/
private theorem choose_lattice_step (J : ℕ) (z x : ℕ → ℝ) {w : ℝ} (hw : 0 < w) (u : ℝ) :
    ∃ k : ℤ, (k = ⌊u / w⌋ ∨ k = ⌊u / w⌋ + 1) ∧
      (∑ j ∈ Finset.range J, (z j + ((k : ℝ) * w - u) * x j)^2) ≤
      (∑ j ∈ Finset.range J, (z j)^2) +
        w^2 / 4 * (∑ j ∈ Finset.range J, (x j)^2) := by
  let t := Int.fract (u / w)
  have ht : 0 ≤ t := Int.fract_nonneg _
  have ht' : t < 1 := Int.fract_lt_one _
  have h₀ : (⌊u / w⌋ : ℝ) * w - u = -t * w := by
    rw [show t = u / w - (⌊u / w⌋ : ℝ) by rfl, neg_mul, sub_mul,
      div_mul_cancel₀ _ hw.ne', neg_sub]
  have h₁ : ((⌊u / w⌋ + 1 : ℤ) : ℝ) * w - u = (1 - t) * w := by
    push_cast
    linarith only [h₀]
  have hq := mul_le_mul_of_nonneg_right
    (show t * (1 - t) * w^2 ≤ w^2 / 4 by nlinarith [sq_nonneg ((t - 1 / 2) * w)])
    (Finset.sum_nonneg (s := Finset.range J) fun j _ => sq_nonneg (x j))
  have h := (lattice_step_identity J z x w t).trans_le (add_le_add le_rfl hq)
  by_cases hle : (∑ j ∈ Finset.range J, (z j + (-t * w) * x j)^2) ≤
      (∑ j ∈ Finset.range J, (z j + ((1 - t) * w) * x j)^2)
  · refine ⟨⌊u / w⌋, Or.inl rfl, ?_⟩
    rw [h₀]
    linarith only [h, mul_le_mul_of_nonneg_left hle ht]
  · refine ⟨⌊u / w⌋ + 1, Or.inr rfl, ?_⟩
    rw [h₁]
    linarith only [h, mul_le_mul_of_nonneg_left (le_of_not_ge hle) (sub_nonneg.mpr ht'.le)]

theorem lattice_rounding_energy (J : ℕ) {d : ℕ} (x : ℕ → Fin d → ℝ)
    {w : ℝ} (hw : 0 < w) (u : Fin d → ℝ) (S : Finset (Fin d)) :
    ∃ k : Fin d → ℤ, (∀ i ∈ S, k i = ⌊u i / w⌋ ∨ k i = ⌊u i / w⌋ + 1) ∧
      (∑ j ∈ Finset.range J, (∑ i ∈ S, ((k i : ℝ) * w - u i) * x j i)^2) ≤
        w^2 / 4 * ∑ i ∈ S, ∑ j ∈ Finset.range J, (x j i)^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨k, hk, he⟩ := ih
    let z := fun j => ∑ l ∈ S, ((k l : ℝ) * w - u l) * x j l
    obtain ⟨b, hb, hc⟩ := choose_lattice_step J z (fun j => x j i) hw (u i)
    refine ⟨Function.update k i b, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simpa using hb
      · rw [Function.update_of_ne (show l ≠ i by rintro rfl; contradiction)]
        exact hk l hl
    · have hid (j : ℕ) :
          (∑ l ∈ insert i S, (((Function.update k i b) l : ℝ) * w - u l) * x j l) =
          z j + ((b : ℝ) * w - u i) * x j i := by
        rw [Finset.sum_insert hi, Function.update_self, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        rw [Function.update_of_ne (show l ≠ i by rintro rfl; contradiction)]
      simp_rw [hid]
      rw [Finset.sum_insert hi, mul_add, add_comm]
      exact hc.trans (add_le_add he le_rfl)

/-- Cauchy–Schwarz on the individual phase discrepancies. -/
theorem edgeFourier_sq_bound {T : ℝ} (hm : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (u v : Fin d → ℝ) :
    ‖edgeFourier T r u - edgeFourier T r v‖ ^ 2 ≤
      (∑ j ∈ Finset.range (count T), (∑ i, (u i - v i) * edgeGap T j (r i)) ^ 2) /
        (count T : ℝ) := by
  let z := fun j => ∑ i, (u i - v i) * edgeGap T j (r i)
  have h : ‖edgeFourier T r u - edgeFourier T r v‖ ≤
      (∑ j ∈ Finset.range (count T), |z j|) / (count T : ℝ) := by
    rw [edgeFourier, edgeFourier, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
      Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (_root_.norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    apply (OrdinateLagPhase.phase_norm_sub_le _ _ _).trans
    simp only [abs_one, one_mul, z, sub_mul, Finset.sum_sub_distrib, le_refl]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (count T)) (fun _ => (1 : ℝ))
    (fun j => |z j|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hc
  have hm' : 0 < (count T : ℝ) := by exact_mod_cast hm
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [div_pow]
  apply (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (count T : ℝ) ^ 2)).trans_eq
  change (count T : ℝ) * (∑ j ∈ Finset.range (count T), z j ^ 2) / (count T : ℝ) ^ 2 =
    (∑ j ∈ Finset.range (count T), z j ^ 2) / (count T : ℝ)
  field_simp

/-- With a joint choice of neighboring lattice points the squared error
is bounded by the sum of the individual second moments. This is one
balanced prime character, with no expectation over the choices left. -/
theorem exists_edgePrimeAverage_sq_le (p : Nat.Primes) {T : ℝ} (hm : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ∃ k : Fin d → ℤ, (∀ i, k i = ⌊unfoldingScale T * ξ i / Real.log (p : ℕ)⌋ ∨
      k i = ⌊unfoldingScale T * ξ i / Real.log (p : ℕ)⌋ + 1) ∧
      ‖edgePrimeAverage p T r k - unfoldedEdgeTest T r ξ‖ ^ 2 ≤
        (Real.log (p : ℕ) ^ 2 / 4 * ∑ i, ∑ j ∈ Finset.range (count T),
          edgeGap T j (r i) ^ 2) / (count T : ℝ) := by
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  obtain ⟨k, hk, he⟩ := lattice_rounding_energy (count T) (fun j i => edgeGap T j (r i))
    hp (fun i => unfoldingScale T * ξ i) Finset.univ
  refine ⟨k, fun i => hk i (Finset.mem_univ i), ?_⟩
  rw [edgePrimeAverage_eq p hm, unfoldedEdgeTest]
  exact (edgeFourier_sq_bound hm r _ _).trans (div_le_div_of_nonneg_right he (Nat.cast_nonneg _))

/-- Moving-dimension transfer from an actual second-moment bound. For zeta
gaps the analytic input is Fujii's estimate recorded in Ivić, arXiv:1610.01317,
(1.2). It is an explicit hypothesis here. -/
theorem joint_rounding_of_gap_moment (p : Nat.Primes) {d : ℝ → ℕ}
    (r : ∀ T, Fin (d T) → ℤ) (ξ : ∀ T, Fin (d T) → ℝ)
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0))
    {C : ℝ} (hg : ∀ᶠ T : ℝ in atTop, ∀ i, (∑ j ∈ Finset.range (count T),
      edgeGap T j (r T i) ^ 2) / (count T : ℝ) ≤ C / (Real.log T) ^ 2) :
    ∃ k : ∀ T, Fin (d T) → ℤ,
      (∀ᶠ T : ℝ in atTop, ∀ i, k T i = ⌊unfoldingScale T * ξ T i / Real.log (p : ℕ)⌋ ∨
        k T i = ⌊unfoldingScale T * ξ T i / Real.log (p : ℕ)⌋ + 1) ∧
      Tendsto (fun T => edgePrimeAverage p T (r T) (k T) -
        unfoldedEdgeTest T (r T) (ξ T)) atTop (𝓝 0) := by
  have hchoose (T : ℝ) : ∃ k : Fin (d T) → ℤ, 0 < count T →
      (∀ i, k i = ⌊unfoldingScale T * ξ T i / Real.log (p : ℕ)⌋ ∨
        k i = ⌊unfoldingScale T * ξ T i / Real.log (p : ℕ)⌋ + 1) ∧
      ‖edgePrimeAverage p T (r T) k - unfoldedEdgeTest T (r T) (ξ T)‖ ^ 2 ≤
        (Real.log (p : ℕ) ^ 2 / 4 * ∑ i, ∑ j ∈ Finset.range (count T),
          edgeGap T j (r T i) ^ 2) / (count T : ℝ) := by
    by_cases hm : 0 < count T
    · obtain ⟨k, hk⟩ := exists_edgePrimeAverage_sq_le p hm (r T) (ξ T)
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => (hm h).elim⟩
  choose k hk using hchoose
  refine ⟨k, (count_atTop.eventually_gt_atTop 0).mono fun T hm => (hk T hm).1, ?_⟩
  let f := fun T => edgePrimeAverage p T (r T) (k T) - unfoldedEdgeTest T (r T) (ξ T)
  have hb := hd.const_mul (Real.log (p : ℕ) ^ 2 / 4 * C)
  rw [mul_zero] at hb
  have hs : Tendsto (fun T => ‖f T‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun T => sq_nonneg _) _ hb
    filter_upwards [hg, count_atTop.eventually_gt_atTop 0] with T hT hm
    apply (hk T hm).2.trans
    rw [mul_div_assoc, Finset.sum_div]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hT i)
    apply (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ Real.log (p : ℕ) ^ 2 / 4)).trans_eq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hh := hs.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hh

open OrdinateLagPhase

/-- Exact signed response in the balanced direction at height normalization.
The linear term consists entirely of the two endpoint strips. -/
theorem edgeFourier_drift_identity {T : ℝ} (hm : 0 < count T) {d : ℕ}
    (r : Fin d → ℤ) (u : Fin d → ℝ) :
    (count T : ℂ) * (edgeFourier T r u - 1) =
      Complex.I * ((∑ i, u i * edgeMass T (r i) : ℝ) : ℂ) +
        ∑ j ∈ Finset.range (count T), phaseLinearDefect (∑ i, u i * edgeGap T j (r i)) := by
  have hm' : (count T : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [edgeFourier, mul_sub, mul_one, mul_div_cancel₀ _ hm', ← edge_cost_identity]
  simp only [phaseLinearDefect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Complex.ofReal_sum]
  ring

/-- The full signed response has a quadratic error. The matrix of cross
moments is kept intact inside the square. -/
theorem edgeFourier_drift_bound {T : ℝ} (hm : 0 < count T) {d : ℕ}
    (r : Fin d → ℤ) (u : Fin d → ℝ) :
    ‖(count T : ℂ) * (edgeFourier T r u - 1) -
      Complex.I * ((∑ i, u i * edgeMass T (r i) : ℝ) : ℂ)‖ ≤
      2 * ∑ j ∈ Finset.range (count T), (∑ i, u i * edgeGap T j (r i)) ^ 2 := by
  rw [edgeFourier_drift_identity hm, add_sub_cancel_left, Finset.mul_sum]
  exact (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_phaseLinearDefect_le _)

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgeFourier_drift_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgeFourier_drift_identity

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgeFourier_drift_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgeFourier_drift_bound

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.exists_edgePrimeAverage_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_edgePrimeAverage_sq_le

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.joint_rounding_of_gap_moment'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rounding_of_gap_moment

end RiemannResearch.Analysis.ActualOrdinatePath
