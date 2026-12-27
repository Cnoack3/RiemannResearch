import Lean.Util.CollectAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import RiemannResearch.Analysis.PrimePhaseDirectedPassage

open scoped BigOperators
open RiemannResearch.Analysis.PrimePhasePassage

namespace RiemannResearch.Analysis.PrimePhaseKMT

/-- A fixed signed selection of three of the four scalar channels. Apply
twice to the same channel arrays to control both marks on one realization. -/
theorem passage_error_of_channel_prefix_error {n : ℕ} (hn : 0 < n)
    (w v : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hv : ∀ i, Continuous (v i)) {a b : ℝ} (hab : a ≤ b)
    (X Y : Fin n → Fin 4 → ℝ → ℝ) (ch : Fin 3 → Fin 4)
    (s : Fin 3 → ℝ) (e : Fin n → Fin 4 → ℝ)
    (hs : ∀ j, |s j| ≤ 1)
    (hrep : ∀ i t, w i t - v i t = ∑ j, s j * (X i (ch j) t - Y i (ch j) t))
    (hprefix : ∀ i c t, t ∈ Set.Icc a b → |X i c t - Y i c t| ≤ e i c) :
    |passage w a b - passage v a b| ≤ 2 * ∑ i, ∑ j, e i (ch j) := by
  apply passage_stability hn w v hw hv hab (fun i => ∑ j, e i (ch j))
  intro i t ht
  rw [hrep]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hs j) (abs_nonneg _)).trans
    (by simpa only [one_mul] using hprefix i (ch j) t ht)

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_channel_prefix_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_error_of_channel_prefix_error

/-- Pass a supplied normalized cell-rescaling error to last passage. The
cell prefix profiles can include the ramps of partially used cells.
The normalization correction comes from Prime Pair Correlation's balanced
grid calculation (notebook kpz-hour-20261223-09). -/
theorem passage_error_of_cell_rescaling {n m : ℕ} (hn : 0 < n)
    (w v : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hv : ∀ i, Continuous (v i)) {a b Δ : ℝ} (hab : a ≤ b)
    (ordinary : Fin n → ℝ → ℝ) (cell : Fin n → Fin m → ℝ → ℝ)
    (rescale : Fin n → Fin m → ℝ)
    (hrep : ∀ i t, w i t - v i t =
      ordinary i t + ∑ j, (rescale i j - 1) * cell i j t)
    (hordinary : ∀ i t, t ∈ Set.Icc a b → |ordinary i t| ≤ 3 * Δ)
    (hcell : ∀ i j t, t ∈ Set.Icc a b → |cell i j t| ≤ 6 * Δ) :
    |passage w a b - passage v a b| ≤
      6 * (n : ℝ) * Δ + 12 * Δ * ∑ i, ∑ j, |rescale i j - 1| := by
  calc
    |passage w a b - passage v a b| ≤
        2 * ∑ i, (3 * Δ + 6 * Δ * ∑ j, |rescale i j - 1|) := by
      apply passage_stability hn w v hw hv hab
      intro i t ht
      rw [hrep i t]
      refine (abs_add_le _ _).trans (add_le_add (hordinary i t ht) ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, mul_comm (6 * Δ)]
      exact mul_le_mul_of_nonneg_left (hcell i j t ht) (abs_nonneg _)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_cell_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_error_of_cell_rescaling

/-- The sharp quadratic variance bound for symmetric two-mark covariance replacement. -/
theorem covariance_eigenDefect_le (r : ℝ) (hl : -1 ≤ r) (hr : r ≤ 1) :
    2 - Real.sqrt (1 + r) - Real.sqrt (1 - r) ≤
      (2 - Real.sqrt 2) * r ^ 2 := by
  let a := Real.sqrt (1 + r)
  let b := Real.sqrt (1 - r)
  let c := Real.sqrt (2 : ℝ)
  let s := a + b
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hc₀ : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hs₀ : 0 ≤ s := add_nonneg ha₀ hb₀
  have ha : a ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hc : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp₀ : 0 ≤ a * b := mul_nonneg ha₀ hb₀
  have hp₁ : a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  have hp₂ : (a * b) ^ 2 = 1 - r ^ 2 := by
    rw [mul_pow, ha, hb]
    ring
  have hs : s ^ 2 = 2 + 2 * (a * b) := by
    calc
      s ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by dsimp only [s]; ring
      _ = _ := by rw [ha, hb]; ring
  have hcs : c ≤ s := by
    by_contra! hslt
    have hpos := mul_pos (sub_pos.mpr hslt) (add_pos_of_pos_of_nonneg hc₀ hs₀)
    nlinarith only [hpos, hs, hc, hp₀]
  have hs₂ : s ≤ 2 := by
    by_contra! hlt
    have hpos := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < s + 2)
    nlinarith only [hpos, hs, hp₁]
  have hstep : (2 - s) * (2 + c) ≤ (2 - s) * (2 + s) :=
    mul_le_mul_of_nonneg_left (show 2 + c ≤ 2 + s by linarith only [hcs]) (sub_nonneg.mpr hs₂)
  have hrest : (2 - s) * (2 + s) ≤ 2 * r ^ 2 := by
    have haux := mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
    nlinarith only [hs, hp₂, haux]
  have hfactor : ((2 - c) * r ^ 2) * (2 + c) = 2 * r ^ 2 := by
    calc
      _ = (4 - c ^ 2) * r ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  have hscaled : (2 - s) * (2 + c) ≤ ((2 - c) * r ^ 2) * (2 + c) := by
    rw [hfactor]
    exact hstep.trans hrest
  have hbound : 2 - s ≤ (2 - c) * r ^ 2 := by
    by_contra! h
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h (by linarith))
  change 2 - a - b ≤ (2 - c) * r ^ 2
  change 2 - (a + b) ≤ (2 - c) * r ^ 2 at hbound
  linarith only [hbound]

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.covariance_eigenDefect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covariance_eigenDefect_le

/-- Weighted per-row uniform errors give a single deterministic passage bound. -/
theorem passage_error_of_weighted_row_prefix {n : ℕ} (hn : 0 < n)
    (w v : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hv : ∀ i, Continuous (v i)) {a b : ℝ} (hab : a ≤ b)
    (weight delta : Fin n → ℝ)
    (hrow : ∀ i t, t ∈ Set.Icc a b →
      |w i t - v i t| ≤ weight i * delta i / 2) :
    |passage w a b - passage v a b| ≤ ∑ i, weight i * delta i := by
  refine (passage_stability hn w v hw hv hab
    (fun i => weight i * delta i / 2) hrow).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_weighted_row_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_error_of_weighted_row_prefix

/-- Scalar factor in the Haar even-power correction budget. -/
theorem prime_even_geometric_budget {X p : ℝ} (hX : 2 ≤ X) (hXp : X ≤ p) :
    p / (p - 1) ^ 2 ≤ 2 / (X - 1) := by
  have hp : 2 ≤ p := hX.trans hXp
  have hp₁ : 0 < p - 1 := by linarith
  have hX₁ : 0 < X - 1 := by linarith
  calc
    p / (p - 1) ^ 2 ≤ 2 / (p - 1) := by
      apply (div_le_div_iff₀ (by positivity : 0 < (p - 1) ^ 2) hp₁).2
      have h := mul_nonneg (show 0 ≤ p - 2 by linarith) hp₁.le
      nlinarith only [h]
    _ ≤ 2 / (X - 1) := (div_le_div_iff₀ hp₁ hX₁).2 (by linarith)

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.prime_even_geometric_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_even_geometric_budget

/- Source: Mixed Research Program, paper-1132. Signed two-mark covariance in one mesh cell. -/
theorem eigen_discrepancy_cross_identity (a b r : ℝ)
    (h : a ^ 2 - b ^ 2 = 2 * r) :
    ((a - 1) ^ 2 - (b - 1) ^ 2) * (a + b) =
      -2 * r * (2 - (a + b)) := by
  calc
    _ = (a ^ 2 - b ^ 2) * (a + b) - 2 * (a ^ 2 - b ^ 2) := by ring
    _ = _ := by rw [h]; ring

theorem eigen_discrepancy_covariance (a b r : ℝ)
    (ha : a^2 = 1+r) (hb : b^2 = 1-r) :
    0 < a+b →
    ((a-1)^2 + (b-1)^2)/2 = 2-(a+b) ∧
    ((a-1)^2 - (b-1)^2)/2 = -(2-(a+b))*r/(a+b) := by
  intro hs
  constructor
  · linarith only [ha, hb]
  · rw [eq_div_iff hs.ne']
    have h := eigen_discrepancy_cross_identity a b r (by linarith)
    linarith only [h]

theorem eigen_discrepancy_overlap (a b r u v : ℝ)
    (ha : a^2 = 1+r) (hb : b^2 = 1-r) (hs : 0 < a+b) :
    ((a-1)^2*(u+v)^2+(b-1)^2*(u-v)^2)/2 =
      (2-(a+b))*(u^2+v^2-2*(r/(a+b))*u*v) := by
  obtain ⟨hd, hc⟩ := eigen_discrepancy_covariance a b r ha hb hs
  calc
    _ = (((a-1)^2 + (b-1)^2)/2)*(u^2+v^2) +
        2*(((a-1)^2 - (b-1)^2)/2)*u*v := by ring
    _ = _ := by rw [hd, hc]; ring

#print axioms eigen_discrepancy_cross_identity
#print axioms eigen_discrepancy_covariance
#print axioms eigen_discrepancy_overlap

run_cmd do
  for decl in [``eigen_discrepancy_cross_identity,
      ``eigen_discrepancy_covariance,
      ``eigen_discrepancy_overlap] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.PrimePhaseKMT
