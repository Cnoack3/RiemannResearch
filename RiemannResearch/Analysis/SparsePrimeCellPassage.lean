import RiemannResearch.Analysis.SparsePrimeCellSelection
import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.ReflectedPassageOrigin

/-!
# Passage through four substituted prime cells

The four physical rows numbered zero through three have one new prime each.
The array clock starts at −1, so its central physical cell has array index
`m + m / 2`. The path used for the lower bound spends the whole interval
from 0 to 1 in the row selected by the finite cosine estimate.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualInfinitePrimeTorus

def centralColumn (m : ℕ) : ℕ := m + m / 2

def replacedLog (T : ℝ) (m j r : ℕ) : ℝ :=
  if j < 4 ∧ r = centralColumn m then spikeLog T j else logCell m j r

def reward (v : View) (d γ L : ℝ) : ℝ :=
  v.amplitude (d * L) * (Real.sqrt 2 * Real.cos (γ * L))

def data (v : View) (order : RowOrder) (T d γ : ℝ) {n : ℕ} (m : ℕ)
    (i : Fin n) (r : ℕ) : ℝ :=
  reward v d γ (replacedLog T m (order.index i) r)

def modifiedObservation (K : Set (ℝ × ℝ)) (v : View) (order : RowOrder)
    (T : ℝ) (ρ : ℂ) : C(K, ℝ) :=
  Cells.endpointField K (mesh T) (@data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T))

def rawOrigin (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) : ℝ :=
  passage (Cells.row (mesh T) (@data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T))) 0 1

def excess (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) : ℝ :=
  max 0 ((rows T : ℝ) ^ (1/6 : ℝ) * (rawOrigin v order T ρ - rawOrigin .orbit order T ρ))

theorem excess_eq_field_difference (K : Set (ℝ × ℝ)) (hK : (0,0) ∈ K)
    (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    excess v order T ρ = max 0 (modifiedObservation K v order T ρ ⟨(0,0), hK⟩ -
      modifiedObservation K .orbit order T ρ ⟨(0,0), hK⟩) := by
  simp [excess, modifiedObservation, Cells.endpointField, rawOrigin, left, right, mul_sub]

theorem excess_nonneg (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    0 ≤ excess v order T ρ := le_max_left _ _

theorem excess_zero_on_line (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ)
    (hρ : ρ.re = 1/2) : excess v order T ρ = 0 := by
  have he : @data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T) =
      @data .orbit order T (ρ.re-1/2) ρ.im (rows T) (mesh T) := by
    funext i r
    cases v <;> simp [data, reward, View.amplitude, hρ]
  unfold excess rawOrigin
  rw [he, sub_self, mul_zero, max_self]

private theorem sqrt_two_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩

theorem orbit_reward_abs_le (d γ L : ℝ) : |reward .orbit d γ L| ≤ 2 := by
  rw [reward, View.amplitude, one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)).trans
    sqrt_two_bounds.2

theorem background_reward_abs_le (v : View) (d γ : ℝ) {n m : ℕ} (j : Fin n) {r : ℕ}
    (hr : r < 3*m) (hd : |d| ≤ 1) :
    |reward v d γ (logCell m j r)| ≤ 2 * Real.exp (dimension n m : ℝ) := by
  let L := logCell m j r
  let D := (dimension n m : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg
    (by exact_mod_cast (orderedPrime (j.val * (3*m) + r)).property.one_le)
  have hLD : L ≤ D := logCell_le_dimension j hr
  have ha : |d*L| ≤ D := by
    rw [abs_mul, abs_of_nonneg hL]
    exact (mul_le_mul_of_nonneg_right hd hL).trans (by simpa using hLD)
  have hp := Real.exp_le_exp.mpr ((le_abs_self _).trans ha)
  have hm := Real.exp_le_exp.mpr ((neg_le_abs _).trans ha)
  have hA : |v.amplitude (d*L)| ≤ Real.exp D := by
    cases v with
    | orbit => simpa [View.amplitude] using Real.one_le_exp (show 0 ≤ D from Nat.cast_nonneg _)
    | ingham => simpa [View.amplitude, abs_of_pos (Real.exp_pos _)] using hp
    | pareto =>
      rw [View.amplitude, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      linarith
  have hu : |Real.sqrt 2 * Real.cos (γ*L)| ≤ 2 := by
    simpa [reward, View.amplitude] using orbit_reward_abs_le d γ L
  unfold reward
  rw [abs_mul, mul_comm 2]
  exact mul_le_mul hA hu (abs_nonneg _) (Real.exp_pos D).le

private theorem column_mem {m : ℕ} (hm : 0 < m) : centralColumn m ∈ Finset.range (3*m) := by
  apply Finset.mem_range.mpr
  have h : m / 2 < m := Nat.div_lt_self hm (by decide)
  unfold centralColumn
  omega

private theorem column_full {m : ℕ} (hm : 0 < m) :
    Cells.overlap m (centralColumn m) 1 - Cells.overlap m (centralColumn m) 0 = 1 := by
  have h : m / 2 + 1 ≤ m := Nat.div_lt_self hm (by decide)
  have h' : ((m / 2 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold Cells.overlap centralColumn
  push_cast
  have ha : 1 ≤ (m : ℝ) * (1 + 1) - ((m : ℝ) + ((m / 2 : ℕ) : ℝ)) := by linarith
  have hb : (m : ℝ) * (0 + 1) - ((m : ℝ) + ((m / 2 : ℕ) : ℝ)) ≤ 0 := by linarith
  rw [min_eq_left ha, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    max_eq_left ((min_le_right _ _).trans hb), sub_zero]

private theorem overlap_delta_mem (m r : ℕ) :
    Cells.overlap m r 1 - Cells.overlap m r 0 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply sub_nonneg.mpr
    unfold Cells.overlap
    gcongr <;> norm_num
  · linarith [(Cells.overlap_mem m r 1).2, (Cells.overlap_mem m r 0).1]

private theorem row_delta {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) (i : Fin n) :
    Cells.row m X i 1 - Cells.row m X i 0 =
      (∑ r ∈ Finset.range (3*m), X i r * (Cells.overlap m r 1 - Cells.overlap m r 0)) /
        Real.sqrt m := by
  simpa [Cells.row] using
    (Cells.row_increment_difference m X (fun _ _ => 0) i 0 1)

private theorem path_lower {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ) (i : Fin n)
    (B P : ℝ) (hB : 0 ≤ B) (hP : P ≤ X i (centralColumn m))
    (hc : 0 ≤ X i (centralColumn m))
    (hb : ∀ r < 3*m, r ≠ centralColumn m → |X i r| ≤ B) :
    (P - (3*m : ℕ) * B) / Real.sqrt m ≤ passage (Cells.row m X) 0 1 := by
  classical
  let Δ := fun r => Cells.overlap m r 1 - Cells.overlap m r 0
  have hcΔ : Δ (centralColumn m) = 1 := column_full hm
  have hf : ∀ r ∈ Finset.range (3*m), 0 ≤ X i r * Δ r + B := by
    intro r hr
    by_cases he : r = centralColumn m
    · subst r
      rw [hcΔ, mul_one]
      linarith
    · have h := (abs_le.mp (hb r (Finset.mem_range.mp hr) he)).1
      have hΔ := overlap_delta_mem m r
      have h1 := mul_le_mul_of_nonneg_right h hΔ.1
      have h2 := mul_le_mul_of_nonneg_left hΔ.2 hB
      dsimp only [Δ] at *
      linarith
  have hs := Finset.single_le_sum hf (column_mem hm)
  rw [hcΔ, mul_one, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hrow := row_increment_le_passage (Cells.row m X) (Cells.continuous_row m X) 0 1 i
  rw [row_delta] at hrow
  apply le_trans _ hrow
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  change _ ≤ ∑ r ∈ Finset.range (3*m), X i r * Δ r
  linarith

theorem orbit_passage_upper (order : RowOrder) (T d γ : ℝ) {n m : ℕ} (hn : 0 < n) :
    passage (Cells.row m (@data .orbit order T d γ n m)) 0 1 ≤
      2 * (dimension n m : ℝ) / Real.sqrt m := by
  let X := @data .orbit order T d γ n m
  let O : Fin n → ℕ → ℝ := fun _ _ => 0
  obtain ⟨s, _, hs, _⟩ := exists_max_score hn (Cells.row m O) (Cells.continuous_row m O) 0 1
  have h0 : passage (Cells.row m O) 0 1 = 0 := by rw [hs]; simp [score, Cells.row, O]
  have hb := (abs_le.mp (Cells.passage_cells_bound hn m X O 0 1)).2
  rw [h0, sub_zero] at hb
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i : Fin n, ∑ r ∈ Finset.range (3*m), (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro r hr
      simpa only [X, data, O, sub_zero] using
        orbit_reward_abs_le d γ (replacedLog T m (order.index i) r)
    _ = _ := by simp [dimension]; ring

private theorem marked_reward_lower (v : View) (hv : v ≠ .orbit) (d γ L : ℝ)
    (hcos : (1/32 : ℝ) ≤ Real.cos (γ*L)) :
    Real.exp (d*L)/64 ≤ reward v d γ L := by
  have hA : Real.exp (d*L) / 2 ≤ v.amplitude (d*L) := by
    cases v with
    | orbit => exact (hv rfl).elim
    | ingham => simp only [View.amplitude]; linarith [Real.exp_pos (d*L)]
    | pareto => rw [View.amplitude, Real.cosh_eq]; linarith [Real.exp_pos (-(d*L))]
  have hc : (1/32 : ℝ) ≤ Real.sqrt 2 * Real.cos (γ*L) := by
    calc
      (1/32 : ℝ) = 1*(1/32 : ℝ) := by ring
      _ ≤ _ := mul_le_mul sqrt_two_bounds.1 hcos (by norm_num) (Real.sqrt_nonneg _)
  have h := mul_le_mul hA hc (by norm_num) ((by positivity : 0 ≤ Real.exp (d*L)/2).trans hA)
  unfold reward
  linarith

/-- The other three replacements are in different rows. In the chosen row
every other visited cell has its original prime. -/
theorem favorable_passage_lower (v : View) (hv : v ≠ .orbit) (order : RowOrder) (T d γ : ℝ)
    {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hd : |d| ≤ 1) (j : Fin 4)
    (hcos : (1/32 : ℝ) ≤ Real.cos (γ*spikeLog T j)) :
    (Real.exp (d*spikeLog T j)/64 -
      (3*m : ℕ) * (2*Real.exp (dimension n m : ℝ))) / Real.sqrt m ≤
      passage (Cells.row m (@data v order T d γ n m)) 0 1 := by
  let k : Fin n := ⟨j.val, j.isLt.trans_le hn⟩
  let i := order.index k
  have hki : order.index i = k := by cases order <;> simp [i, RowOrder.index]
  let X := @data v order T d γ n m
  have hcentral : X i (centralColumn m) = reward v d γ (spikeLog T j) := by
    simp [X, data, hki, replacedLog, k, j.isLt]
  have hp := marked_reward_lower v hv d γ (spikeLog T j) hcos
  refine path_lower hm X i _ _ (by positivity) (by rwa [hcentral]) ?_ ?_
  · rw [hcentral]
    exact (by positivity : 0 ≤ Real.exp (d*spikeLog T j) / 64).trans hp
  · intro r hr hrc
    simpa [X, data, hki, replacedLog, hrc] using background_reward_abs_le v d γ k hr hd

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
