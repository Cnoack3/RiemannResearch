import RiemannResearch.Analysis.PrimeHaarPrefix
import RiemannResearch.Analysis.PrimeHaarEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared coefficients of a weighted discrete Haar prefix

At b blocks let the real synthesis amplitude w b include the common grid
normalization. The constant mode has amplitude w 1 as well. We evaluate
each wavelet on the actual prefix, retaining both ends of every block.
For interval cancellation compare Xiao, Wang and Gehrke, arXiv:0909.5530,
Appendix B. Here the cost is deterministic, before any moment comparison.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.PrimeHaarCoefficients
open PrimeHaarPrefix PrimeHaarEnergy

/-- Prefix response when only coordinate j at this level is active. -/
def response (w : ℕ → ℝ) (b h k j : ℕ) : ℝ :=
  ∑ i ∈ range k, level b h (fun l => if l = j then w b else 0) i

theorem response_eq (w : ℕ → ℝ) (b h k j : ℕ) (hj : j < b) :
    response w b h k j =
      w b / Real.sqrt (2 * (h : ℝ)) * tent (j * (h + h)) h k := by
  rw [response, level_prefix, sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro l _ hl
    simp [hl]

/-- Each refinement doubles the number of blocks and halves their width. -/
def details (w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, b, k =>
    (∑ j ∈ range b, (response w b (2^n) k j)^2) + details w n (b + b) k

def energy (w : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (∑ _i ∈ range k, w 1 / Real.sqrt ((2 : ℝ)^n))^2 + details w n 1 k

private def posn (a L k : ℕ) : ℝ :=
  (min (k - a) (a + L - k) : ℕ) / (L : ℝ)

private theorem ratio (L d : ℕ) (hp : 0 < L) (hd : d ≤ L) :
    ((min d (L - d) : ℕ) : ℝ) / L = min ((d : ℝ) / L) (1 - (d : ℝ) / L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hp
  have he : 1 - (d : ℝ) / L = ((L - d : ℕ) : ℝ) / L := by
    rw [Nat.cast_sub hd]
    field_simp
  rw [he]
  rcases le_total d (L - d) with e | e
  · rw [min_eq_left e, min_eq_left (div_le_div_of_nonneg_right
      (show (d : ℝ) ≤ ((L - d : ℕ) : ℝ) by exact_mod_cast e) hL.le)]
  · rw [min_eq_right e, min_eq_right (div_le_div_of_nonneg_right
      (show ((L - d : ℕ) : ℝ) ≤ d by exact_mod_cast e) hL.le)]

private theorem halve (a h k : ℕ) (hp : 0 < h) (lo : a ≤ k) (hi : k ≤ a + (h + h)) :
    step (posn a (h + h) k) =
      if k ≤ a + h then posn a h k else posn (a + h) h k := by
  let d := min (k - a) (a + (h + h) - k)
  have hd : d ≤ h := by unfold d; omega
  have he : 2 * posn a (h + h) k = (d : ℝ) / h := by
    change 2 * ((d : ℝ) / ((h + h : ℕ) : ℝ)) = _
    rw [Nat.cast_add, ← two_mul]
    field_simp
  rw [step, he, ← ratio h d hp hd]
  split <;> unfold posn <;> congr 2 <;> unfold d <;> omega

private theorem outside (a h k j : ℕ) (ha : a = j * (h + h))
    (lo : a ≤ k) (hi : k ≤ a + (h + h)) (l : ℕ) (hne : l ≠ j) :
    tent (l * (h + h)) h k = 0 := by
  unfold tent
  rcases lt_or_gt_of_ne hne with e | e
  · have hm := Nat.mul_le_mul_right (h + h) (show l + 1 ≤ j from e)
    rw [Nat.succ_mul] at hm
    omega
  · have hm := Nat.mul_le_mul_right (h + h) (show j + 1 ≤ l from e)
    rw [Nat.succ_mul] at hm
    omega

private theorem singleLevel (w : ℕ → ℝ) (K : ℝ) (b h k j : ℕ)
    (hw : (w b)^2 = K * b) (hp : 0 < h) (hj : j < b)
    (lo : j * (h + h) ≤ k) (hi : k ≤ j * (h + h) + (h + h)) :
    (∑ l ∈ range b, (response w b h k l)^2) =
      K * b * ((h + h : ℕ) : ℝ) * (posn (j * (h + h)) (h + h) k)^2 := by
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [response_eq w b h k j hj, mul_pow, div_pow, hw, Real.sq_sqrt (by positivity)]
    have e : posn (j * (h + h)) (h + h) k =
        (tent (j * (h + h)) h k : ℝ) / ((h + h : ℕ) : ℝ) := by
      unfold posn tent
      rw [add_assoc (j * (h + h)) h h]
    rw [e, Nat.cast_add, ← two_mul]
    field_simp
    ring
  · intro l hl hne
    rw [response_eq w b h k l (mem_range.mp hl), outside _ h k j rfl lo hi l hne]
    simp

private theorem details_eq (w : ℕ → ℝ) (K : ℝ) (hw : ∀ b : ℕ, 0 < b → (w b)^2 = K * b)
    (n b k j : ℕ) (hj : j < b) (lo : j * 2^n ≤ k) (hi : k ≤ j * 2^n + 2^n) :
    details w n b k = K * b * (2 : ℝ)^n * wave n (posn (j * 2^n) (2^n) k) := by
  induction n generalizing b j with
  | zero => simp [details, wave]
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := by positivity
    have he : (2 : ℕ)^(n + 1) = 2^n + 2^n := by rw [pow_succ, mul_two]
    rw [he] at lo hi
    have child : ∃ l < b + b, l * 2^n ≤ k ∧ k ≤ l * 2^n + 2^n ∧
        posn (l * 2^n) (2^n) k = step (posn (j * (2^n + 2^n)) (2^n + 2^n) k) := by
      rw [halve _ _ _ hp lo hi]
      split
      · refine ⟨j + j, by omega, ?_⟩
        rw [add_mul, ← mul_add]
        exact ⟨lo, by omega, rfl⟩
      · refine ⟨j + j + 1, by omega, ?_⟩
        rw [add_mul, one_mul, add_mul, ← mul_add]
        exact ⟨by omega, by omega, rfl⟩
    obtain ⟨l,hl,ll,lu,eq⟩ := child
    rw [details, singleLevel w K b _ k j (hw b (by omega)) hp hj lo hi,
      ih (b + b) l hl ll lu, eq, he, wave]
    push_cast
    ring

/-- The full weighted coefficient norm, including the constant response. -/
theorem energy_eq (w : ℕ → ℝ) (K : ℝ) (hw : ∀ b : ℕ, 0 < b → (w b)^2 = K * b)
    (n k : ℕ) (hk : k ≤ 2^n) :
    energy w n k = K * (2 : ℝ)^n * cost n (k / (2 : ℝ)^n) := by
  have ht : posn (0 * 2^n) (2^n) k = min (k / (2 : ℝ)^n) (1 - k / (2 : ℝ)^n) := by
    unfold posn
    rw [zero_mul, zero_add, Nat.sub_zero, ratio _ _ (by positivity) hk]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [energy, details_eq w K hw n 1 k 0 (by decide) (by simp) (by simpa using hk),
    ht, cost, mul_add, sum_const, card_range, nsmul_eq_mul, mul_pow, div_pow,
    Real.sq_sqrt (by positivity), hw 1 (by decide), Nat.cast_one]
  simp only [mul_one]
  congr 1
  field_simp

/-- The sharp scalar upper bound now applies directly to the prefix responses. -/
theorem energy_le (w : ℕ → ℝ) (K : ℝ) (hw : ∀ b : ℕ, 0 < b → (w b)^2 = K * b)
    (n k : ℕ) (hk : k ≤ 2^(n + 2)) :
    energy w (n + 2) k ≤ K * (2 : ℝ)^(n + 2) * peak n := by
  have hK : 0 ≤ K := by
    have hx := hw 1 (by decide)
    rw [Nat.cast_one, mul_one] at hx
    exact hx ▸ sq_nonneg (w 1)
  have hu : (k : ℝ) ≤ (2 : ℝ)^(n + 2) := by exact_mod_cast hk
  have hg : grid (n + 2) (k / (2 : ℝ)^(n + 2)) := by
    refine ⟨k, ?_⟩
    push_cast
    field_simp
  rw [energy_eq w K hw _ _ hk]
  exact mul_le_mul_of_nonneg_left (cost_le_peak n _ (by positivity)
    ((div_le_one (by positivity)).2 hu) hg) (by positivity)

/--
info: 'RiemannResearch.Analysis.PrimeHaarCoefficients.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_eq

/--
info: 'RiemannResearch.Analysis.PrimeHaarCoefficients.energy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_le

end RiemannResearch.Analysis.PrimeHaarCoefficients
