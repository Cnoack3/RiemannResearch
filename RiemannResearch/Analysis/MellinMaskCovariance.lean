import RiemannResearch.Analysis.MellinResidueMask

/-!
# Signed covariance for the TP-06 cubic mask

Center both prime indicators under the actual mask. The robust test below
allows an aggregate error of four score units. It supplies no arithmetic
lower bound on the covariance on unbounded windows.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Centered

def mass {α : Type} (s : Finset α) (w : α → ℝ) := ∑ i ∈ s, w i

def side {α : Type} (s : Finset α) (w f : α → ℝ) := ∑ i ∈ s, w i * f i

def mainTerm {α : Type} (s : Finset α) (w f g : α → ℝ) :=
  side s w f * side s w g / mass s w

def mixed {α : Type} (s : Finset α) (w f g : α → ℝ) :=
  ∑ i ∈ s, w i * (f i - side s w f / mass s w) * (g i - side s w g / mass s w)

theorem center {α : Type} (s : Finset α) (w f g : α → ℝ) :
    mixed s w f g + mainTerm s w f g = ∑ i ∈ s, w i * f i * g i := by
  let a := side s w f / mass s w
  let b := side s w g / mass s w
  have h (i : α) : w i * (f i - a) * (g i - b) =
      w i * f i * g i - w i * f i * b - w i * g i * a + w i * (a * b) := by ring
  change (∑ i ∈ s, w i * (f i - a) * (g i - b)) + _ = _
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  change _ - side s w f * b - side s w g * a + mass s w * (a * b) +
    side s w f * side s w g / mass s w = _
  dsimp [a, b]
  by_cases hw : mass s w = 0
  · simp [hw]
  · field_simp
    ring

def box (X : ℝ) := window X ∪ Finset.range (⌈2*X⌉₊ + 1)
def grid (X : ℝ) := (box X) ×ˢ (box X)
def kernel (X : ℝ) (i : ℕ × ℕ) :=
  cubic (delta (modulus X)) (z X (modulus X) i.1 i.2)
def leftMark (X : ℝ) (i : ℕ × ℕ) : ℝ := if i.1 ∈ window X then 1 else 0
def rightMark (X : ℝ) (i : ℕ × ℕ) : ℝ := if i.2 ∈ window X then 1 else 0
def baseline (X : ℝ) := mainTerm (grid X) (kernel X) (leftMark X) (rightMark X)
def residual (X : ℝ) := mixed (grid X) (kernel X) (leftMark X) (rightMark X)

theorem exact_score (X : ℝ) :
    residual X + baseline X = score X (modulus X) := by
  unfold residual baseline
  rw [center]
  have he : (box X).filter (fun n => n ∈ window X) = window X := by
    ext n
    simp [box]
  unfold grid score
  rw [Finset.sum_product]
  simp only [leftMark, rightMark, kernel, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, he]
  conv_rhs =>
    arg 1
    rw [← he]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ window X <;> simp [hi]

theorem robust {X r : ℝ} (hx : 2 < X) (hr : |r - residual X| ≤ 4) :
    9/2 - baseline X < r ↔ budget X (modulus X) < score X (modulus X) := by
  have hm : 6 ≤ modulus X := le_max_left _ _
  have hs := modulus_size (show 0 < X by linarith)
  have hb := budget_bound hx hm hs
  have ht : 1 / (8 * X^2) < (1:ℝ)/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  constructor
  · intro h
    linarith [exact_score X]
  · intro h
    have hc := count_cases.1 ((crossing hx hm hs).mp h)
    have he := (sandwich (show 0 < X by linarith) hm).1
    have hh := (height_bounds hm).1
    have hp := mul_le_mul hh hc (by norm_num) (by linarith)
    linarith [exact_score X]

theorem tp06_robust (r : ℝ → ℝ) (hr : ∀ X, 2 < X → |r X - residual X| ≤ 4) :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime) ↔
    ∀ A : ℝ, ∃ X : ℝ, A < X ∧ 9/2 - baseline X < r X := by
  rw [tp06_iff]
  constructor
  · intro h A
    obtain ⟨X,hX,ht⟩ := h (max A 2)
    obtain ⟨ha,hx⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(robust hx (hr X hx)).mpr ht⟩
  · intro h A
    obtain ⟨X,hX,ht⟩ := h (max A 2)
    obtain ⟨ha,hx⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(robust hx (hr X hx)).mp ht⟩

/-- An entire block of N windows has at most 1/(8N) leakage.
Only a signed sum estimate is required, with no pointwise error hypothesis. -/
theorem block_hit {N : ℕ} (hn : 2 < (N : ℝ))
    (h : 1 / (8 * (N : ℝ)) < ∑ i ∈ Finset.range N,
      (residual (N + (i : ℝ)) + baseline (N + (i : ℝ)))) :
    ∃ X : ℝ, N ≤ X ∧ budget X (modulus X) < score X (modulus X) := by
  by_contra! hf
  have hn' : (0 : ℝ) < N := by linarith
  apply (not_le.mpr h)
  calc
    _ ≤ ∑ _i ∈ Finset.range N, 1 / (8 * (N : ℝ)^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : (N : ℝ) ≤ N + (i : ℝ) := by simp
      rw [exact_score]
      refine (hf _ hi).trans ((budget_bound (hn.trans_le hi)
        (show 6 ≤ modulus _ from le_max_left _ _) (modulus_size (hn'.trans_le hi))).trans ?_)
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hi 2) (by norm_num))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

theorem twins_of_blocks
    (h : ∀ B : ℕ, ∃ N : ℕ, B < N ∧ 1 / (8 * (N : ℝ)) < ∑ i ∈ Finset.range N,
      (residual (N + (i : ℝ)) + baseline (N + (i : ℝ)))) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime := by
  apply tp06_iff.mpr
  intro A
  obtain ⟨B,hB⟩ := exists_nat_gt (max A 2)
  obtain ⟨N,hN,ht⟩ := h B
  obtain ⟨ha,hn⟩ := max_lt_iff.mp (hB.trans (show (B : ℝ) < N by exact_mod_cast hN))
  obtain ⟨X,hx,hc⟩ := block_hit hn ht
  exact ⟨X,ha.trans_le hx,hc⟩

#print axioms twins_of_blocks
#print axioms exact_score
#print axioms tp06_robust
end RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Centered
end
