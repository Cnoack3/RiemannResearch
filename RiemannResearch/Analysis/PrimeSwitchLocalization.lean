import RiemannResearch.Analysis.FinitePrimeRowComposition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Linarith

/-!
# Confinement of all near-optimal switches on a common clock

For AIR-14, sort two schedules coordinate by coordinate. First move an
escaping schedule to an endpoint corner, then sort its prefix against a
path starting at a displaced endpoint. Four scalar passage values suffice
for each direction and cut, with the two full passages reusable across cuts.

The Brownian one-point tail used in the accompanying application is
Dauvergne, Ortmann and Virág, *The directed landscape*, arXiv:1812.00309,
Theorem 2.5. The path comparisons below are deterministic.
-/

noncomputable section

open Finset
namespace RiemannResearch.Analysis.PrimePhasePassage.RowComposition

variable {w : ℕ → ℝ → ℝ} {j N k : ℕ} {t : ℕ → ℝ}

/-- Sorting the two paths at every interface preserves their combined score,
including when the order changes inside the array. -/
theorem pathScore_sort (w : ℕ → ℝ → ℝ) (j n : ℕ) (t u : ℕ → ℝ) :
    pathScore w j n (fun i => min (t i) (u i)) +
    pathScore w j n (fun i => max (t i) (u i)) =
    pathScore w j n t + pathScore w j n u := by
  have sort (f : ℝ → ℝ) (a b : ℝ) : f (min a b) + f (max a b) = f a + f b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  unfold pathScore
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  linarith only [sort (w (j+i)) (t (i+1)) (u (i+1)), sort (w (j+i)) (t i) (u i)]

private theorem reward_le (hw : ∀ i, Continuous (w i)) (hN : 0 < N)
    (ht : Monotone t) {a b : ℝ} (h0 : t 0 = a) (h1 : t N = b) :
    pathScore w j N t ≤ blockPassage w j N a b := by
  subst a b
  exact (block_max w hw j N hN (ht (Nat.zero_le _))).2 _ ⟨t, ht, rfl, rfl, rfl⟩

/-- The exact signed gap at a cut. The displaced start is a' and the
physical boundary at that cut is r. All four scores use the same rows. -/
def switchGap (w : ℕ → ℝ → ℝ) (j N k : ℕ) (a b a' r : ℝ) : ℝ :=
  blockPassage w j N a b + blockPassage w j k a' r -
  blockPassage w j k a r - blockPassage w j N a' b

/-- Exchange prefixes at one cut. The rest of the escaping path is reused
without any cost. No assumption about the suffix law is needed. -/
theorem switchGap_le_deficit (hw : ∀ i, Continuous (w i))
    (hk : 0 < k) (hkN : k ≤ N) (ht : Monotone t)
    {a b a' r : ℝ} (h0 : t 0 = a) (h1 : t N = b) (har : a' ≤ r)
    (hcross : (a ≤ a' ∧ r ≤ t k) ∨ (a' ≤ a ∧ t k ≤ r)) :
    switchGap w j N k a b a' r ≤ blockPassage w j N a b - pathScore w j N t := by
  obtain ⟨u, hu, hu0, huk, he⟩ := (block_max w hw j k hk har).1
  let lo (i : ℕ) := min (t i) (u i)
  let hi (i : ℕ) := max (t i) (u i)
  have hl : Monotone lo := fun _ _ h => min_le_min (ht h) (hu h)
  have hh : Monotone hi := fun _ _ h => max_le_max (ht h) (hu h)
  have hs : pathScore w j k lo + pathScore w j k hi =
      pathScore w j k t + blockPassage w j k a' r :=
    (pathScore_sort w j k t u).trans (congrArg _ he)
  let rest (i : ℕ) := t (k+i)
  have hsplit : pathScore w j N t =
      pathScore w j k t + pathScore w (j+k) (N-k) rest := by
    conv => lhs; rw [← Nat.add_sub_of_le hkN]
    simp only [pathScore, sum_range_add, Nat.add_assoc, rest]
  have glue (v : ℕ → ℝ) (hv : Monotone v) (hv0 : v 0 = a') (hvk : v k = t k) :
      pathScore w j k v + pathScore w (j+k) (N-k) rest ≤ blockPassage w j N a' b := by
    have hab : a' ≤ b := by
      rw [← hv0, ← h1]
      exact (hv (Nat.zero_le k)).trans (hvk.le.trans (ht hkN))
    apply (block_max w hw j N (lt_of_lt_of_le hk hkN) hab).2
    have hrest : Attains w (j+k) (N-k) (t k) b (pathScore w (j+k) (N-k) rest) :=
      ⟨rest, fun _ _ h => ht (Nat.add_le_add_left h _), by simp [rest],
        by simpa only [rest, Nat.add_sub_of_le hkN] using h1, rfl⟩
    have h := (block_add w j k (N-k) a' b
      (pathScore w j k v + pathScore w (j+k) (N-k) rest)).2
      ⟨t k, _, _, ⟨v, hv, hv0, hvk, rfl⟩, hrest, rfl⟩
    rwa [Nat.add_sub_of_le hkN] at h
  unfold switchGap
  rcases hcross with ⟨ha, hr⟩ | ⟨ha, hr⟩
  · have hL := reward_le (j := j) hw hk hl
      (show lo 0 = a by simp [lo, h0, hu0, min_eq_left ha])
      (show lo k = r by simp [lo, huk, min_eq_right hr])
    have hH := glue hi hh (by simp [hi, h0, hu0, max_eq_right ha])
      (by simp [hi, huk, max_eq_left hr])
    linarith only [hL, hH, hs, hsplit]
  · have hH := reward_le (j := j) hw hk hh
      (show hi 0 = a by simp [hi, h0, hu0, max_eq_left ha])
      (show hi k = r by simp [hi, huk, max_eq_right hr])
    have hL := glue lo hl (by simp [lo, h0, hu0, min_eq_right ha])
      (by simp [lo, huk, min_eq_left hr])
    linarith only [hL, hH, hs, hsplit]

/-- Uniform over an entire endpoint rectangle, simultaneously for every
path within ε of optimal. In particular this covers all ties at ε = 0. -/
theorem localize_switch (hw : ∀ i, Continuous (w i)) (hk : 0 < k) (hkN : k ≤ N)
    {a b A B l r L R ε : ℝ} (hab : a ≤ b) (hAB : A ≤ B)
    (hl : l ≤ a) (hlL : l ≤ L) (hr : A ≤ r) (hrR : r ≤ R)
    (hlow : ε < switchGap w j N k a b l L)
    (hhigh : ε < switchGap w j N k A B r R)
    (ht : Monotone t) (hx : a ≤ t 0) (hx' : t 0 ≤ A) (hy : b ≤ t N) (hy' : t N ≤ B)
    (hnear : blockPassage w j N (t 0) (t N) - pathScore w j N t ≤ ε) :
    L < t k ∧ t k < R := by
  have hN := lt_of_lt_of_le hk hkN
  constructor
  · by_contra! h
    obtain ⟨u, hu, hu0, huN, e⟩ := (block_max w hw j N hN hab).1
    have hs := pathScore_sort w j N t u
    rw [e] at hs
    have hmin : Monotone (fun i => min (t i) (u i)) :=
      fun _ _ h' => min_le_min (ht h') (hu h')
    have hmax : Monotone (fun i => max (t i) (u i)) :=
      fun _ _ h' => max_le_max (ht h') (hu h')
    have hc := switchGap_le_deficit (j := j) hw hk hkN hmin
      (show min (t 0) (u 0) = a by rw [hu0, min_eq_right hx])
      (show min (t N) (u N) = b by rw [huN, min_eq_right hy]) hlL
      (Or.inr ⟨hl, (min_le_left _ _).trans h⟩)
    have hb := reward_le (j := j) hw hN hmax
      (show max (t 0) (u 0) = t 0 by rw [hu0, max_eq_left hx])
      (show max (t N) (u N) = t N by rw [huN, max_eq_left hy])
    linarith only [hs, hc, hb, hnear, hlow]
  · by_contra! h
    obtain ⟨u, hu, hu0, huN, e⟩ := (block_max w hw j N hN hAB).1
    have hs := pathScore_sort w j N t u
    rw [e] at hs
    have hmin : Monotone (fun i => min (t i) (u i)) :=
      fun _ _ h' => min_le_min (ht h') (hu h')
    have hmax : Monotone (fun i => max (t i) (u i)) :=
      fun _ _ h' => max_le_max (ht h') (hu h')
    have hc := switchGap_le_deficit (j := j) hw hk hkN hmax
      (show max (t 0) (u 0) = A by rw [hu0, max_eq_right hx'])
      (show max (t N) (u N) = B by rw [huN, max_eq_right hy']) hrR
      (Or.inl ⟨hr, h.trans (le_max_left _ _)⟩)
    have hb := reward_le (j := j) hw hN hmin
      (show min (t 0) (u 0) = t 0 by rw [hu0, min_eq_left hx'])
      (show min (t N) (u N) = t N by rw [huN, min_eq_left hy'])
    linarith only [hs, hc, hb, hnear, hhigh]

/-- Four one-sided scalar errors control a switch gap. The two positive
terms need lower bounds and the negative terms need upper bounds. -/
theorem switchGap_of_four_bounds {a b p q A B C D e ε : ℝ}
    (hA : A - e ≤ blockPassage w j N a b)
    (hB : B - e ≤ blockPassage w j k p q)
    (hC : blockPassage w j k a q ≤ C + e)
    (hD : blockPassage w j N p b ≤ D + e)
    (h : ε + 4 * e < A + B - C - D) :
    ε < switchGap w j N k a b p q := by
  unfold switchGap
  linarith only [hA, hB, hC, hD, h]

/-- The full and prefix clocks receive opposite increments. The linear
terms cancel exactly, leaving both square-root losses. -/
theorem switch_shape_identity {D d h : ℝ}
    (hD : 0 ≤ D) (hd : 0 ≤ d) (h1 : 0 ≤ d+h) (h2 : 0 ≤ D-h) :
    2*D + 2*d - 2*Real.sqrt (d*(d+h)) - 2*Real.sqrt (D*(D-h)) =
    (Real.sqrt (d+h) - Real.sqrt d)^2 + (Real.sqrt (D-h) - Real.sqrt D)^2 := by
  rw [Real.sqrt_mul hd, Real.sqrt_mul hD]
  nlinarith only [Real.sq_sqrt hd, Real.sq_sqrt hD, Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- A uniform quadratic lower bound with no Taylor remainder. -/
theorem switch_shape_lower {D d h : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hlo : -d ≤ h) (hhi : h ≤ d) :
    h^2 ≤ 4 * D * (2*D + 2*d - 2*Real.sqrt (d*(d+h)) - 2*Real.sqrt (D*(D-h))) := by
  have hD := hd.trans hdD
  have h1 : 0 ≤ d+h := by linarith
  have h2 : 0 ≤ D-h := by linarith
  have leg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 4*D) :
      (x-y)^2 ≤ 8 * D * (Real.sqrt x - Real.sqrt y)^2 := by
    have hbound : (Real.sqrt x + Real.sqrt y)^2 ≤ 8 * D := by
      nlinarith only [hs, Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt x - Real.sqrt y)]
    have he : x-y = (Real.sqrt x + Real.sqrt y) * (Real.sqrt x - Real.sqrt y) := by
      nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  rw [switch_shape_identity hD hd h1 h2]
  have ha := leg (d+h) d h1 hd (by linarith)
  have hb := leg (D-h) D h2 hD (by linarith)
  linarith only [ha, hb]

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Confinement for any finite set of cuts, e.g. {N₁, N₁+N₂}. The same
sample supplies the full row array for every cut and both signs. The
left side quantifies over all paths and hence also all endpoint pairs.
The outer measure inequality requires no measurable path selector. -/
theorem switch_escape_measure_le (μ : Measure Ω) (W : Ω → ℕ → ℝ → ℝ)
    (hw : ∀ ω i, Continuous (W ω i)) (j N : ℕ) (cuts : Finset ℕ)
    (hc : ∀ k ∈ cuts, 0 < k ∧ k ≤ N)
    {a b A B l r ε : ℝ} (L R : ℕ → ℝ) (hab : a ≤ b) (hAB : A ≤ B)
    (hl : l ≤ a) (hr : A ≤ r) (hlL : ∀ k ∈ cuts, l ≤ L k) (hrR : ∀ k ∈ cuts, r ≤ R k) :
    μ {ω | ∃ t : ℕ → ℝ, Monotone t ∧ a ≤ t 0 ∧ t 0 ≤ A ∧ b ≤ t N ∧ t N ≤ B ∧
        blockPassage (W ω) j N (t 0) (t N) - pathScore (W ω) j N t ≤ ε ∧
        ∃ k ∈ cuts, t k ≤ L k ∨ R k ≤ t k} ≤
      ∑ k ∈ cuts, (μ {ω | switchGap (W ω) j N k a b l (L k) ≤ ε} +
        μ {ω | switchGap (W ω) j N k A B r (R k) ≤ ε}) := by
  let bad (k : ℕ) := {ω | switchGap (W ω) j N k a b l (L k) ≤ ε} ∪
    {ω | switchGap (W ω) j N k A B r (R k) ≤ ε}
  refine le_trans (b := μ (⋃ k ∈ cuts, bad k)) (measure_mono ?_) ?_
  · rintro ω ⟨t, ht, hx, hx', hy, hy', he, k, hk, hout⟩
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    by_contra h
    have hh := not_or.mp (show ¬(switchGap (W ω) j N k a b l (L k) ≤ ε ∨
        switchGap (W ω) j N k A B r (R k) ≤ ε) from h)
    have hbox := localize_switch (hw ω) (hc k hk).1 (hc k hk).2 hab hAB hl (hlL k hk)
      hr (hrR k hk) (lt_of_not_ge hh.1) (lt_of_not_ge hh.2) ht hx hx' hy hy' he
    exact hout.elim (not_le.mpr hbox.1) (not_le.mpr hbox.2)
  · refine (measure_biUnion_finset_le cuts bad).trans (Finset.sum_le_sum ?_)
    intro k _
    exact measure_union_le _ _

/-- One-sided marginal tails suffice. This retains the signs of all four
terms and makes no independence assumption on their joint distribution. -/
theorem switchGap_measure_le (μ : Measure Ω) (W : Ω → ℕ → ℝ → ℝ)
    (j N k : ℕ) (a b p q : ℝ) {A B C D e ε : ℝ}
    (h : ε + 4 * e < A + B - C - D) :
    μ {ω | switchGap (W ω) j N k a b p q ≤ ε} ≤
    (μ {ω | blockPassage (W ω) j N a b < A - e} +
     μ {ω | blockPassage (W ω) j k p q < B - e}) +
    (μ {ω | C + e < blockPassage (W ω) j k a q} +
     μ {ω | D + e < blockPassage (W ω) j N p b}) := by
  let S := {ω | blockPassage (W ω) j N a b < A - e} ∪
    {ω | blockPassage (W ω) j k p q < B - e}
  let T := {ω | C + e < blockPassage (W ω) j k a q} ∪
    {ω | D + e < blockPassage (W ω) j N p b}
  refine le_trans (b := μ (S ∪ T)) (measure_mono ?_) ?_
  · intro ω hω
    by_contra he
    simp only [S, T, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at he
    exact (not_le.mpr (switchGap_of_four_bounds he.1.1 he.1.2 he.2.1 he.2.2 h)) hω
  · exact (measure_union_le S T).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))

end RiemannResearch.Analysis.PrimePhasePassage.RowComposition
