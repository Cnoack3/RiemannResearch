import RiemannResearch.Analysis.PrimePhaseDirectedPassage

/-! # Cutting continuous prime-passage rows on a shared clock

Each slab uses the same physical interface time as its neighbor. Finite block
lengths and the mesh of the underlying row functions can be unequal. The
supremum in the repository passage is attained at two feasible seams.
-/

noncomputable section
open Finset Set
namespace RiemannResearch.Analysis.PrimePhasePassage.RowComposition

/-- The cumulative reward of a physical-time path across consecutive rows. -/
def pathScore (w : ℕ → ℝ → ℝ) (j n : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, (w (j+i) (t (i+1)) - w (j+i) (t i))

/-- All attainable rewards for a block starting at row j. -/
def Attains (w : ℕ → ℝ → ℝ) (j n : ℕ) (a b z : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = a ∧ t n = b ∧ pathScore w j n t = z

theorem block_add (w : ℕ → ℝ → ℝ) (j n m : ℕ) (a b z : ℝ) :
    Attains w j (n+m) a b z ↔ ∃ q A B, Attains w j n a q A ∧
      Attains w (j+n) m q b B ∧ A+B=z := by
  have split (t : ℕ → ℝ) : pathScore w j (n+m) t =
      pathScore w j n t + pathScore w (j+n) m (fun i => t (n+i)) := by
    simp only [pathScore, sum_range_add, Nat.add_assoc]
  constructor
  · rintro ⟨t, ht, ha, hb, hz⟩
    exact ⟨t n, _, _, ⟨t, ht, ha, rfl, rfl⟩,
      ⟨fun i => t (n+i), fun _ _ h => ht (Nat.add_le_add_left h _), by simp, hb, rfl⟩,
      (split t).symm.trans hz⟩
  · rintro ⟨q,A,B,⟨u,hu,h0,hn,hA⟩,⟨v,hv,hv0,hm,hB⟩,rfl⟩
    let t (i : ℕ) := if i ≤ n then u i else v (i-n)
    have left (i : ℕ) (hi : i ≤ n) : t i = u i := if_pos hi
    have right (i : ℕ) : t (n+i) = v i := by
      cases i with
      | zero => simpa [t] using hn.trans hv0.symm
      | succ i => simp [t]
    have ht : Monotone t := by
      intro i k hik
      by_cases hk : k ≤ n
      · simpa only [left _ (hik.trans hk), left _ hk] using hu hik
      · by_cases hi : i ≤ n
        · rw [left _ hi, show t k = v (k-n) from if_neg hk]
          exact (hu hi).trans ((hn.trans hv0.symm).le.trans (hv (Nat.zero_le _)))
        · rw [show t i = v (i-n) from if_neg hi, show t k = v (k-n) from if_neg hk]
          exact hv (Nat.sub_le_sub_right hik _)
    refine ⟨t, ht, (left _ (Nat.zero_le _)).trans h0, (right m).trans hm, ?_⟩
    rw [split]
    have eqA : pathScore w j n t = A := by
      rw [← hA]; unfold pathScore
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [left i hi'.le, left (i+1) hi']
    rw [eqA, show (fun i => t (n+i)) = v from funext right, hB]

private theorem fin_score (w : ℕ → ℝ → ℝ) (j n : ℕ) (a b : ℝ)
    (s : Fin (n + 1) → unitInterval) (t : ℕ → ℝ)
    (ht : ∀ i : Fin (n + 1), t i = cutTime a b (s i)) :
    score (fun i : Fin n => w (j+i)) a b s = pathScore w j n t := by
  unfold score pathScore
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← ht i.succ, ← ht i.castSucc]
  rfl

/-- For positive block size, physical attainable rewards are exactly those of
the normalized compact cut simplex, also when the two endpoints coincide. -/
theorem attains_iff_score (w : ℕ → ℝ → ℝ) (j n : ℕ) (hn : 0 < n)
    {a b z : ℝ} (hab : a ≤ b) :
    Attains w j n a b z ↔ ∃ s ∈ cuts n, score (fun i : Fin n => w (j+i)) a b s = z := by
  constructor
  · rintro ⟨t, ht, h0, h1, hz⟩
    have bounds (i : Fin (n + 1)) : a ≤ t i ∧ t i ≤ b := by
      rw [← h0, ← h1]
      exact ⟨ht (Nat.zero_le _), ht (Nat.le_of_lt_succ i.isLt)⟩
    rcases hab.eq_or_lt with he | hlt
    · obtain ⟨s, hs⟩ := cuts_nonempty hn
      refine ⟨s, hs, (fin_score w j n a b s t ?_).trans hz⟩
      intro i
      rw [← he, cutTime, sub_self, zero_mul, add_zero]
      exact le_antisymm ((bounds i).2.trans_eq he.symm) (bounds i).1
    · let s (i : Fin (n + 1)) : unitInterval :=
        ⟨(t i-a)/(b-a), (div_nonneg (sub_nonneg.mpr (bounds i).1) (sub_pos.mpr hlt).le),
          (div_le_one (sub_pos.mpr hlt)).2 (sub_le_sub_right (bounds i).2 a)⟩
      have hs : s ∈ cuts n := by
        refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun i k hik => ?_⟩
        · simp [s, h0]
        · simp [s, h1, (sub_pos.mpr hlt).ne']
        · exact div_le_div_of_nonneg_right (sub_le_sub_right (ht hik) _) (sub_pos.mpr hlt).le
      refine ⟨s, hs, (fin_score w j n a b s t ?_).trans hz⟩
      intro i
      change _ = a+(b-a)*((t i-a)/(b-a))
      field_simp [(sub_pos.mpr hlt).ne'] <;> ring
  · rintro ⟨s, hs, hz⟩
    let ix (i : ℕ) : Fin (n + 1) := ⟨min i n, by omega⟩
    let t (i : ℕ) := cutTime a b (s (ix i))
    have ht (i : Fin (n + 1)) : t i = cutTime a b (s i) := by
      have hi : ix i = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
      simp [t, hi]
    have hmono : Monotone t := by
      intro i k hik
      have hp : (s (ix i) : ℝ) ≤ (s (ix k) : ℝ) :=
        hs.2.2 (show ix i ≤ ix k from min_le_min_right n hik)
      change a + (b-a)*(s (ix i):ℝ) ≤ a + (b-a)*(s (ix k):ℝ)
      linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hab)]
    refine ⟨t, hmono, ?_, ?_, (fin_score w j n a b s t ht).symm.trans hz⟩
    · simpa [hs.1, cutTime] using ht 0
    · simpa [hs.2.1, cutTime] using ht (Fin.last n)

/-- Finite passage on a consecutive block of a physical row array. -/
def blockPassage (w : ℕ → ℝ → ℝ) (j n : ℕ) (a b : ℝ) : ℝ :=
  passage (fun i : Fin n => w (j+i)) a b

theorem block_max (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (j n : ℕ) (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    Attains w j n a b (blockPassage w j n a b) ∧
      ∀ z, Attains w j n a b z → z ≤ blockPassage w j n a b := by
  obtain ⟨s, hs, e, m⟩ := exists_max_score hn (fun i : Fin n => w (j+i))
    (fun i => hw _) a b
  constructor
  · exact (attains_iff_score w j n hn hab).2 ⟨s, hs, e.symm⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (attains_iff_score w j n hn hab).1 hz
    exact (m t ht).trans_eq e.symm

private theorem endpoints {w : ℕ → ℝ → ℝ} {j n : ℕ} {a b z : ℝ}
    (h : Attains w j n a b z) : a ≤ b := by
  obtain ⟨t,ht,rfl,rfl,_⟩ := h
  exact ht (Nat.zero_le _)

/-- Cutting and gluing at both seams identifies the full finite-row maximum.
Every feasible pair gives a lower bound, and some ordered pair attains equality. -/
theorem three_block_max (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (j n m k : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) {a b : ℝ} (hab : a ≤ b) :
    let f := fun q r => blockPassage w j n a q + blockPassage w (j+n) m q r +
      blockPassage w (j+n+m) k r b
    let P := blockPassage w j (n+m+k) a b
    (∃ q r, a ≤ q ∧ q ≤ r ∧ r ≤ b ∧ f q r = P) ∧
      ∀ q r, a ≤ q → q ≤ r → r ≤ b → f q r ≤ P := by
  dsimp only
  have whole := block_max w hw j (n+m+k) (by omega) hab
  have upper (q r : ℝ) (ha : a ≤ q) (hq : q ≤ r) (hb : r ≤ b) :
      blockPassage w j n a q + blockPassage w (j+n) m q r + blockPassage w (j+n+m) k r b ≤
        blockPassage w j (n+m+k) a b := by
    apply whole.2
    apply (block_add w j (n+m) k _ _ _).2
    refine ⟨r, _, _, ?_, ?_, rfl⟩
    · exact (block_add w j n m _ _ _).2
        ⟨q, _, _, (block_max w hw j n hn ha).1, (block_max w hw (j+n) m hm hq).1, rfl⟩
    · simpa only [Nat.add_assoc] using (block_max w hw (j+n+m) k hk hb).1
  refine ⟨?_, upper⟩
  obtain ⟨r,A,B,hA,hB,hP⟩ := (block_add w j (n+m) k _ _ _).1 whole.1
  obtain ⟨q,U,V,hU,hV,hUV⟩ := (block_add w j n m _ _ _).1 hA
  have ha := endpoints hU
  have hq := endpoints hV
  have hb := endpoints hB
  have mU := (block_max w hw j n hn ha).2 U hU
  have mV := (block_max w hw (j+n) m hm hq).2 V hV
  have mB := (block_max w hw (j+n+m) k hk hb).2 B (by simpa only [Nat.add_assoc] using hB)
  exact ⟨q,r,ha,hq,hb,le_antisymm (upper q r ha hq hb) (by linarith)⟩

/-- With costs equal to negative rewards, the same physical seams attain the
minimum. Every feasible cost dominates the negative full passage. -/
theorem three_block_min_cost (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (j n m k : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) {a b : ℝ} (hab : a ≤ b) :
    IsLeast {z : ℝ | ∃ q r, a ≤ q ∧ q ≤ r ∧ r ≤ b ∧
      -(blockPassage w j n a q + blockPassage w (j+n) m q r +
        blockPassage w (j+n+m) k r b) = z} (-(blockPassage w j (n+m+k) a b)) := by
  obtain ⟨⟨q,r,ha,hq,hb,e⟩, upper⟩ := three_block_max w hw j n m k hn hm hk hab
  refine ⟨⟨q,r,ha,hq,hb,congrArg Neg.neg e⟩, ?_⟩
  rintro z ⟨u,v,hu,huv,hv,rfl⟩
  exact neg_le_neg (upper u v hu huv hv)

/-- On one actual ordinate the optimal total is the greatest of the three-slab
prime rewards. The physical interface times include the outer boundaries. -/
theorem prime_three_block_greatest (mesh : ℕ) (γ : ℝ) (j n m k : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) {a b : ℝ} (hab : a ≤ b) :
    let w := primeRow mesh γ
    IsGreatest {z : ℝ | ∃ q r, a ≤ q ∧ q ≤ r ∧ r ≤ b ∧
      blockPassage w j n a q + blockPassage w (j+n) m q r +
        blockPassage w (j+n+m) k r b = z} (blockPassage w j (n+m+k) a b) := by
  obtain ⟨attain, upper⟩ := three_block_max (primeRow mesh γ)
    (fun i => by unfold primeRow; fun_prop) j n m k hn hm hk hab
  exact ⟨attain, fun z ⟨q,r,ha,hq,hb,e⟩ => e ▸ upper q r ha hq hb⟩

end RiemannResearch.Analysis.PrimePhasePassage.RowComposition
