import RiemannResearch.Analysis.MellinResidueMask
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Spacing
def fee (a : ℝ) (k : ℕ) := 4 * a ^ 3 / (k + 1 : ℝ) - 4 * a ^ 3 / (k + 2 : ℝ)

lemma fee_pos {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ fee a k := by
  unfold fee
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

lemma fees {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∑ k ∈ Finset.range n, fee a k ≤ 4 * a ^ 3 := by
  have h : ∑ k ∈ Finset.range n, fee a k = 4 * a ^ 3 - 4 * a ^ 3 / (n + 1 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, fee]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

lemma decay {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : y ≤ a) (j : ℕ)
    (hj : 0 < j) (hd : y ≤ a / (j : ℝ) ^ 4) :
    cubic a y ≤ 9 * a ^ 3 / (j : ℝ) ^ 4 := by
  have h : (4 * y - 3 * a) ^ 2 ≤ 9 * a ^ 2 := by
    nlinarith only [mul_nonneg hy (show 0 ≤ 3 * a - 2 * y by linarith)]
  exact (mul_le_mul hd h (sq_nonneg _) (by positivity)).trans_eq (by ring)

lemma cubic_fee {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : y ≤ a) (k : ℕ)
    (hd : y ≤ a / ((k : ℝ) + 1) ^ 4) : cubic a y ≤ fee a k := by
  cases k with
  | zero =>
    have h : cubic a y ≤ a ^ 3 := by
      apply sub_nonneg.mp
      rw [cubic_gap]
      exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
    unfold fee
    norm_num
    linarith [pow_nonneg ha 3]
  | succ k =>
    refine (decay ha hy hu (k + 1 + 1) (by omega) (by push_cast at hd ⊢; exact hd)).trans ?_
    unfold fee
    push_cast
    field_simp
    ring_nf
    exact sub_nonneg.mp (by ring_nf; positivity)

lemma shifts {a b m : ℕ} (h : a % m = b % m) (hl : a < b) :
    ∃ k < b, b = a + m * (k + 1) := by
  have u := Nat.mod_add_div a m
  have v := Nat.mod_add_div b m
  have t : a / m < b / m := by
    by_contra! he
    have := Nat.mul_le_mul_left m he
    omega
  have bound (i j n : ℕ) (hij : i < j) (hjn : j ≤ n) : j - i - 1 < n := by omega
  refine ⟨b / m - a / m - 1, bound _ _ _ t (Nat.div_le_self b m), ?_⟩
  have aux (i j : ℕ) (hij : i < j) : j = i + (j - i - 1 + 1) := by omega
  have he := aux _ _ t
  rw [he, Nat.mul_add] at v
  omega

lemma spaced {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m)
    {p q : ℕ} (hp : p ∈ window X) (hq : q ∈ window X) (hn : q ≠ p + 2)
    (hr : q % m = (p + 2) % m) (k : ℕ)
    (hk : q = p + 2 + m * (k + 1) ∨ p + 2 = q + m * (k + 1)) :
    cubic (delta m) (z X m p q) ≤ fee (delta m) k := by
  have he : q % (m * (k + 1)) = (p + 2) % (m * (k + 1)) := by
    rcases hk with h|h
    · rw [h, Nat.add_mod_right]
    · rw [h, Nat.add_mod_right]
  have ht : 6 ≤ m * (k + 1) := by rw [Nat.mul_succ]; omega
  obtain ⟨hy,hu⟩ := false_value hx hm hp hq hn
  apply cubic_fee (by unfold delta; positivity) hy hu k
  have hh := (false_value hx ht hp hq hn).2
  have hz : z X m p q = z X (m * (k + 1)) p q := by simp [z, weight, hr, he]
  rw [hz]
  refine hh.trans_eq ?_
  unfold delta
  push_cast
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

def charge (a : ℝ) (m p k q : ℕ) :=
  (if q = p + 2 + m * (k + 1) then fee a k else 0) +
  (if q = p + 2 - m * (k + 1) then fee a k else 0)

lemma charge_nonneg {a : ℝ} (ha : 0 ≤ a) (m p k q : ℕ) : 0 ≤ charge a m p k q := by
  unfold charge
  have := fee_pos ha k
  split_ifs <;> linarith

lemma row {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m)
    {p : ℕ} (hp : p ∈ window X) :
    ∑ q ∈ window X, cubic (delta m) (z X m p q) ≤
      height m * (∑ q ∈ window X, if q = p + 2 then (1 : ℝ) else 0) + 8 * (delta m) ^ 3 := by
  let n := (window X).sup id + p + 3
  have ha : 0 ≤ delta m := by unfold delta; positivity
  have hb : ∑ q ∈ window X, ∑ k ∈ Finset.range n, charge (delta m) m p k q ≤ 8 * (delta m) ^ 3 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ k ∈ Finset.range n, (fee (delta m) k + fee (delta m) k) := by
        apply Finset.sum_le_sum
        intro k _
        unfold charge
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have := fee_pos ha k
        split_ifs <;> linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [fees ha n]
  refine le_trans ?_ (add_le_add_right hb _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h0 := Finset.sum_nonneg (s := Finset.range n) (fun k _ => charge_nonneg ha m p k q)
  by_cases hn : q = p + 2
  · subst q
    rw [true_value hx hp hq, if_pos rfl, cubic, height]
    linarith
  rw [if_neg hn, mul_zero, zero_add]
  by_cases hr : q % m = (p + 2) % m
  · have hq' : q ≤ (window X).sup id := Finset.le_sup (f := id) hq
    obtain ⟨k,hk,he⟩ : ∃ k < n, q = p + 2 + m * (k + 1) ∨ p + 2 = q + m * (k + 1) := by
      rcases lt_or_gt_of_ne hn with h|h
      · obtain ⟨k,hk,he⟩ := shifts hr h
        exact ⟨k,by unfold n; omega,Or.inr he⟩
      · obtain ⟨k,hk,he⟩ := shifts hr.symm h
        exact ⟨k,by unfold n; omega,Or.inl he⟩
    refine (spaced hx hm hp hq hn hr k he).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => charge (delta m) m p i q)
      (fun i _ => charge_nonneg ha m p i q) (Finset.mem_range.mpr hk))
    have := fee_pos ha k
    unfold charge
    split_ifs <;> first | linarith | omega
  · simpa [z, weight, hr, cubic] using h0

def allowance (X : ℝ) (m : ℕ) := ((window X).card : ℝ) * (8 * delta m ^ 3)

theorem bounds {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m) :
    height m * count X ≤ score X m ∧ score X m ≤ height m * count X + allowance X m := by
  refine ⟨(sandwich hx hm).1, ?_⟩
  have h := Finset.sum_le_sum (s := window X) (fun _ hp => row hx hm hp)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  exact h

theorem size {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m) :
    allowance X m ≤ 128 * X / (m : ℝ) ^ 12 := by
  have hx' : 0 < X := by linarith
  have hc : ((window X).card : ℝ) ≤ 2 * X :=
    (fullWindow_card (by linarith : 0 ≤ X) (by positivity)).trans (by linarith)
  unfold allowance delta
  refine (mul_le_mul_of_nonneg_right hc
    (by positivity : (0 : ℝ) ≤ 8 * (2 / (m : ℝ) ^ 4) ^ 3)).trans_eq ?_
  rw [div_pow, ← pow_mul]
  ring

def lo (X : ℝ) (m : ℕ) := max 0 ((score X m - allowance X m) / height m)

theorem center {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : 6 ≤ m) :
    |count X - (lo X m + upper X m) / 2| ≤ (upper X m - lo X m) / 2 ∧
    (upper X m - lo X m) / 2 ≤ allowance X m / (2 * height m) := by
  obtain ⟨a,b⟩ := bounds hx hm
  have hh := (height_bounds hm).1
  have h : 0 < height m := by linarith
  have hu : count X ≤ upper X m := (le_div_iff₀ h).mpr (by linarith)
  have hl : lo X m ≤ count X := by
    apply max_le
    · unfold count
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    · exact (div_le_iff₀ h).mpr (by linarith)
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have he : (score X m - allowance X m) / height m ≤ lo X m := le_max_right _ _
    unfold upper
    field_simp at he ⊢
    linarith

theorem tight {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 16 * X ≤ (m : ℝ) ^ 4) :
    (upper X m - lo X m) / 2 ≤ 1 / (576 * X ^ 2) := by
  have hx' : 0 < X := by linarith
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hh := (height_bounds hm).1
  have hp : 0 < height m := by linarith
  have hb : allowance X m ≤ 1 / (32 * X ^ 2) := by
    refine (size hx hm).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hs 3]
  refine (center hx' hm).2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hb
  linarith

theorem crossing {X : ℝ} (hx : 2 < X) {m : ℕ} (hm : 6 ≤ m)
    (hs : 16 * X ≤ (m : ℝ) ^ 12) :
    allowance X m < score X m ↔ ∃ p ∈ window X, p + 2 ∈ window X := by
  obtain ⟨a,b⟩ := bounds (by linarith : 0 < X) hm
  constructor
  · intro h
    by_contra hn
    rw [count_cases.2 hn, mul_zero, zero_add] at b
    exact (not_lt_of_ge b) h
  · intro h
    have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have hb : allowance X m ≤ 8 :=
      (size hx hm).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    have hh := (height_bounds hm).1
    have ht : 9 ≤ height m * count X := by
      simpa using mul_le_mul hh (count_cases.1 h) (by norm_num) (by linarith : 0 ≤ height m)
    linarith

def modulus (X : ℝ) : ℕ := max 6 ⌈(16 * X) ^ ((1 : ℝ) / 12)⌉₊

theorem modulus_size {X : ℝ} (hx : 0 < X) : 16 * X ≤ (modulus X : ℝ) ^ 12 := by
  have h : (16 * X) ^ ((1 : ℝ) / 12) ≤ (modulus X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hb := pow_le_pow_left₀ (by positivity) h 12
  rw [← Real.rpow_mul_natCast (by positivity), show (1 : ℝ) / 12 * (↑(12 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at hb
  exact hb

theorem tp01_window {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (ho : Odd d) (hd : 42 / 25 * Real.log X ≤ d) :
    1 / X ^ 2 ≤ majorityEnergy (window X) X d ↔
      allowance X (modulus X) < score X (modulus X) :=
  (inverse_square_detection hx hl ho hd).trans
    (crossing hx (le_max_left _ _) (modulus_size (by linarith))).symm

def cofinal : Prop := ∀ A : ℝ, ∃ X : ℝ, A < X ∧ allowance X (modulus X) < score X (modulus X)

theorem tp01_iff (D : ℝ → ℕ) (ho : ∀ᶠ x in atTop, Odd (D x))
    (hs : Tendsto (fun x => (D x : ℝ) / Real.log x) atTop (𝓝 (1687 / 1000 : ℝ))) :
    (∀ A : ℝ, ∃ X : ℝ, A < X ∧ 1 / X ^ 2 ≤ majorityEnergy (window X) X (D X)) ↔
      cofinal := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (eventually_inverse_square D ho hs)
  have h (X : ℝ) (hu : max U 2 < X) :
      1 / X ^ 2 ≤ majorityEnergy (window X) X (D X) ↔
        allowance X (modulus X) < score X (modulus X) := by
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
    exact (hU X h₁.le).trans
      (crossing h₂ (le_max_left _ _) (modulus_size (by linarith))).symm
  constructor
  · intro g A
    obtain ⟨X,hX,hg⟩ := g (max A (max U 2))
    obtain ⟨ha,hu⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(h X hu).mp hg⟩
  · intro g A
    obtain ⟨X,hX,hg⟩ := g (max A (max U 2))
    obtain ⟨ha,hu⟩ := max_lt_iff.mp hX
    exact ⟨X,ha,(h X hu).mpr hg⟩

theorem tp06_iff :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime) ↔ cofinal := by
  constructor
  · intro h A
    obtain ⟨B,hB⟩ := exists_nat_gt (max A (max 2 16))
    obtain ⟨p,hp,hp',hq⟩ := h B
    have h₀ := hB.trans (show (B : ℝ) < p by exact_mod_cast hp)
    obtain ⟨ha,h₁⟩ := max_lt_iff.mp h₀
    obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
    refine ⟨p,ha,(crossing hu (le_max_left _ _) (modulus_size (by linarith))).mpr ⟨p,?_,?_⟩⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hp',le_rfl,by linarith⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hq,by push_cast; linarith,by push_cast; linarith⟩
  · intro h B
    obtain ⟨X,hX,he⟩ := h (max B 2)
    obtain ⟨hb,hu⟩ := max_lt_iff.mp hX
    obtain ⟨p,hp,hq⟩ := (crossing hu (le_max_left _ _) (modulus_size (by linarith))).mp he
    have hx : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg B) hb
    have hw := (mem_fullWindow (by positivity : 0 ≤ X + X / 8) (p := p)).mp hp
    exact ⟨p,by exact_mod_cast hb.trans_le hw.2.1,hw.1,
      ((mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq).1⟩

end RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Spacing
