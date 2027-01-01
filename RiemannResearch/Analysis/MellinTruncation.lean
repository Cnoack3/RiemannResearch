import RiemannResearch.Analysis.CompositeMellinWidths
import RiemannResearch.Analysis.MellinDensity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sieve truncation on the two endpoints and the six frequency bands

The exceptional set for discarding wheel divisors is small without GRH.
The joint error also has small second moment given a polylogarithmic fourth
moment. These bounds do not use a statistical independence hypothesis.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def omitted (X : ℕ) := (wheelPrimes X).powerset.filter (fun A : Finset ℕ =>
  Real.log (smallDivisor X) < ∑ p ∈ A, Real.log p)

def multipleStarts (X d k : ℕ) := (Ioc X (2 * X)).filter (fun n => d ∣ n + k)

def exceptional (X k : ℕ) :=
  (omitted X).biUnion fun A => multipleStarts X (∏ p ∈ A, p) k

def eitherEnd (X : ℕ) := exceptional X 0 ∪ exceptional X 2

theorem multiple_bound (X d k : ℕ) (hd : 0 < d) :
    ((multipleStarts X d k).card : ℝ) ≤ ((2 * X + k : ℕ) : ℝ) / d := by
  have h : (multipleStarts X d k).card ≤ (Ioc 0 ((2 * X + k)/d)).card := by
    apply card_le_card_of_injOn (fun n => (n + k)/d)
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h₂) hd,
        Nat.div_le_div_right (Nat.add_le_add_right h₄ _)⟩
    · intro n hn m hm eq
      have hn' := Nat.div_mul_cancel (mem_filter.mp hn).2
      have hm' := Nat.div_mul_cancel (mem_filter.mp hm).2
      change (n + k)/d = (m + k)/d at eq
      rw [eq, hm'] at hn'
      omega
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp h

theorem exceptional_bound (X k : ℕ) :
    ((exceptional X k).card : ℝ) ≤ ((2 * X + k : ℕ) : ℝ) * discarded X := by
  unfold exceptional discarded tail
  rw [mul_sum]
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro A h
  have hP := mem_powerset.mp (mem_filter.mp h).1
  have hd : 0 < ∏ p ∈ A, p :=
    prod_pos fun p h => (mem_filter.mp (hP h)).2.1.pos
  refine (multiple_bound X _ k hd).trans ?_
  have hh : (1 : ℝ) / (∏ p ∈ A, (p : ℝ)) = ∏ p ∈ A, (1 : ℝ)/p := by
    rw [prod_div_distrib]; simp
  rw [Nat.cast_prod, div_eq_mul_one_div, hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod (fun _ _ => by positivity) fun _ _ =>
    div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem discarded_nonneg (X : ℕ) : 0 ≤ discarded X := by
  unfold discarded tail
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

theorem eitherEnd_bound {X : ℕ} (h : 1 ≤ (X : ℝ)) :
    ((eitherEnd X).card : ℝ) ≤ 6 * X * discarded X := by
  have a := exceptional_bound X 0
  have b := exceptional_bound X 2
  have c : ((eitherEnd X).card : ℝ) ≤
      ((exceptional X 0).card : ℝ) + (exceptional X 2).card := by
    exact_mod_cast card_union_le (exceptional X 0) (exceptional X 2)
  push_cast at a b
  nlinarith [mul_le_mul_of_nonneg_right h (discarded_nonneg X)]


theorem joint_moment {X : ℕ} (hX : 1 ≤ (X : ℝ)) (c : ℕ → ℝ)
    (hc : ∀ n ∈ Ioc X (2 * X), n ∉ eitherEnd X → c n = 0) :
    (∑ n ∈ Ioc X (2 * X), c n ^ 2)^2 ≤
      6 * X * discarded X * ∑ n ∈ Ioc X (2 * X), c n ^ 4 := by
  let F := (Ioc X (2 * X)).filter fun n => n ∈ eitherEnd X
  have h : ∑ n ∈ Ioc X (2 * X), c n ^ 2 = ∑ n ∈ F, c n ^ 2 := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro n hn hnf
    rw [hc n hn (fun h => hnf (mem_filter.mpr ⟨hn,h⟩))]
    norm_num
  rw [h]
  have he := sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun n => c n ^ 2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 from fun a => by ring] at he
  refine he.trans (mul_le_mul ?_ ?_ (by positivity) (by have := discarded_nonneg X; positivity))
  · refine le_trans ?_ (eitherEnd_bound hX)
    exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)


theorem rapid_joint (c : ℕ → ℕ → ℝ) {C : ℝ} {j : ℕ}
    (hc : ∀ᶠ X in atTop, ∀ n ∈ Ioc X (2 * X), n ∉ eitherEnd X → c X n = 0)
    (hm : ∀ᶠ X in atTop, ∑ n ∈ Ioc X (2 * X), c X n ^ 4 ≤ C * X * |Real.log X| ^ j) :
    Rapid fun X => (∑ n ∈ Ioc X (2 * X), c X n ^ 2) / X := by
  intro a
  have h := (discarded_rapid (a+a+j)).const_mul (6*C)
  rw [mul_zero] at h
  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ h'
  filter_upwards [hc, hm, eventually_ge_atTop 1] with X hX hmX hx
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hpos : 0 < (X : ℝ) := by linarith
  have h0 := discarded_nonneg X
  have h1 := (joint_moment hx' _ hX).trans
    (mul_le_mul_of_nonneg_left hmX (by positivity))
  have h2 : (|Real.log X| ^ a * ((∑ n ∈ Ioc X (2 * X), c X n ^ 2) / X)) ^ 2 ≤
      6*C * (|Real.log X| ^ (a+a+j) * discarded X) := by
    rw [mul_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    rw [pow_add, pow_add]
    ring
  exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans h2)).mpr h2


theorem subset_divides {m : ℕ} (A : Finset ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p ∧ p ∣ m) : (∏ p ∈ A, p) ∣ m := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A h ih =>
    rw [prod_insert h]
    obtain ⟨pp, pd⟩ := hp p (mem_insert_self _ _)
    have rest : ∀ q ∈ A, Nat.Prime q ∧ q ∣ m := fun q hq => hp q (mem_insert_of_mem hq)
    have cp : p.Coprime (∏ q ∈ A, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes pp (rest q hq).1).mpr (by rintro rfl; contradiction)
    exact cp.mul_dvd_of_dvd_of_dvd pd (ih rest)

def atEndpoint (X m : ℕ) := (wheelPrimes X).filter fun p => p ∣ m

def shortMask (X m : ℕ) : ℝ :=
  ∑ A ∈ (atEndpoint X m).powerset.filter (fun A : Finset ℕ =>
      (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X)), (-1 : ℝ) ^ A.card

theorem mask_exact {X n : ℕ} (hn : n ∈ Ioc X (2 * X)) (k : ℕ)
    (h : n ∉ exceptional X k) :
    shortMask X (n + k) = if (n + k).Coprime (wheel X (zetaCut X)) then (1 : ℝ) else 0 := by
  let P := atEndpoint X (n + k)
  have keep : ∀ A ∈ P.powerset, (∑ p ∈ A, Real.log p) ≤ Real.log (smallDivisor X) := by
    intro A hA
    have sub := mem_powerset.mp hA
    by_contra! hbad
    have hom : A ∈ omitted X := mem_filter.mpr ⟨mem_powerset.mpr
      (fun _ h => (mem_filter.mp (sub h)).1), hbad⟩
    have hd := subset_divides (m := n + k) A fun p hp =>
      ⟨(mem_filter.mp (mem_filter.mp (sub hp)).1).2.1, (mem_filter.mp (sub hp)).2⟩
    exact h (mem_biUnion.mpr ⟨A, hom, mem_filter.mpr ⟨hn, hd⟩⟩)
  have eq : (n + k).Coprime (wheel X (zetaCut X)) ↔ P = ∅ := by
    change (n + k).Coprime (∏ p ∈ wheelPrimes X, p) ↔ _ = _
    rw [Nat.coprime_prod_right_iff]
    constructor
    · intro hc
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact (mem_filter.mp h₁).2.1.coprime_iff_not_dvd.mp (hc p h₁).symm h₂
    · intro he p hp
      apply Nat.Coprime.symm
      apply (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr
      intro hd
      have hm : p ∈ P := mem_filter.mpr ⟨hp,hd⟩
      simp [he] at hm
  have e := prod_one_add (f := fun _ : ℕ => (-1 : ℝ)) P
  unfold shortMask
  rw [filter_eq_self.mpr keep]
  simp only [prod_const] at e
  rw [← e]
  by_cases hP : P = ∅
  · rw [if_pos (eq.mpr hP)]
    simp [hP]
  · rw [if_neg (mt eq.mp hP)]
    rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hP))]

def mask (X m : ℕ) := if m.Coprime (wheel X (zetaCut X)) then (1 : ℝ) else 0

/-- Simultaneous substitution is allowed in either orientation and in the
product. Dependence of the remaining coefficients on both X and n is arbitrary. -/
def replacement (F : ℕ → ℕ → ℝ → ℝ → ℝ) (X n : ℕ) :=
  F X n (mask X n) (mask X (n + 2)) -
    F X n (shortMask X n) (shortMask X (n + 2))

theorem replacement_rapid (F : ℕ → ℕ → ℝ → ℝ → ℝ) {C : ℝ} {j : ℕ}
    (hm : ∀ᶠ X in atTop,
      ∑ n ∈ Ioc X (2 * X), replacement F X n ^ 4 ≤ C * X * |Real.log X| ^ j) :
    Rapid fun X => (∑ n ∈ Ioc X (2 * X), replacement F X n ^ 2) / X := by
  refine rapid_joint _ ?_ hm
  refine Eventually.of_forall fun X n hn h => ?_
  have h₁ : n ∉ exceptional X 0 := fun h0 => h (mem_union.mpr (Or.inl h0))
  have h₂ : n ∉ exceptional X 2 := fun h2 => h (mem_union.mpr (Or.inr h2))
  have eq₁ : shortMask X n = mask X n := mask_exact hn 0 h₁
  have eq₂ : shortMask X (n + 2) = mask X (n + 2) := mask_exact hn 2 h₂
  unfold replacement
  rw [eq₁, eq₂, sub_self]


/-- Both density limits and the growth hypotheses are discharged here. -/
theorem transfer_on_band {S C : ℝ} {Y T e : ℕ → ℝ}
    (a : Admissible Y T)
    (p : Progressions S C Y T (fun X => Y X * smallDivisor X) e)
    (he : Rapid e) : Rapid (error S Y T) ∧ LimitingTransfer S Y T :=
  let h := band_comparisons a p he
  ⟨transfer h, transfer_limit h (density_limit S T)⟩

theorem six_bands :
    (Admissible original radius ∧ Admissible original (enlarged original) ∧
      Admissible original (wide original)) ∧
    (Admissible alternate eighth ∧ Admissible alternate (enlarged alternate) ∧
      Admissible alternate (wide alternate)) :=
  ⟨nested original_fits, nested alternate_fits⟩

theorem cutoff_lower : ∀ᶠ X : ℕ in atTop,
    Real.exp (Real.log X / 4) ≤ original X ∧
    Real.exp (Real.log X / 4) ≤ alternate X := by
  filter_upwards [large_pos, cut_bounds, log_atTop_nat.eventually
    (eventually_ge_atTop 0)] with X hx hc hl
  change 0 ≤ Real.log X at hl
  have hr : 0 < radius X := Real.exp_pos _
  constructor
  · rw [original, le_div_iff₀ (by positivity), radius, sq, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_log (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le,
      Real.exp_le_exp]
    linarith [hc.2.2]
  · rw [alternate, Real.exp_le_exp]
    linarith

theorem parameters {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ T X ∧ T X ≤ (X : ℝ) ∧ 2 ≤ buffer X ∧
      Y X * smallDivisor X ≤ (X : ℝ) ∧
      T X * (Y X * smallDivisor X * buffer X) ^ 2 ≤ X := by
  filter_upwards [h, hy, buffer_atTop.eventually (eventually_ge_atTop 2),
    buffer_le, log_atTop_nat.eventually (eventually_ge_atTop 0)] with X ht hY hk hb hl
  change 0 ≤ Real.log X at hl
  have h1 : 1 ≤ Y X := (Real.one_le_exp_iff.mpr (by positivity)).trans hY
  have hm : 1 ≤ Y X * smallDivisor X :=
    one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hm' : Y X * smallDivisor X ≤ Y X * smallDivisor X * buffer X :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  have hw := (le_div_iff₀ (pow_pos (show 0 < Y X * smallDivisor X * buffer X by
    linarith) 2)).mp ht.2.2
  have hsq : Y X * smallDivisor X * buffer X ≤ (Y X * smallDivisor X * buffer X)^2 :=
    by nlinarith
  have hT := ht.2.1
  exact ⟨hT, (le_mul_of_one_le_right (by linarith) (by linarith)).trans hw, hk,
    (hm'.trans (hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hT))).trans hw, hw⟩


end RiemannResearch.Analysis.CompositeMellinTransfer
