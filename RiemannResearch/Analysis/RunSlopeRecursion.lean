import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact counts of exceptional centers in translated blocks

Write q = 2^(2^e). Between consecutive multiples of q the only
exceptional center is their midpoint. At the multiples of q the
exceptional set repeats at reduced scale. The recurrence keeps the
boundary term even for blocks starting partway through a period.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

private theorem order_test (e n : ℕ) (hn : 0 < n) :
    e ≤ n.factorization 2 ↔ 2 ^ e ∣ n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := by omega
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm.ne',
        Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same,
        mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0), ← ih m hm]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      exact iff_of_false (by omega) (fun hd => h (dvd_trans (dvd_mul_right _ _) hd))

theorem largeSlope_scale {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (n : ℕ) (hn : 0 < n) :
    3 + e < runSlope (q * n) ↔ 3 + e < runSlope n := by
  have ho : q.factorization 2 = 2 ^ e := by
    simpa only [runIndex, mul_zero, zero_add, mul_one, hq] using
      runIndex_factorization (2 ^ e) 0
  have hp : 0 < q := by rw [hq]; positivity
  have test (m : ℕ) : 3 + e < runSlope m ↔ 2 ^ e ∣ m.factorization 2 + 1 := by
    rw [← order_test e (m.factorization 2 + 1) (by omega)]
    unfold runSlope
    omega
  rw [test, test, Nat.factorization_mul hp.ne' hn.ne', Finsupp.add_apply, ho,
    Nat.add_assoc]
  constructor
  · intro h
    have ht := Nat.dvd_sub h (dvd_refl (2^e))
    rwa [Nat.add_sub_cancel_left] at ht
  · exact fun h => dvd_add (dvd_refl _) h

private theorem split_count (P : ℕ → Prop) (a L M : ℕ) :
    runCount P a (L + M) = runCount P a L + runCount P (a + L) M := by
  classical
  let S (b N : ℕ) := (Finset.range (b+N)).filter (fun n => b ≤ n ∧ P n)
  have he : S a (L+M) = S a L ∪ S (a+L) M := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hu,hl,hp⟩
      by_cases h : n < a+L
      · exact Or.inl ⟨h,hl,hp⟩
      · exact Or.inr ⟨by omega,by omega,hp⟩
    · rintro (⟨hu,hl,hp⟩ | ⟨hu,hl,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  have hd : Disjoint (S a L) (S (a+L) M) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    exact (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1).not_ge (Finset.mem_filter.mp h₂).2.1
  change (S a (L+M)).card = (S a L).card + (S (a+L) M).card
  rw [he, Finset.card_union_of_disjoint hd]

theorem count_filter (P : ℕ → Prop) [DecidablePred P] (a L : ℕ) :
    runCount P a L = ((Finset.range (a+L)).filter (fun n => a ≤ n ∧ P n)).card := by
  unfold runCount
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]

private theorem count_imp {P Q : ℕ → Prop} {a L : ℕ}
    (h : ∀ n, a ≤ n → P n → Q n) : runCount P a L ≤ runCount Q a L := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hr,hl,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hr,hl,h n hl hp⟩

private theorem single_count (P : ℕ → Prop) [DecidablePred P] (a : ℕ) :
    runCount P a 1 = if P a then 1 else 0 := by
  classical
  let S := (Finset.range (a+1)).filter (fun n => a ≤ n ∧ P n)
  rw [count_filter P]
  change S.card = _
  split
  next h =>
    have hs : S = {a} := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_,_,_⟩
        omega
      · rintro rfl
        exact ⟨by omega, le_rfl, h⟩
    rw [hs, Finset.card_singleton]
  next h =>
    have hs : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hl,hu,hp⟩ := Finset.mem_filter.mp hn
      have := Finset.mem_range.mp hl
      exact h ((show n = a by omega) ▸ hp)
    rw [hs, Finset.card_empty]

private theorem empty_count (P : ℕ → Prop) (a : ℕ) : runCount P a 0 = 0 := by
  have h := split_count P a 0 0
  simp only [Nat.add_zero] at h
  omega

-- Three neighboring multiples and two choices of midpoint.
set_option maxHeartbeats 800000 in
private theorem one_period {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a : ℕ) :
    runCount (fun n => 3 + e < runSlope n) (a+1) q =
      1 + runCount (fun n => 3 + e < runSlope n) (a/q+1) 1 := by
  classical
  let D : ℕ := 2 ^ (2 ^ e - 1)
  have hD : 0 < D := by unfold D; positivity
  have hqD : q = 2 * D := by
    unfold D
    rw [← pow_succ', Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ e by positivity), hq]
  have hqpos : 0 < q := by omega
  let t := a / q
  let b := q * t
  let y := q * (t+1)
  have hy : y = b + 2*D := by unfold y b; rw [Nat.mul_succ, ← hqD]
  have ha : b ≤ a ∧ a < y := by
    have hr := Nat.mod_lt a hqpos
    have he : b + a % q = a := Nat.div_add_mod a q
    omega
  let P := fun n => 3 + e < runSlope n
  let S := (Finset.range (a+1+q)).filter (fun n => a+1 ≤ n ∧ P n)
  let x := if a < b+D then b+D else y+D
  have hx : a < x ∧ x ≤ a+q ∧ x ≠ y := by unfold x; split <;> omega
  have mid (i : ℕ) : P (q*i+D) := by
    have h : q*i+D = runIndex (2^e-1) i := by
      change q*i+D = D*(2*i+1)
      rw [hqD]
      ring
    have hv : 2^e = runIndex e 0 := by simp [runIndex]
    unfold P
    rw [h, runSlope_on, Nat.sub_add_cancel (show 0 < (2 : ℕ)^e by positivity),
      hv, runIndex_factorization]
    omega
  have hxm : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    unfold x
    split
    · exact mid t
    · exact mid (t+1)
  have cover (n : ℕ) (hn : n ∈ S) : n = x ∨ n = y := by
    obtain ⟨hr,hl,hp⟩ := Finset.mem_filter.mp hn
    have hu := Finset.mem_range.mp hr
    have hd := largeSlope_dvd (e := e) hp
    change D ∣ n at hd
    have hb : D ∣ b := by unfold b; rw [hqD]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have gap (k : ℕ) : n = b+k*D ∨ n+D ≤ b+k*D ∨ b+k*D+D ≤ n := by
      have hk : D ∣ b+k*D := dvd_add hb (dvd_mul_left D k)
      rcases lt_trichotomy n (b+k*D) with h | h | h
      · have := Nat.le_of_dvd (show 0 < b+k*D-n by omega) (Nat.dvd_sub hk hd)
        omega
      · exact Or.inl h
      · have := Nat.le_of_dvd (show 0 < n-(b+k*D) by omega) (Nat.dvd_sub hd hk)
        omega
    have h₁ := gap 1
    have h₂ := gap 2
    have h₃ := gap 3
    unfold x
    split <;> omega
  have hym : y ∈ S ↔ P (t+1) := by
    rw [Finset.mem_filter, Finset.mem_range]
    have h : P y ↔ P (t+1) := largeSlope_scale hq _ (Nat.succ_pos t)
    exact ⟨fun hm => h.mp hm.2.2, fun hm => ⟨by omega,by omega,h.mpr hm⟩⟩
  rw [count_filter P (a+1) q]
  change S.card = 1 + runCount P (t+1) 1
  rw [single_count]
  split
  next hp =>
    have he : S = {x,y} := by
      ext n
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨cover n, by rintro (rfl|rfl); exact hxm; exact hym.mpr hp⟩
    rw [he, Finset.card_pair hx.2.2]
  next hp =>
    have he : S = {x} := by
      ext n
      rw [Finset.mem_singleton]
      exact ⟨fun hn => (cover n hn).resolve_right (fun h => hp (hym.mp (h ▸ hn))),
        by rintro rfl; exact hxm⟩
    rw [he, Finset.card_singleton]

/-- Exact recurrence for a translated interval (a, a + qL]. -/
theorem largeSlope_count_scale {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a L : ℕ) :
    runCount (fun n => 3 + e < runSlope n) (a+1) (q*L) =
      L + runCount (fun n => 3 + e < runSlope n) (a/q+1) L := by
  have hp : 0 < q := by rw [hq]; positivity
  induction L with
  | zero => simp [empty_count]
  | succ L ih =>
    let P := fun n => 3 + e < runSlope n
    rw [Nat.mul_succ, split_count, ih, show a+1+q*L = a+q*L+1 by omega,
      one_period hq, Nat.add_mul_div_left _ _ hp, split_count P (a/q+1) L 1,
      show a/q+L+1 = a/q+1+L by omega]
    dsimp only [P]
    omega

/-- At every power length the whole boundary correction is one bit. -/
theorem largeSlope_count_power {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a k : ℕ) :
    (q-1) * runCount (fun n => 3 + e < runSlope n) (a+1) (q^k) + 1 =
      q^k + (q-1) * runCount (fun n => 3 + e < runSlope n) (a/q^k+1) 1 := by
  have hp : 0 < q := by rw [hq]; positivity
  induction k generalizing a with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ', largeSlope_count_scale hq, Nat.mul_add, Nat.add_assoc,
      ih (a/q), Nat.div_div_eq_div_mul, ← Nat.add_assoc, ← Nat.succ_mul, show (q-1).succ = q by omega]

private theorem count_mono_length (P : ℕ → Prop) (a : ℕ) {L M : ℕ} (h : L ≤ M) :
    runCount P a L ≤ runCount P a M := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [split_count]
  omega

/-- Uniform discrepancy for arbitrary lengths. Each scale costs at most
one additional count, including the final single position. -/
theorem largeSlope_count_upper {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a L k : ℕ)
    (hL : L ≤ q^k) :
    (q-1) * runCount (fun n => 3 + e < runSlope n) (a+1) L ≤
      L + (q-1)*(k+1) := by
  classical
  let P := fun n => 3 + e < runSlope n
  have hp : 0 < q := by rw [hq]; positivity
  induction k generalizing a L with
  | zero =>
    rw [pow_zero] at hL
    have h : runCount P (a+1) 1 ≤ 1 := by rw [single_count]; split <;> omega
    exact (Nat.mul_le_mul_left _ ((count_mono_length P _ hL).trans h)).trans
      (Nat.le_add_left _ _)
  | succ k ih =>
    by_cases hz : L = 0
    · simp [hz, empty_count]
    let m := (L-1)/q + 1
    have hm : m ≤ q^k := by
      apply Nat.succ_le_of_lt
      rw [Nat.div_lt_iff_lt_mul hp]
      rw [pow_succ] at hL
      omega
    have hu : L ≤ q*m := by
      have ht := Nat.div_add_mod (L-1) q
      have hr := Nat.mod_lt (L-1) hp
      unfold m
      rw [Nat.mul_succ]
      omega
    have hv : q*m ≤ L + (q-1) := by
      have ht := Nat.div_add_mod (L-1) q
      unfold m
      rw [Nat.mul_succ]
      omega
    refine (Nat.mul_le_mul_left (q-1) (count_mono_length P (a+1) hu)).trans ?_
    dsimp only [P]
    rw [largeSlope_count_scale hq, Nat.mul_add, Nat.mul_succ (q-1) (k+1)]
    have he : (q-1)*m + m = q*m := by rw [← Nat.succ_mul, show (q-1).succ = q by omega]
    have hi := ih (a/q) m hm
    omega

/-- A large rise charges either a low source or a high destination.
An injective choice of destinations permits arbitrary lags and shared endpoints.
Both ends must stay in the same control interval. -/
theorem matched_rise_count_le {f : ℕ → ℝ} {c C : ℝ} (hC : 0 < C)
    {P : ℕ → Prop} {a L M : ℕ} (hL : L ≤ M)
    (hband : ∀ n, a ≤ n → n < a + M → ¬ P n → |f n - c| < C / 2)
    {τ : ℕ → ℕ} (hinj : Function.Injective τ)
    (hτ : ∀ n, a ≤ n → n < a + L → a ≤ τ n ∧ τ n < a + M) :
    runCount (fun n => C ≤ f (τ n) - f n) a L ≤ runCount P a M := by
  classical
  let S := (Finset.range (a+L)).filter (fun n => a ≤ n ∧ C ≤ f (τ n) - f n)
  let T := (Finset.range (a+M)).filter (fun n => a ≤ n ∧ P n)
  let g := fun n => if f n ≤ c - C/2 then n else τ n
  have hg (n : ℕ) (hn : n ∈ S) :
      (g n = n ∧ f (g n) ≤ c - C/2) ∨
      (g n = τ n ∧ c + C/2 ≤ f (g n)) := by
    have hj := (Finset.mem_filter.mp hn).2.2
    by_cases hl : f n ≤ c - C/2
    · exact Or.inl (by simp only [g, if_pos hl, true_and, hl])
    · right
      rw [show g n = τ n from if_neg hl]
      exact ⟨rfl, by linarith only [hl,hj]⟩
  have hi : Set.InjOn g (S : Set ℕ) := by
    intro m hm n hn he
    rcases hg m hm with ⟨hm',hm''⟩ | ⟨hm',hm''⟩ <;>
      rcases hg n hn with ⟨hn',hn''⟩ | ⟨hn',hn''⟩
    · exact hm'.symm.trans (he.trans hn')
    · rw [he] at hm''
      linarith only [hC,hm'',hn'']
    · rw [he] at hm''
      linarith only [hC,hm'',hn'']
    · exact hinj (hm'.symm.trans (he.trans hn'))
  have hs : S.image g ⊆ T := by
    intro i hi'
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨hr,ha,_⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hr
    have ht := hτ n ha hn'
    have hb := hg n hn
    have hx : a ≤ g n ∧ g n < a+M := by
      rcases hb with h | h <;> omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.2,hx.1,?_⟩
    by_contra hp
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hband _ hx.1 hx.2 hp)
    rcases hb with ⟨_,hh⟩ | ⟨_,hh⟩ <;> linarith only [hh,h₁,h₂]
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hi] at hc
  rw [count_filter, count_filter]
  exact hc

/-- Unconditional upper bound for large upward differences, including
equality at the threshold. The same late cutoff works at every scale. -/
theorem prime_rise_count_through {e q : ℕ} (he : e ≤ 249) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ L k : ℕ, L+1 ≤ q^k →
      (q-1) * runCount (fun n => C ≤ runDifference 1 (sampled runReading) n) (a+1) L ≤
        L+1 + (q-1)*(k+1) := by
  classical
  have hb : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e →
      |sampled runReading n - 1/2| < (C/2)/2 := by
    filter_upwards [prime_band_through_252 (half_pos (half_pos hC))] with n hn
    exact fun h => hn (by omega)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop A] with a ha
  intro L k hL
  let Y := sampled runReading
  let P := fun n => n < A ∨ 3 + e < runSlope n
  have hc := rise_count_le (f := Y) (c := 1/2) (half_pos hC) (P := P) (A := 0)
    (fun n _ hn => hA n (le_of_not_gt (fun h => hn (Or.inl h)))
      (le_of_not_gt (fun h => hn (Or.inr h)))) (a+1) L
  rw [zero_add] at hc
  apply le_trans _ (largeSlope_count_upper hq a (L+1) k hL)
  apply Nat.mul_le_mul_left
  refine le_trans (count_imp ?_) (hc.trans (count_imp ?_))
  · intro n _ h
    exact (half_lt_self hC).trans_le h
  · intro n hl h
    exact h.resolve_left (by omega)

theorem prime_rise_count_recursive {e q : ℕ} (he : e = 224) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ L k : ℕ, L+1 ≤ q^k →
      (q-1) * runCount (fun n => C ≤ runDifference 1 (sampled runReading) n) (a+1) L ≤
        L+1 + (q-1)*(k+1) :=
  prime_rise_count_through (by omega) hq hC

/-- Every block of q consecutive positive indices meets an exceptional slope. -/
theorem largeSlope_in_period {e q : ℕ} (hq : q = 2 ^ (2 ^ e)) (a : ℕ) :
    ∃ n : ℕ, a < n ∧ n ≤ a + q ∧ 3 + e < runSlope n := by
  classical
  have hc : 0 < runCount (fun n => 3 + e < runSlope n) (a+1) q := by
    rw [one_period hq]
    omega
  rw [count_filter (fun n => 3 + e < runSlope n)] at hc
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hc
  obtain ⟨hr,hl,hp⟩ := Finset.mem_filter.mp hn
  have hu := Finset.mem_range.mp hr
  exact ⟨n,by omega,by omega,hp⟩

/-- The q−1 indices strictly between the two midpoints surrounding
an odd multiple of q all have slope at most 3+e. -/
theorem sharp_slope_window {e q : ℕ} (he : 1 ≤ e) (hq : q = 2 ^ (2 ^ e)) (N : ℕ) :
    ∃ a : ℕ, N ≤ a ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q → runSlope n ≤ 3 + e := by
  let D : ℕ := 2 ^ (2 ^ e - 1)
  have hD : 0 < D := by unfold D; positivity
  have hqD : q = 2 * D := by
    unfold D
    rw [← pow_succ', Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ e by positivity), hq]
  let b := q * (2 * N)
  let y := q * (2 * N + 1)
  have hy : y = b + 2 * D := by unfold y b; rw [Nat.mul_succ, ← hqD]
  have hb : 2 * N ≤ b := le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ q)
  have hd : D ∣ y := by
    unfold y
    rw [hqD]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hsmall : runSlope (2 * N + 1) = 4 := by
    have h := runSlope_on 0 N
    simpa [runIndex] using h
  refine ⟨b + D + 1, by omega, ?_⟩
  intro n hl hu
  by_contra! h
  have hn : D ∣ n := largeSlope_dvd h
  rcases lt_trichotomy n y with hlt | hny | hgt
  · have := Nat.le_of_dvd (show 0 < y - n by omega) (Nat.dvd_sub hd hn)
    omega
  · rw [hny] at h
    have hh := (largeSlope_scale hq (2*N+1) (by omega)).mp h
    omega
  · have := Nat.le_of_dvd (show 0 < n - y by omega) (Nat.dvd_sub hn hd)
    omega

/-- On arbitrarily late blocks of q−2 steps the absolute increments
are smaller than any prescribed positive tolerance. -/
theorem prime_increment_window {e q : ℕ} (he : 1 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∃ a : ℕ, N ≤ a ∧ ∀ n : ℕ, a ≤ n → n + 2 < a + q →
      |runDifference 1 (sampled runReading) n| < C := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (prime_band_through_252 (half_pos hC))
  obtain ⟨a,ha,hw⟩ := sharp_slope_window he hq (max A N)
  have ha₁ := (max_le_iff.mp ha).1
  refine ⟨a,(max_le_iff.mp ha).2,?_⟩
  intro n hn ht
  have h₀ := hw n hn (by omega)
  have h₁ := hw (n+1) (by omega) (by omega)
  have h := abs_lt.mp (hA n (by omega) (by omega))
  have h' := abs_lt.mp (hA (n+1) (by omega) (by omega))
  change |sampled runReading (n+1) - sampled runReading n| < C
  exact abs_lt.mpr ⟨by linarith only [h.2,h'.1], by linarith only [h.1,h'.2]⟩

/-- Two adjacent open intervals of length q with a single uncontrolled
reading at their common endpoint. Their left endpoint is less than 3q steps away. -/
theorem paired_slope_window {e q : ℕ} (he : 2 ≤ e) (hq : q = 2 ^ (2 ^ e)) (N : ℕ) :
    ∃ b : ℕ, N ≤ b ∧ b < N + 3*q ∧ ∀ n : ℕ, b < n → n < b + 2*q → n ≠ b+q → runSlope n ≤ 3+e := by
  let D : ℕ := 2 ^ (2 ^ e - 1)
  have hD : 0 < D := by unfold D; positivity
  have hqD : q = 2 * D := by
    unfold D
    rw [← pow_succ', Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ e by positivity), hq]
  have near_multiple (r : ℕ) (hr : 0 < r) (hs : runSlope r ≤ 3+e)
      (n : ℕ) (hl : q*r < n+D) (hu : n < q*r+D) : runSlope n ≤ 3+e := by
    have hd : D ∣ q*r := by
      rw [hqD]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    by_contra! h
    have hn : D ∣ n := largeSlope_dvd h
    rcases lt_trichotomy n (q*r) with hlt | hnq | hgt
    · have := Nat.le_of_dvd (show 0 < q*r - n by omega) (Nat.dvd_sub hd hn)
      omega
    · rw [hnq] at h
      exact (not_lt.mpr hs) ((largeSlope_scale hq r hr).mp h)
    · have := Nat.le_of_dvd (show 0 < n - q*r by omega) (Nat.dvd_sub hn hd)
      omega
  -- An exceptional reduced index is a multiple of eight. Hence at
  -- least one of the two disjoint pairs has both slopes controlled.
  have div8 (i : ℕ) (h : 3+e < runSlope i) : 8 ∣ i := by
    exact largeSlope_dvd (e := 2) (n := i) (by omega)
  let x := N+D-1
  let t := x/q+1
  have hx := Nat.div_add_mod x q
  have hm := Nat.mod_lt x (by omega : 0 < q)
  have ht : q*t = q*(x/q)+q := Nat.mul_succ _ _
  have hp : 0 < t := Nat.succ_pos _
  obtain ⟨r,hr,hr',h₀,h₁⟩ : ∃ r : ℕ, t ≤ r ∧ r ≤ t+2 ∧
      runSlope r ≤ 3+e ∧ runSlope (r+1) ≤ 3+e := by
    by_cases h : runSlope t ≤ 3+e ∧ runSlope (t+1) ≤ 3+e
    · exact ⟨t, le_rfl, by omega, h⟩
    have bad : 8 ∣ t ∨ 8 ∣ t+1 := by
      by_cases hs : runSlope t ≤ 3+e
      · exact Or.inr (div8 (t+1) (lt_of_not_ge fun h' => h ⟨hs,h'⟩))
      exact Or.inl (div8 t (lt_of_not_ge hs))
    refine ⟨t+2, by omega, le_rfl, ?_, ?_⟩
    · by_contra! H
      have := div8 _ H
      omega
    · by_contra! H
      have := div8 _ H
      omega
  have hlow := Nat.mul_le_mul_left q hr
  have hhigh := Nat.mul_le_mul_left q hr'
  rw [Nat.mul_add, Nat.mul_two] at hhigh
  have hnext : q*(r+1) = q*r+q := Nat.mul_succ _ _
  have hxe : x+1 = N+D := Nat.sub_add_cancel (show 1 ≤ N+D by omega)
  refine ⟨q*r-D, by omega, by omega, ?_⟩
  intro n hl hu hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact near_multiple r (by omega) h₀ n (by omega) (by omega)
  · exact near_multiple (r+1) (by omega) h₁ n (by omega) (by omega)

/-- Choose which side of the uncontrolled reading to use. This gains
one step over the two-sided absolute increment window. -/
theorem prime_rise_window_of_band {e q : ℕ} (he : 2 ≤ e)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C)
    (hband : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e → |sampled runReading n - 1/2| < C/2) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp hband
  filter_upwards [eventually_ge_atTop A] with N hN
  obtain ⟨b,hb,hb',hw⟩ := paired_slope_window he hq N
  let Y := sampled runReading
  have band (n : ℕ) (hl : b < n) (hr : n < b + 2*q) (hne : n ≠ b+q) :
      -(C/2) < Y n - 1/2 ∧ Y n - 1/2 < C/2 := by
    have hs := hw n hl hr hne
    exact abs_lt.mp (hA n (by omega) (by omega))
  rcases le_total (Y (b+q)) (1/2) with h | h
  · refine ⟨b+1, by omega, by omega, ?_⟩
    intro n hl hr
    change Y (n+1) - Y n < C
    have lo := (band n (by omega) (by omega) (by omega)).1
    by_cases ht : n+1 = b+q
    · rw [ht]
      linarith only [h, lo, hC]
    have hi := (band (n+1) (by omega) (by omega) ht).2
    linarith only [lo, hi]
  · refine ⟨b+q, by omega, by omega, ?_⟩
    intro n hl hr
    change Y (n+1) - Y n < C
    have hi := (band (n+1) (by omega) (by omega) (by omega)).2
    by_cases ht : n = b+q
    · rw [ht] at hi ⊢
      linarith only [h, hi, hC]
    have lo := (band n (by omega) (by omega) ht).1
    linarith only [lo, hi]

theorem prime_rise_window {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  apply prime_rise_window_of_band he hq hC
  filter_upwards [prime_band_through_252 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

#print axioms prime_rise_window_of_band
#print axioms paired_slope_window
#print axioms prime_rise_window

#print axioms prime_increment_window
#print axioms largeSlope_in_period

#print axioms prime_rise_count_through
#print axioms largeSlope_count_scale
#print axioms largeSlope_count_power
#print axioms largeSlope_count_upper
#print axioms prime_rise_count_recursive

end RiemannResearch.Analysis.PrimeRuns
