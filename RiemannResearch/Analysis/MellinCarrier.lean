import RiemannResearch.Analysis.ResidueSpacing
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.ZMod

/-! The translated twelve-fold Mellin box, in its evaluated finite-sum form.
The carrier can vary arbitrarily between windows. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Spacing

def arg (X : ℝ) (p q : ℕ) := Real.pi / 2 * (X * (Real.log q - Real.log (p + 2 : ℕ)))

def entry (X c : ℝ) (m p q : ℕ) : ℂ :=
  if q % m = (p + 2) % m then
    Complex.exp (↑(c * arg X p q) * Complex.I) * (Real.sinc (arg X p q) : ℂ) ^ 12
  else 0

def J (X c : ℝ) := ∑ p ∈ window X, ∑ q ∈ window X, entry X c (modulus X) p q

open Finset AddChar ZMod in
lemma character_mask (m : ℕ) [NeZero m] (p q : ℕ) :
    (∑ i : ZMod m, stdAddChar (((q : ZMod m) - ((p + 2 : ℕ) : ZMod m)) * i)) / (m : ℂ) =
      if q % m = (p + 2) % m then (1 : ℂ) else 0 := by
  have h (t : ZMod m) : ∑ i, stdAddChar (t * i) = if t = 0 then ↑m else 0 := by
    split_ifs with ht
    · simp only [ht, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar m ht)
  rw [h]
  have he : ((q : ZMod m) - ((p + 2 : ℕ) : ZMod m) = 0) ↔ q % m = (p + 2) % m :=
    sub_eq_zero.trans (ZMod.natCast_eq_natCast_iff' _ _ _)
  by_cases hr : q % m = (p + 2) % m
  · rw [if_pos (he.mpr hr), if_pos hr, div_self (by exact_mod_cast NeZero.ne m)]
  · rw [if_neg (mt he.mp hr), if_neg hr, zero_div]

/-- Character average times the twelve uniform integrals, before evaluation. -/
def boxEntry (X c : ℝ) (m : ℕ) [NeZero m] (p q : ℕ) : ℂ :=
  let y := arg X p q
  ((∑ i : ZMod m, ZMod.stdAddChar (((q : ZMod m) - ((p + 2 : ℕ) : ZMod m)) * i)) / (m : ℂ)) *
    ((boxCos 12 (c * y) y : ℂ) +
      (boxCos 12 (c * y - Real.pi / 2) y : ℂ) * Complex.I)

theorem box_entry (X c : ℝ) (m : ℕ) [NeZero m] (p q : ℕ) :
    boxEntry X c m p q = entry X c m p q := by
  unfold boxEntry entry
  dsimp only
  rw [character_mask, boxCos_eval, boxCos_eval, Real.cos_sub_pi_div_two]
  split
  · rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · rw [zero_mul]

lemma coord {X a b : ℝ} (hx : 0 < X) (ha : X ≤ a) (hab : a ≤ b)
    (hb : b ≤ 5 * X / 4) :
    6 / 5 * (b - a) ≤ Real.pi / 2 * (X * (Real.log b - Real.log a)) := by
  have h := hx.trans_le ha
  have g := h.trans_le hab
  have hl := Real.log_le_sub_one_of_pos (div_pos h g)
  rw [Real.log_div h.ne' g.ne'] at hl
  have hs := (le_div_iff₀ g).mp (show 1 + (Real.log a - Real.log b) ≤ a / b by linarith)
  have hn := sub_nonneg.mpr (Real.log_le_log h hab)
  linarith only [hs, mul_le_mul_of_nonneg_right hb hn,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_nonneg hx.le hn)]

def scale (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) ^ 4)

lemma bill {m : ℕ} (hm : 6 ≤ m) (k : ℕ) :
    (5 / (6 * (m : ℝ) * (k + 1))) ^ 12 ≤ fee (scale m) k := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  unfold fee scale
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma entry_bound {X : ℝ} (hx : 16 ≤ X) {m : ℕ} (hm : 6 ≤ m)
    {p q : ℕ} (hp : p ∈ window X) (hq : q ∈ window X) (c : ℝ) (k : ℕ)
    (hk : q = p + 2 + m * (k + 1) ∨ p + 2 = q + m * (k + 1)) :
    ‖entry X c m p q‖ ≤ fee (scale m) k := by
  have ht : 0 < X := by linarith
  obtain ⟨_,a,b⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
  obtain ⟨_,d,e⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq
  have a' : X ≤ ((p + 2 : ℕ) : ℝ) := by push_cast; linarith
  have b' : ((p + 2 : ℕ) : ℝ) ≤ 5 * X / 4 := by push_cast; linarith
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have harg : 6 * (m : ℝ) * (k + 1) / 5 ≤ |arg X p q| := by
    unfold arg
    rcases hk with he|he
    · have hh := coord ht a' (by exact_mod_cast (show p + 2 ≤ q by omega))
        (by linarith : (q : ℝ) ≤ 5 * X / 4)
      apply le_trans _ (le_abs_self _)
      have u := congrArg (fun i : ℕ => (i : ℝ)) he
      push_cast at u hh ⊢
      linarith
    · have hh := coord ht d (by exact_mod_cast (show q ≤ p + 2 by omega)) b'
      apply le_trans _ (neg_le_abs _)
      have u := congrArg (fun i : ℕ => (i : ℝ)) he
      push_cast at u hh ⊢
      linarith
  have hn : 0 < |arg X p q| := lt_of_lt_of_le (by positivity) harg
  unfold entry
  split
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 12) (bill hm k)
    rw [Real.sinc_of_ne_zero (abs_pos.mp hn), abs_div, div_le_div_iff₀ hn (by positivity)]
    linarith only [harg, mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (arg X p q))
      (show 0 ≤ 6 * (m : ℝ) * (k + 1) by positivity)]
  · rw [norm_zero]
    exact fee_pos (by unfold scale; positivity) _

lemma error_row {X : ℝ} (hx : 16 ≤ X) {m : ℕ} (hm : 6 ≤ m)
    {p : ℕ} (hp : p ∈ window X) (c : ℝ) :
    ∑ q ∈ window X, ‖entry X c m p q - (if q = p + 2 then (1 : ℂ) else 0)‖ ≤
      8 * (scale m) ^ 3 := by
  let n := (window X).sup id + p + 3
  have ha : 0 ≤ scale m := by unfold scale; positivity
  have hb : ∑ q ∈ window X, ∑ k ∈ Finset.range n, charge (scale m) m p k q ≤ 8 * (scale m) ^ 3 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ k ∈ Finset.range n, (fee (scale m) k + fee (scale m) k) := by
        apply Finset.sum_le_sum
        intro k _
        unfold charge
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have := fee_pos ha k
        split_ifs <;> linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [fees ha n]
  refine le_trans ?_ hb
  apply Finset.sum_le_sum
  intro q hq
  have h0 := Finset.sum_nonneg (s := Finset.range n) (fun k _ => charge_nonneg ha m p k q)
  by_cases hn : q = p + 2
  · subst q
    simpa [entry, arg] using h0
  rw [if_neg hn, sub_zero]
  by_cases hr : q % m = (p + 2) % m
  · have hq' : q ≤ (window X).sup id := Finset.le_sup (f := id) hq
    obtain ⟨k,hk,he⟩ : ∃ k < n, q = p + 2 + m * (k + 1) ∨ p + 2 = q + m * (k + 1) := by
      rcases lt_or_gt_of_ne hn with h|h
      · obtain ⟨k,hk,he⟩ := shifts hr h
        exact ⟨k,by unfold n; omega,Or.inr he⟩
      · obtain ⟨k,hk,he⟩ := shifts hr.symm h
        exact ⟨k,by unfold n; omega,Or.inl he⟩
    refine (entry_bound hx hm hp hq c k he).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => charge (scale m) m p i q)
      (fun i _ => charge_nonneg ha m p i q) (Finset.mem_range.mpr hk))
    have := fee_pos ha k
    unfold charge
    split_ifs <;> first | linarith | omega
  · simpa [entry, hr] using h0

theorem error_bound {X : ℝ} (hx : 16 ≤ X) (c : ℝ) :
    ‖J X c - (count X : ℂ)‖ ≤ ((window X).card : ℝ) / (modulus X : ℝ) ^ 12 := by
  unfold J count
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ window X, 8 * (scale (modulus X)) ^ 3 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      simpa only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero]
        using error_row hx (show 6 ≤ modulus X from le_max_left _ _) hp c
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, scale]
      simp only [div_pow, mul_pow, ← pow_mul]
      ring

def grid (n : ℕ) : ℝ := (17 / 16 : ℝ) ^ n

lemma grid_top : Tendsto grid atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 17 / 16)

lemma small {X : ℝ} (hx : 16 ≤ X) (c : ℝ) :
    ‖J X c - (count X : ℂ)‖ ≤ 1 / 8 := by
  have ht : 0 < X := by linarith
  have hc : ((window X).card : ℝ) ≤ 2 * X :=
    (fullWindow_card ht.le (by positivity)).trans (by linarith)
  have hm := modulus_size ht
  have h : 0 < (modulus X : ℝ) ^ 12 := lt_of_lt_of_le (by positivity) hm
  exact (error_bound hx c).trans ((div_le_iff₀ h).mpr (by linarith))

lemma hit {X : ℝ} (hx : 16 ≤ X) (c : ℝ) (hh : ∃ p ∈ window X, p + 2 ∈ window X) :
    7 / 8 ≤ ‖J X c‖ := by
  have h := norm_sub_norm_le (count X : ℂ) (J X c)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [small hx c, count_cases.1 hh, le_abs_self (count X)]

def Twins := ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

lemma hits (ht : Twins) (N : ℕ) :
    ∃ n ≥ N, 16 ≤ grid n ∧ ∃ p ∈ window (grid n), p + 2 ∈ window (grid n) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 34 (grid N))
  obtain ⟨p,hp,hp',hq⟩ := ht B
  have h := hB.trans (show (B : ℝ) < p by exact_mod_cast hp)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ p)
    (by norm_num : (1 : ℝ) < 17 / 16)
  rw [pow_succ] at hu
  change (p : ℝ) < grid n * (17 / 16) at hu
  change grid n ≤ (p : ℝ) at hn
  have hv : 32 ≤ grid n := by linarith
  have hg : 0 < grid n := by linarith
  refine ⟨n,?_,by linarith,p,?_,?_⟩
  · by_contra! hh
    have hw : grid n * (17 / 16) ≤ grid N := by
      unfold grid
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hh
    linarith
  · exact (mem_fullWindow (by positivity)).mpr ⟨hp',hn,by linarith⟩
  · exact (mem_fullWindow (by positivity)).mpr ⟨hq,by push_cast; linarith,by push_cast; linarith⟩

lemma card_log {X : ℝ} (hx : 16 ≤ X) :
    ((window X).card : ℝ) * Real.log X ≤ 16 * X := by
  have ht : 0 < X := by linarith
  calc
    _ = ∑ _p ∈ window X, Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ window X, Real.log p := by
      exact Finset.sum_le_sum fun p hp => Real.log_le_log ht
        ((mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp).2.1
    _ ≤ Chebyshev.theta (2 * X) := by
      unfold Chebyshev.theta
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨h,_,hu⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h.pos,Nat.le_floor (by linarith)⟩,h⟩
      · intro p hp _
        have h := (Finset.mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast h.one_le)
    _ ≤ _ := by
      refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

def envelope (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log (17 / 16))

lemma envelope_sum : Summable (fun n => (envelope n) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).div_const
    (Real.log (17 / 16) ^ 2)
  simpa only [envelope, div_pow, one_pow, mul_pow,
    div_eq_mul_inv, inv_pow, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h

lemma envelope_bound {n : ℕ} (hx : 16 ≤ grid n) (hn : 0 < n) (c : ℝ) :
    ‖J (grid n) c - (count (grid n) : ℂ)‖ ≤ envelope n := by
  have ht : 0 < grid n := by linarith
  have hm := modulus_size ht
  have h : 0 < (modulus (grid n) : ℝ) ^ 12 := lt_of_lt_of_le (by positivity) hm
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 17 / 16)
  refine (error_bound hx c).trans ?_
  unfold envelope
  rw [div_le_div_iff₀ h (by positivity), one_mul]
  have hc := card_log hx
  rw [show Real.log (grid n) = n * Real.log (17 / 16) by unfold grid; rw [Real.log_pow]] at hc
  exact hc.trans hm

theorem divergence_iff (c : ℕ → ℝ) :
    (¬ Summable (fun n => ‖J (grid n) (c n)‖ ^ 2)) ↔ Twins := by
  constructor
  · intro hd
    by_contra ht
    unfold Twins at ht
    push Not at ht
    obtain ⟨B,hB⟩ := ht
    apply hd
    refine Summable.of_norm_bounded_eventually envelope_sum ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [grid_top.eventually (eventually_gt_atTop (max 16 (B : ℝ))),
      eventually_gt_atTop (0 : ℕ)] with n hn hn'
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
    have h0 : 0 < grid n := by linarith
    have hz : count (grid n) = 0 := by
      apply count_cases.2
      rintro ⟨p,hp,hq⟩
      obtain ⟨hprime,hl,_⟩ := (mem_fullWindow (by positivity : 0 ≤ grid n + grid n / 8)).mp hp
      exact hB p (by exact_mod_cast hb.trans_le hl) hprime
        ((mem_fullWindow (by positivity : 0 ≤ grid n + grid n / 8)).mp hq).1
    have h := envelope_bound ha.le hn' (c n)
    rw [hz, Complex.ofReal_zero, sub_zero] at h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · intro ht hs
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨n,hn,hx,hh⟩ := hits ht N
    have h : ‖J (grid n) (c n)‖ ^ 2 < 1 / 2 := hN n hn
    nlinarith [hit hx (c n) hh]

/-- Even a crossing of a vanishing threshold on a subsequence suffices. -/
theorem shrinking (c : ℕ → ℝ) :
    (∀ N : ℕ, ∃ n ≥ N, envelope n < ‖J (grid n) (c n)‖) ↔ Twins := by
  constructor
  · intro h B
    obtain ⟨N,hN⟩ := eventually_atTop.1 (grid_top.eventually (eventually_gt_atTop
      (max 16 (B : ℝ))))
    obtain ⟨n,hn,hg⟩ := h (max N 1)
    obtain ⟨ha,hb⟩ := max_lt_iff.mp (hN n (le_trans (le_max_left _ _) hn))
    have hx : 0 < grid n := by linarith
    have hw : ∃ p ∈ window (grid n), p + 2 ∈ window (grid n) := by
      by_contra hh
      have he := envelope_bound ha.le (show 0 < n by omega) (c n)
      rw [count_cases.2 hh, Complex.ofReal_zero, sub_zero] at he
      exact (not_lt_of_ge he) hg
    obtain ⟨p,hp,hq⟩ := hw
    obtain ⟨hprime,hl,_⟩ := (mem_fullWindow (by positivity : 0 ≤ grid n + grid n / 8)).mp hp
    exact ⟨p,by exact_mod_cast hb.trans_le hl,hprime,
      ((mem_fullWindow (by positivity : 0 ≤ grid n + grid n / 8)).mp hq).1⟩
  · intro ht N
    obtain ⟨K,hK⟩ := eventually_atTop.1 (envelope_sum.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨n,hn,hx,hh⟩ := hits ht (max N K)
    obtain ⟨hN,hk⟩ := max_le_iff.mp hn
    have he : envelope n ^ 2 < 1 / 2 := hK n hk
    exact ⟨n,hN,by nlinarith [hit hx (c n) hh]⟩

theorem thirteen :
    (¬ Summable (fun n => ‖J (grid n) 13‖ ^ 2)) ↔
      ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime :=
  divergence_iff (fun _ => 13)

end RiemannResearch.Analysis.TwinMellinWindow.ResidueMask.Spacing
