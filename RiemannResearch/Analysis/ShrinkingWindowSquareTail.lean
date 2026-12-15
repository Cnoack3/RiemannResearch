import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.Analysis.MicroscopicCrowding
import RiemannResearch.Analysis.MicroscopicMomentEnvelope
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Tactic

/-!
# Exponentially small square tails in arbitrarily short zero windows

The Jensen disk estimate and the fourth moment control wider windows.
Subdivision gives a factor of the window width even when the width is
smaller than every fixed inverse power of the height. The starts are taken
in the full dyadic interval, including windows crossing the upper endpoint.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.VerticalDisk

/-- Square above a cap. The maximum is taken after squaring. -/
def excessSquare (M h t : ℝ) : ℝ :=
  max ((Ncount t (t + h) : ℝ)^2 - M^2) 0

theorem excessSquare_nonneg (M h t : ℝ) : 0 ≤ excessSquare M h t := le_max_right _ _

theorem excessSquare_integrable (M : ℝ) {a b h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (excessSquare M h) volume a b := by
  let f := fun t => (Ncount t (t + h) : ℝ)^2 - M^2
  have hi : IntervalIntegrable f volume a b :=
    (fullCount_integrable 0 ha hab hh).sub intervalIntegrable_const
  have he : excessSquare M h = fun t => (1 / 2 : ℝ) * (f t + |f t|) := by
    funext t
    change max (f t) 0 = _
    rcases le_total 0 (f t) with ht|ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring
  rw [he]
  exact (hi.add hi.abs).const_mul _

/-- Superadditivity on disjoint subintervals. No spacing information is used. -/
theorem excessSquare_subdivide (M t : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    (∑ j ∈ Finset.range m, excessSquare M h (t + j * h)) ≤ excessSquare M (m * h) t := by
  induction m with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
      (excessSquare_nonneg M ((0 : ℕ) * h) t)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    have hm : 0 ≤ (m : ℝ) * h := by positivity
    simp only [excessSquare, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    rw [Ncount_add (le_add_of_nonneg_right hm) (le_add_of_nonneg_right hh), Nat.cast_add]
    have hx : 0 ≤ (Ncount t (t + m * h) : ℝ) := Nat.cast_nonneg _
    have hy : 0 ≤ (Ncount (t + m * h) (t + m * h + h) : ℝ) := Nat.cast_nonneg _
    simp only [max_def]
    split_ifs <;> nlinarith

/-- Integrate a packed subdivision over a slightly wider range of starts.
Translation of each slot covers the full original range. -/
theorem excessSquare_pack (M : ℝ) {T h H : ℝ} (hh : 0 ≤ h) (hHT : H ≤ T)
    (m : ℕ) (hm : m * h ≤ H) :
    (m : ℝ) * (∫ t in T..2 * T, excessSquare M h t) ≤
      ∫ t in T - H..2 * T, excessSquare M H t := by
  have hH : 0 ≤ H := le_trans (by positivity) hm
  have ha : 0 ≤ T - H := by linarith
  have hab : T - H ≤ 2 * T := by linarith
  let S := Finset.range m
  let f := fun (j : ℕ) (t : ℝ) => excessSquare M h (t + j * h)
  have hs (j : ℕ) (_ : j ∈ S) : IntervalIntegrable (f j) volume (T - H) (2 * T) := by
    have hp : 0 ≤ (j : ℝ) * h := by positivity
    simpa only [add_sub_cancel_right] using (excessSquare_integrable M (by linarith : 0 ≤ T - H + j * h)
      (by linarith : T - H + j * h ≤ 2 * T + j * h) hh).comp_add_right ((j : ℝ) * h)
  have hsi : IntervalIntegrable (fun t => ∑ j ∈ S, f j t) volume (T - H) (2 * T) := by
    rw [show (fun t => ∑ j ∈ S, f j t) = ∑ j ∈ S, f j by funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum S hs
  have hslot (j : ℕ) (hj : j ∈ S) :
      (∫ t in T..2 * T, excessSquare M h t) ≤ ∫ t in T - H..2 * T, f j t := by
    have hp : 0 ≤ (j : ℝ) * h := by positivity
    have hle := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hj).le : (j : ℝ) ≤ m) hh).trans hm
    unfold f
    rw [intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Eventually.of_forall (excessSquare_nonneg M h)
    · exact excessSquare_integrable M (by linarith) (by linarith) hh
  have hsum := Finset.sum_le_sum hslot
  rw [Finset.sum_const, nsmul_eq_mul, show S.card = m from Finset.card_range m,
    ← intervalIntegral.integral_finsetSum hs] at hsum
  refine hsum.trans (intervalIntegral.integral_mono_on hab hsi
    (excessSquare_integrable M ha hab hH) ?_)
  intro t _
  apply (excessSquare_subdivide M t hh m).trans
  exact max_le_max (sub_le_sub
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (Ncount_mono le_rfl (by linarith))) 2) le_rfl) le_rfl

private theorem tail_at_cost (x M a c : ℝ) (hc : 0 ≤ c) (h : M < x → 1 ≤ c)
    (hx : 0 ≤ x) :
    max (x^2 - M^2) 0 ≤ Real.exp (-a) * x^4 + Real.exp a * c := by
  have h1 : 0 ≤ Real.exp (-a) * x^4 := by positivity
  have h2 : 0 ≤ Real.exp a * c := by positivity
  refine max_le ?_ (add_nonneg h1 h2)
  by_cases hs : x ≤ M
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ hx hs 2)).trans (add_nonneg h1 h2)
  apply (sub_le_self _ (sq_nonneg M)).trans
  rcases le_total (x^2) (Real.exp a) with hl|hl
  · exact le_add_of_nonneg_of_le h1
      (hl.trans (le_mul_of_one_le_right (Real.exp_pos _).le (h (lt_of_not_ge hs))))
  · apply le_add_of_le_of_nonneg _ h2
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg x)).trans_eq (by ring)

/-- The cap level may grow all the way to any fixed multiple of log log U.
The width cap 32/log U is fixed independently of the level. -/
theorem interior_excessSquare {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log U) → ∀ H : ℝ, 0 ≤ H → H ≤ 32 / Real.log U →
      (∫ t in U / 2 + 1..U - 1, excessSquare (31000 * k) H t) ≤ C * U * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨D, hD, hc⟩ := microscopic_crowding hB
  obtain ⟨F, hF, h4⟩ := dyadic_block_moments 2
  refine ⟨weight 4 32 + F + D, by have := weight_nonneg 4 32; positivity, ?_⟩
  filter_upwards [hc, h4 32 (by decide), eventually_ge_atTop (8 : ℝ)] with U hc h4 hu
  intro k hk hbk H hH hw
  have hab : U / 2 + 1 ≤ U - 1 := by linarith
  have hu0 : 0 < U := by linarith
  have hl := Real.log_pos (by linarith : 1 < U)
  have hkw : H ≤ k / Real.log U := hw.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hk) hl.le)
  obtain ⟨hi, hcost, hupper⟩ := hc k (by omega) hbk
  let y := fun t => (Ncount t (t + H) : ℝ)
  have hy : IntervalIntegrable (fun t => y t ^ 4) volume (U / 2 + 1) (U - 1) :=
    fullCount_integrable 2 (by linarith) hab hH
  have hq : (∫ t in U / 2 + 1..U - 1, y t ^ 4) ≤ (weight 4 32 + F) * U := by
    have hbound := h4 H hH (by simpa only [Nat.cast_ofNat] using hw)
    refine le_trans ?_ hbound
    apply intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
    · exact Eventually.of_forall (fun t => show 0 ≤ (Ncount t (t + H) : ℝ)^4 from by positivity)
    · exact fullCount_integrable 2 (by linarith) (by linarith) hH
  let a := (k : ℝ) / 4
  refine (intervalIntegral.integral_mono_on hab
    (excessSquare_integrable _ (by linarith) hab hH)
    ((hy.const_mul (Real.exp (-a))).add (hi.const_mul (Real.exp a))) ?_).trans ?_
  · intro t ht
    exact tail_at_cost (y t) (31000 * k) a _ (cost_nonneg U k t)
      (hupper t ht H hkw) (Nat.cast_nonneg _)
  rw [intervalIntegral.integral_add (hy.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hcost (Real.exp_pos _).le)).trans
  have he : Real.exp a * Real.exp (-(k : ℝ) / 2) = Real.exp (-(k : ℝ) / 4) := by
    rw [← Real.exp_add]; congr 1; unfold a; ring
  rw [show -a = -(k : ℝ) / 4 by unfold a; ring]
  linear_combination D * U * he

/-- A full dyadic block enlarged to include every width-H start that
can see a point of the block. -/
theorem enlarged_excessSquare {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) → ∀ H : ℝ, 0 < H → H ≤ 1 →
      H ≤ 32 / Real.log (3 * T) →
      (∫ t in T - H..2 * T, excessSquare (31000 * k) H t) ≤ C * T * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨C, hC, hmain⟩ := interior_excessSquare hB
  obtain ⟨U, hU⟩ := eventually_atTop.mp hmain
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop (24 : ℝ)] with T hu ht
  intro k hk hbk H hH h1 hw
  let M := 31000 * (k : ℝ)
  let E := Real.exp (-(k : ℝ) / 4)
  have ht0 : 0 < T := by linarith
  have slab (V a b : ℝ) (hl : T ≤ V) (hu' : V ≤ 3 * T) (ha : V / 2 + 1 ≤ a)
      (hab : a ≤ b) (hb : b ≤ V - 1) :
      (∫ t in a..b, excessSquare M H t) ≤ C * V * E := by
    have hlk := Real.log_le_log (Real.log_pos (show 1 < T by linarith))
      (Real.log_le_log ht0 hl)
    have hw' := hw.trans (div_le_div_of_nonneg_left (by norm_num)
      (Real.log_pos (show 1 < V by linarith)) (Real.log_le_log (by linarith) hu'))
    refine le_trans ?_ (hU V (hu.trans hl) k hk
      (hbk.trans (mul_le_mul_of_nonneg_left hlk hB.le)) H hH.le hw')
    apply intervalIntegral.integral_mono_interval ha hab hb
    · exact Eventually.of_forall (excessSquare_nonneg M H)
    · exact excessSquare_integrable M (by linarith) (by linarith) hH.le
  have wide : (∫ t in T - H..2 * T, excessSquare M H t) ≤ 4 * C * T * E := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (excessSquare_integrable M (by linarith : 0 ≤ T - H)
        (by linarith : T - H ≤ 4 * T / 3) hH.le)
      (excessSquare_integrable M (by linarith) (by linarith) hH.le)]
    exact (add_le_add (slab (3 * T / 2) (T - H) (4 * T / 3) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith))
      (slab (5 * T / 2) (4 * T / 3) (2 * T) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))).trans_eq (by ring)
  exact wide

/-- Uniform linear dependence on the width ratio. The same constant and
height threshold work for every positive ratio through one. -/
theorem shrinking_excessSquare {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) → ∀ H : ℝ, 0 < H → H ≤ 1 →
      H ≤ 32 / Real.log (3 * T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∫ t in T..2 * T, excessSquare (31000 * k) (r * H) t) ≤
        C * T * r * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨C, hC, hmain⟩ := enlarged_excessSquare hB
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hmain, eventually_ge_atTop (24 : ℝ)] with T hmain ht
  intro k hk hbk H hH h1 hw r hr hr1
  let M := 31000 * (k : ℝ)
  have wide := hmain k hk hbk H hH h1 hw
  let m := ⌊1 / r⌋₊
  have hm := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 1 / r))
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hr, one_mul]; exact hr1)
  have hm2 : 1 ≤ 2 * r * (m : ℝ) := by
    have hlt : 1 < ((m : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith only [hlt, mul_le_mul_of_nonneg_right hm' hr.le]
  have hpack := excessSquare_pack M (mul_pos hr hH).le (by linarith : H ≤ T) m
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left hH.le hm)
  have hi : 0 ≤ (∫ t in T..2 * T, excessSquare M (r * H) t) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => excessSquare_nonneg _ _ t)
  apply (le_mul_of_one_le_left hi hm2).trans
  rw [mul_assoc (2 * r)]
  exact (mul_le_mul_of_nonneg_left (hpack.trans wide) (by positivity : 0 ≤ 2 * r)).trans_eq
    (by ring)

/-- A single integer cutoff for both the binary and adjacent-gap estimates. -/
theorem exists_tail_cutoff {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ k : ℕ, 32 ≤ k ∧ (k : ℝ) ≤ 33 - 4 * Real.log d ∧ Real.exp (-(k : ℝ) / 4) ≤ d := by
  have hl := Real.log_nonpos hd.le hd1
  let k := ⌈32 - 4 * Real.log d⌉₊
  have hk : 32 - 4 * Real.log d ≤ (k : ℝ) := Nat.le_ceil _
  have hk0 : 32 ≤ k := by exact_mod_cast (by linarith : (32 : ℝ) ≤ k)
  have hk1 : (k : ℝ) < 32 - 4 * Real.log d + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨k, hk0, by linarith,
    (Real.exp_le_exp.mpr (by linarith : -(k : ℝ) / 4 ≤ Real.log d)).trans_eq (Real.exp_log hd)⟩

/-- info: 'RiemannResearch.Analysis.VerticalDisk.shrinking_excessSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shrinking_excessSquare

end RiemannResearch.Analysis.VerticalDisk
