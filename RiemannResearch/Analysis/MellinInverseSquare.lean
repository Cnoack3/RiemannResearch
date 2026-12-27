import Lean.Util.CollectAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.MellinWindowMajority
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Inverse-square detection in full Mellin windows

Source: user-supplied "Lower bounds for prime pairs in Mellin windows",
Sections 1 and 2, for the target and the role of gap four.
Here two exponential tilts separate gap four from all other errors.
The resulting equivalence leaves cofinal lower bounds open.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

/-- A direct upper-tail estimate for any tilt t ≥ 1. -/
theorem majority_tilt_general {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 1 ≤ t)
    (d : ℕ) : majority d r ≤ ((t^2 * r + (1-r)) / t)^d := by
  have ht' : 0 < t := by linarith
  have hr1 := sub_nonneg.mpr hr'
  rw [div_pow, le_div_iff₀ (by positivity : 0 < t^d), mul_comm, add_pow]
  unfold majority
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hj
    have h : t^d ≤ (t^2)^j := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht hj.le
    simp only [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_right h
    positivity
  · rw [mul_zero]
    positivity

/-- Geometry before specifying the integer gap. -/
theorem relative_coordinates {X p q : ℝ} (hx : 0 < X) (hp : X ≤ p)
    (hpq : p ≤ q) (hq : q ≤ X + X / 8) :
    8 / 9 * (q-p) ≤ X * (Real.log q - Real.log p) ∧
    X * (Real.log q - Real.log p) ≤ q-p := by
  have hp' := hx.trans_le hp
  have hq' := hp'.trans_le hpq
  have hu := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  have hl := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hq'.ne' hp'.ne'] at hu
  rw [Real.log_div hp'.ne' hq'.ne'] at hl
  have h₁ := (le_div_iff₀ hp').mp (show 1 + (Real.log q - Real.log p) ≤ q / p from
    by linarith)
  have h₂ := (le_div_iff₀ hq').mp (show 1 + (Real.log p - Real.log q) ≤ p / q from
    by linarith)
  have ha := sub_nonneg.mpr (Real.log_le_log hp' hpq)
  constructor
  · linarith only [h₂, mul_le_mul_of_nonneg_right hq ha]
  · linarith only [h₁, mul_le_mul_of_nonneg_right hp ha]

/-- Gap four gains a linear margin in the distance to the right endpoint of the window. -/
theorem gapFour_endpoint_coordinate {Y p q : ℝ}
    (hY : 0 < Y) (hp : Y ≤ p) (hq : q = p + 4) :
    (256 / 81 : ℝ) * (9 * Y / 8 - q) ≤
      Y * (Y * (Real.log q - Real.log p) - 32 / 9) := by
  have hp' : 0 < p := hY.trans_le hp
  have hq' : 0 < q := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hp'.ne' hq'.ne'] at hlog
  have hs : 1 + (Real.log p - Real.log q) ≤ p / q := by linarith
  have hc := (le_div_iff₀ hq').mp hs
  have ht : 4 / q ≤ Real.log q - Real.log p := by
    apply (div_le_iff₀ hq').mpr
    nlinarith only [hc, hq]
  calc
    _ ≤ Y * (Y * (4 / q) - 32 / 9) := by
      field_simp [hq'.ne']
      nlinarith only [sq_nonneg (9 * Y - 8 * q)]
    _ ≤ _ := by gcongr

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.gapFour_endpoint_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gapFour_endpoint_coordinate

theorem four_envelope {u : ℝ} (hl : 32 / 9 ≤ u) (hu : u ≤ 4) (d : ℕ) :
    majority d (response u) ≤ (1 / 6 : ℝ)^d := by
  let v := Real.pi / 2 * (u-2)
  have h₁ : 7 / 9 * Real.pi ≤ v := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  have h₂ : v ≤ Real.pi := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h₁
  have hs : |Real.sinc v| ≤ 2 / 7 := by
    rw [Real.sinc_of_ne_zero hv.ne', abs_div, abs_of_pos hv, div_le_iff₀ hv]
    have h := Real.abs_sin_sub_sin_le v Real.pi
    rw [Real.sin_pi, sub_zero, abs_of_nonpos (sub_nonpos.mpr h₂)] at h
    linarith only [h,h₁]
  have hb : response u ≤ (2 / 7 : ℝ)^4 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hs 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc v ^ 4)] at he
    exact he
  refine (majority_tilt_general (response_nonneg u) (response_le_one u)
    (by norm_num : (1:ℝ) ≤ 12) d).trans ?_
  apply pow_le_pow_left₀ (by linarith [response_nonneg u])
  linarith only [hb]

theorem distant_envelope {u : ℝ} (hu : 10 / 3 ≤ |u-2|) (d : ℕ) :
    majority d (response u) ≤ (1 / 12 : ℝ)^d := by
  let v := Real.pi / 2 * (u-2)
  have hv : 5 ≤ |v| := by
    unfold v
    rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    linarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le]
  have hv' : 0 < |v| := by linarith
  have hs : |Real.sinc v| ≤ 1 / 5 := by
    rw [Real.sinc_of_ne_zero (abs_pos.mp hv'), abs_div, div_le_iff₀ hv']
    linarith only [Real.abs_sin_le_one v,hv]
  have hb : response u ≤ (1 / 5 : ℝ)^4 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hs 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc v ^ 4)] at he
    exact he
  refine (majority_tilt_general (response_nonneg u) (response_le_one u)
    (by norm_num : (1:ℝ) ≤ 24) d).trans ?_
  apply pow_le_pow_left₀ (by linarith [response_nonneg u])
  linarith only [hb]


/-- Summing the inverse-square distant-gap envelope on a lattice, with its endpoint term.
Taking scale 6 covers all integer distances; scale 3 covers the even distances. -/
theorem distant_gap_lattice_sum {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    1 + ∑ j ∈ Finset.range N, (a / (a + (j : ℝ) + 1))^(2*d) ≤
      1 + a - a^2 / (a + (N : ℝ)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
    apply le_of_eq; field_simp [ha.ne']; ring
  | succ n ih =>
    let t : ℝ := a + (n : ℝ)
    have ht : 0 < t := by dsimp [t]; positivity
    have hu : 0 < t + 1 := by positivity
    have hx : a / (t + 1) ≤ 1 := by
      apply (div_le_one hu).2
      dsimp [t]
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
    have hp : (a / (t + 1))^(2*d) ≤ (a / (t + 1))^2 :=
      pow_le_pow_of_le_one (div_nonneg ha.le hu.le) hx (by omega)
    have hrem : a^2/t - a^2/(t+1) - (a/(t+1))^2 = a^2/(t*(t+1)^2) := by
      field_simp [ht.ne', hu.ne']; ring
    have hs : (a / (t+1))^(2*d) ≤ a^2/t - a^2/(t+1) := by
      linarith only [hp, hrem, (by positivity : 0 ≤ a^2/(t*(t+1)^2))]
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc a (n : ℝ) 1]
    change 1 + (_ + (a/(t+1))^(2*d)) ≤ 1 + a - a^2/(t+1)
    change 1 + _ ≤ 1 + a - a^2/t at ih
    linarith only [ih, hs]

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.distant_gap_lattice_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distant_gap_lattice_sum

/-- Non-twin response bound keeping the exceptional gap on just one site per row. -/
theorem nontwin_envelope {X : ℝ} (hx : 2 < X) {p q : ℕ}
    (hp : p ∈ fullWindow X (X / 8)) (hq : q ∈ fullWindow X (X / 8))
    (hn : q ≠ p + 2) (d : ℕ) :
    majority d (pairValue X p q) ≤
      (if q = p + 4 then (1 / 6 : ℝ)^d else 0) + (1 / 12 : ℝ)^d := by
  have hx' : 0 < X := by linarith
  obtain ⟨hp₀,hp₁,hp₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
  obtain ⟨hq₀,hq₁,hq₂⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq
  have ho : Odd p := hp₀.odd_of_ne_two (by rintro rfl; norm_num at hp₁; linarith)
  have ho' : Odd q := hq₀.odd_of_ne_two (by rintro rfl; norm_num at hq₁; linarith)
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := ho'
  split
  · rename_i h4
    have he : (q:ℝ) = p + 4 := by exact_mod_cast h4
    have hg := relative_coordinates hx' hp₁ (by linarith : (p:ℝ) ≤ q) hq₂
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    unfold pairValue
    exact four_envelope (by linarith) (by linarith) d
  · rename_i h4
    rw [zero_add]
    by_cases he : p = q
    · rw [← he]
      have hz : pairValue X p p = 0 := by
        unfold pairValue response
        rw [sub_self, mul_zero, show Real.pi / 2 * (0-2) = -Real.pi by ring,
          Real.sinc_of_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero), Real.sin_neg,
          Real.sin_pi]
        norm_num
      rw [hz]
      refine (majority_tilt_general le_rfl (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (1:ℝ) ≤ 12) d).trans ?_
      norm_num
    apply distant_envelope
    rcases lt_or_gt_of_ne he with h|h
    · have h6 : (p:ℝ) + 6 ≤ q := by exact_mod_cast (show p + 6 ≤ q by omega)
      have hg := relative_coordinates hx' hp₁ (by linarith : (p:ℝ) ≤ q) hq₂
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : (q:ℝ) + 2 ≤ p := by exact_mod_cast (show q + 2 ≤ p by omega)
      have hg := relative_coordinates hx' hq₁ (by linarith : (q:ℝ) ≤ p) hp₂
      exact le_trans (by linarith) (neg_le_abs _)

/-- The whole weighted energy in a twin-free window, with no prime number theorem. -/
theorem inverse_square_leakage {X : ℝ} (hx : 2 < X)
    (hn : ¬ ∃ p ∈ fullWindow X (X / 8), p + 2 ∈ fullWindow X (X / 8)) (d : ℕ) :
    majorityEnergy (fullWindow X (X / 8)) X d ≤
      2 * X * (2 * Real.log X)^2 * (1 / 6 : ℝ)^d +
      (2 * X)^2 * (2 * Real.log X)^2 * (1 / 12 : ℝ)^d := by
  let P := fullWindow X (X / 8)
  let L := 2 * Real.log X
  have hx' : 0 < X := by linarith
  have hc : (P.card : ℝ) ≤ 2 * X :=
    (fullWindow_card hx'.le (by positivity)).trans (by linarith)
  have hl (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p ∧ Real.log p ≤ L := by
    obtain ⟨_,ha,hb⟩ := (mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hp
    have hp' : (p:ℝ) ≤ X^2 := by nlinarith
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (hx'.trans_le ha) hp'
  have hrow (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, Real.log p * Real.log q * majority d (pairValue X p q)) ≤
      L^2 * ((1 / 6 : ℝ)^d + 2 * X * (1 / 12 : ℝ)^d) := by
    calc
      _ ≤ ∑ q ∈ P, L^2 * ((if q = p + 4 then (1 / 6 : ℝ)^d else 0) +
          (1 / 12 : ℝ)^d) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hs := nontwin_envelope hx hp hq (by rintro rfl; exact hn ⟨p,hp,hq⟩) d
        refine (mul_le_mul_of_nonneg_left hs (mul_nonneg (hl p hp).1 (hl q hq).1)).trans ?_
        apply mul_le_mul_of_nonneg_right
        · rw [sq]
          exact mul_le_mul (hl p hp).2 (hl q hq).2 (hl q hq).1 ((hl p hp).1.trans (hl p hp).2)
        · split <;> positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply add_le_add _ (mul_le_mul_of_nonneg_right hc (by positivity))
        split <;> first | exact le_rfl | positivity
  have hb := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ L^2 * ((1 / 6 : ℝ)^d + 2 * X * (1 / 12 : ℝ)^d))).trans ?_)
  unfold L
  exact le_of_eq (by ring)


/-- Explicit simultaneous budgets for the exceptional site and the background. -/
theorem inverse_square_budget {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (hd : 42 / 25 * Real.log X ≤ d) :
    2 * X * (2 * Real.log X)^2 * (1 / 6 : ℝ)^d +
    (2 * X)^2 * (2 * Real.log X)^2 * (1 / 12 : ℝ)^d < 1 / X^2 := by
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hlog : Real.log (2 * Real.log X) ≤ Real.log X / 500 := by
    have hu := Real.log_le_sub_one_of_pos (show 0 < Real.log X / 1000 by positivity)
    rw [Real.log_div hl'.ne' (by norm_num)] at hu
    rw [Real.log_mul (by norm_num) hl'.ne']
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]
  have hl6 : 34 / 19 ≤ Real.log 6 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hl12 : 12 / 5 ≤ Real.log 12 := by
    rw [show (12:ℝ) = 2 * 6 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hn : 0 ≤ (d : ℝ) := by positivity
  have h6 : 4 * X^3 * (2 * Real.log X)^2 < (6 : ℝ)^d := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul
      (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    linarith only [hl,hd,hlog,mul_le_mul_of_nonneg_left hl6 hn,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h12 : 8 * X^4 * (2 * Real.log X)^2 < (12 : ℝ)^d := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul
      (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    linarith only [hl,hd,hlog,mul_le_mul_of_nonneg_left hl12 hn,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have ha : 2 * X * (2 * Real.log X)^2 * (1 / 6 : ℝ)^d < 1 / (2 * X^2) := by
    rw [one_div (6:ℝ), inv_pow, ← div_eq_mul_inv,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h6]
  have hb : (2 * X)^2 * (2 * Real.log X)^2 * (1 / 12 : ℝ)^d < 1 / (2 * X^2) := by
    rw [one_div (12:ℝ), inv_pow, ← div_eq_mul_inv,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h12]
  exact (add_lt_add ha hb).trans_eq (by ring)

/-- A single twin gives a uniform lower bound at every odd degree. -/
theorem majority_single_twin {X : ℝ} (hx : 2 < X) {d : ℕ} (hd : Odd d)
    {p : ℕ} (hp : p ∈ fullWindow X (X / 8)) (hq : p + 2 ∈ fullWindow X (X / 8)) :
    Real.log X ^ 2 * (43 / 128) ≤ majorityEnergy (fullWindow X (X / 8)) X d := by
  let P := fullWindow X (X / 8)
  have hx' : 0 < X := by linarith
  have hw : PrimeWindow X (1 / 8) P := by
    intro n hn
    rw [show X * (1 + 1/8) = X + X / 8 by ring]
    exact (mem_fullWindow (by positivity)).mp hn
  have hl := Real.log_nonneg (by linarith : 1 ≤ X)
  have hlog (n : ℕ) (hn : n ∈ P) := Real.log_le_log hx' (hw n hn).2.1
  have hb : 43 / 128 ≤ majority d (pairValue X p (p + 2)) := by
    have ha := majority_error hd (r := pairValue X p (p + 2)) (a := 1) (δ := 7/64)
      (response_nonneg _) (response_le_one _) (Or.inr rfl) (by
        have h1 : pairValue X p (p + 2) ≤ 1 := response_le_one _
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith only [twin_loss hw hx' hp hq])
    have hc : ((1+3*(7/64))/2 : ℝ)^d ≤ 85/128 := by
      obtain ⟨m,rfl⟩ := hd
      rw [pow_succ]
      have hh : ((1+3*(7/64))/2 : ℝ)^(2*m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    linarith [(abs_le.mp ha).1]
  have hn (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) :
      0 ≤ Real.log i * Real.log j * majority d (pairValue X i j) :=
    mul_nonneg (mul_nonneg (hl.trans (hlog i hi)) (hl.trans (hlog j hj)))
      (majority_tilt (response_nonneg _) (response_le_one _) d).1
  unfold majorityEnergy
  refine le_trans ?_ (Finset.single_le_sum (fun i hi => Finset.sum_nonneg (hn i hi)) hp)
  refine le_trans ?_ (Finset.single_le_sum (hn p hp) hq)
  rw [sq]
  exact mul_le_mul (mul_le_mul (hlog p hp) (hlog _ hq) hl (hl.trans (hlog p hp)))
    hb (by norm_num) (mul_nonneg (hl.trans (hlog p hp)) (hl.trans (hlog _ hq)))

/-- Finite threshold with an explicit (deliberately large) size condition. -/
theorem inverse_square_detection {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (ho : Odd d) (hd : 42 / 25 * Real.log X ≤ d) :
    1 / X^2 ≤ majorityEnergy (fullWindow X (X / 8)) X d ↔
      ∃ p ∈ fullWindow X (X / 8), p + 2 ∈ fullWindow X (X / 8) := by
  constructor
  · intro he
    by_contra hn
    exact (not_lt_of_ge he) ((inverse_square_leakage hx hn d).trans_lt
      (inverse_square_budget hx hl hd))
  · rintro ⟨p,hp,hq⟩
    refine le_trans ?_ (majority_single_twin hx ho hp hq)
    exact le_trans (show 1 / X^2 ≤ 1 by
      rw [div_le_iff₀ (by nlinarith : 0 < X^2)]
      nlinarith) (by nlinarith)

/-- The logarithmic schedule at slope 1.687. No arithmetic lower bound is assumed. -/
theorem eventually_inverse_square (D : ℝ → ℕ) (ho : ∀ᶠ x in atTop, Odd (D x))
    (hs : Tendsto (fun x => (D x : ℝ) / Real.log x) atTop (𝓝 (1687 / 1000 : ℝ))) :
    ∀ᶠ X in atTop, 1 / X^2 ≤ majorityEnergy (fullWindow X (X / 8)) X (D X) ↔
      ∃ p ∈ fullWindow X (X / 8), p + 2 ∈ fullWindow X (X / 8) := by
  filter_upwards [eventually_gt_atTop (2:ℝ), ho, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1000000), hs.eventually_const_le
      (by norm_num : (42 / 25 : ℝ) < 1687 / 1000)] with X hx hd hl hh
  exact inverse_square_detection hx hl hd ((le_div_iff₀ (by linarith : 0 < Real.log X)).mp hh)

/-- The unbounded-window lower bound is equivalent to the twin prime conjecture. -/
theorem unbounded_iff_inverse_square (D : ℝ → ℕ) (ho : ∀ᶠ x in atTop, Odd (D x))
    (hs : Tendsto (fun x => (D x : ℝ) / Real.log x) atTop (𝓝 (1687 / 1000 : ℝ))) :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime) ↔
    ∀ A : ℝ, ∃ X : ℝ, A < X ∧
      1 / X^2 ≤ majorityEnergy (fullWindow X (X / 8)) X (D X) := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (eventually_inverse_square D ho hs)
  constructor
  · intro h A
    obtain ⟨B,hB⟩ := exists_nat_gt (max A (max U 16))
    obtain ⟨p,hp,hp',hq⟩ := h B
    have h₀ := hB.trans (show (B:ℝ) < p by exact_mod_cast hp)
    obtain ⟨ha,h₁⟩ := max_lt_iff.mp h₀
    obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
    refine ⟨p,ha,(hU p hu.le).mpr ⟨p,?_,?_⟩⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hp',le_rfl,by linarith⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hq,by push_cast; linarith,by push_cast; linarith⟩
  · intro h B
    obtain ⟨X,hX,he⟩ := h (max B U)
    obtain ⟨hb,hu⟩ := max_lt_iff.mp hX
    obtain ⟨p,hp,hq⟩ := (hU X hu.le).mp he
    have hx : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg B) hb
    have hw := (mem_fullWindow (by positivity : 0 ≤ X + X / 8) (p := p)).mp hp
    exact ⟨p,by exact_mod_cast hb.trans_le hw.2.1,hw.1,
      ((mem_fullWindow (by positivity : 0 ≤ X + X / 8)).mp hq).1⟩

/-- The real weight w may be the product of the two Selberg weights.
The test only uses membership in the finite set P of primes in the window. -/
def quarterResidual (I P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, w n ^ 2 * ((if n ∈ P then 4 else 0) - 1) *
    ((if n + 2 ∈ P then 4 else 0) - 1)

/-- The uncentered part of the exact quarter-density expansion. -/
def quarterMain (I P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  4 * (∑ n ∈ I, if n ∈ P then w n ^ 2 else 0) +
  4 * (∑ n ∈ I, if n + 2 ∈ P then w n ^ 2 else 0) -
  ∑ n ∈ I, w n ^ 2

theorem quarter_identity (I P : Finset ℕ) (w : ℕ → ℝ) :
    quarterMain I P w + quarterResidual I P w =
      16 * ∑ n ∈ I, if n ∈ P ∧ n + 2 ∈ P then w n ^ 2 else 0 := by
  unfold quarterMain quarterResidual
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n ∈ P <;> by_cases hq : n + 2 ∈ P <;> simp [hp,hq] <;> ring

/-- A strict signed inequality suffices with no asymptotic error at the crossing. -/
theorem inverse_square_of_quarter {X : ℝ} (hx : 2 < X) (hl : 1000000 ≤ Real.log X)
    {d : ℕ} (ho : Odd d) (hd : 42 / 25 * Real.log X ≤ d)
    (I : Finset ℕ) (w : ℕ → ℝ)
    (h : -quarterMain I (fullWindow X (X / 8)) w <
        quarterResidual I (fullWindow X (X / 8)) w) :
    1 / X^2 ≤ majorityEnergy (fullWindow X (X / 8)) X d := by
  apply (inverse_square_detection hx hl ho hd).mpr
  by_contra hn
  have hz := quarter_identity I (fullWindow X (X / 8)) w
  have he (n : ℕ) : ¬ (n ∈ fullWindow X (X / 8) ∧ n + 2 ∈ fullWindow X (X / 8)) :=
    fun h' => hn ⟨n,h'.1,h'.2⟩
  simp [he] at hz
  linarith

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.quarter_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_identity

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.inverse_square_of_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_square_of_quarter

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.inverse_square_leakage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_square_leakage

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majority_single_twin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_single_twin

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.inverse_square_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_square_detection

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.unbounded_iff_inverse_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_iff_inverse_square

theorem gapFour_tail_algebra {a t r : ℝ}
    (ha : 0 ≤ a) (ha₅ : 5*a ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hr : 0 ≤ r) (h : r ≤ a*t^4) :
    r*(1-r) ≤ a*(1-a)*t^3 := by
  have hp (n : ℕ) : t^n ≤ 1 := pow_le_one₀ ht ht₁
  have hm : a*t^4 ≤ a := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr (hp 4))]
  have hg : 0 ≤ 1-a*(1+t+t^2+t^3+t^4) := by
    nlinarith only [ha₅, mul_nonneg ha (sub_nonneg.mpr ht₁),
      mul_nonneg ha (sub_nonneg.mpr (hp 2)), mul_nonneg ha (sub_nonneg.mpr (hp 3)),
      mul_nonneg ha (sub_nonneg.mpr (hp 4))]
  have hj : 0 ≤ 1-r-a*t^4 := by linarith
  have hf : 0 ≤ a*t^3*(1-t)*(1-a*(1+t+t^2+t^3+t^4)) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha (pow_nonneg ht 3)) (sub_nonneg.mpr ht₁)) hg
  nlinarith only [hf, mul_nonneg (sub_nonneg.mpr h) hj]

theorem gapFour_endpoint_log_budget {Y h u ell : ℝ} (hY : 0 < Y)
    (hc : (256/81 : ℝ)*h ≤ Y*(u-32/9))
    (hl : (3/4 : ℝ)*(u-32/9) ≤ ell) :
    (64/27 : ℝ)*h/Y ≤ ell := by
  apply (div_le_iff₀ hY).2
  nlinarith only [hc, mul_nonneg hY.le (sub_nonneg.mpr hl)]

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.gapFour_tail_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gapFour_tail_algebra

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.gapFour_endpoint_log_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gapFour_endpoint_log_budget

theorem gapFour_endpoint_variance {Y h u : ℝ} (hY : 0 < Y)
    (hl : 32/9 ≤ u) (hu : u ≤ 4)
    (hc : (256/81 : ℝ)*h ≤ Y*(u-32/9)) :
    response u * (1-response u) ≤
      response (32/9) * (1-response (32/9)) *
        Real.exp (-2*((64/27 : ℝ)*h/Y)) := by
  let a : ℝ := Real.pi / 2 * (32/9 - 2)
  let v : ℝ := Real.pi / 2 * (u - 2)
  let t : ℝ := a / v
  have ha : 2 < a := by dsimp [a]; linarith [Real.pi_gt_three]
  have ha₀ : 0 < a := by linarith
  have haπ : Real.pi / 2 ≤ a := by dsimp [a]; linarith [Real.pi_pos]
  have hav : a ≤ v := by
    dsimp [a, v]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hl 2) (half_pos Real.pi_pos).le
  have hv : 0 < v := ha₀.trans_le hav
  have hvπ : v ≤ Real.pi := by
    dsimp [v]
    linarith only [mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le]
  have ht : 0 ≤ t := (div_pos ha₀ hv).le
  have ht₁ : t ≤ 1 := (div_le_one hv).2 hav
  have hs : Real.sin v ≤ Real.sin a := by
    have hs' : Real.sin (Real.pi - v) ≤ Real.sin (Real.pi - a) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
    simpa only [Real.sin_pi_sub] using hs'
  have hs₀ : 0 ≤ Real.sinc v := by
    rw [Real.sinc_of_ne_zero hv.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.le hvπ) hv.le
  have hs₁ : Real.sinc v ≤ Real.sinc a * t := by
    rw [Real.sinc_of_ne_zero hv.ne', Real.sinc_of_ne_zero ha₀.ne']
    calc
      _ ≤ Real.sin a / v := div_le_div_of_nonneg_right hs hv.le
      _ = _ := by dsimp [t]; field_simp
  have hr : response u ≤ response (32/9) * t^4 := by
    change Real.sinc v ^ 4 ≤ Real.sinc a ^ 4 * t^4
    rw [← mul_pow]
    exact pow_le_pow_left₀ hs₀ hs₁ 4
  have hs₂ : |Real.sinc a| ≤ 1/2 := by
    rw [Real.sinc_of_ne_zero ha₀.ne', abs_div, abs_of_pos ha₀, div_le_iff₀ ha₀]
    linarith only [ha, Real.abs_sin_le_one a]
  have h₅ : 5 * response (32/9) ≤ 1 := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) hs₂ 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc a ^ 4)] at hx
    change 5 * Real.sinc a ^ 4 ≤ 1
    linarith only [hx]
  have htlin : t - 1 ≤ -(u-32/9)/2 := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hv).mpr
    have he : v - a = Real.pi / 2 * (u - 32/9) := by dsimp [v,a]; ring
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hvπ)]
  have hb := gapFour_endpoint_log_budget hY hc (le_refl _)
  have he : t^3 ≤ Real.exp (-2*((64/27 : ℝ)*h/Y)) := by
    have ht' : t ≤ Real.exp (t-1) := by linarith only [Real.add_one_le_exp (t-1)]
    refine (pow_le_pow_left₀ ht ht' 3).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [htlin, hb]
  exact (gapFour_tail_algebra (response_nonneg _) h₅ ht ht₁ (response_nonneg _) hr).trans
    (mul_le_mul_of_nonneg_left he
      (mul_nonneg (response_nonneg _) (sub_nonneg.mpr (response_le_one _))))

theorem gapFour_window_variance {Y p q : ℝ}
    (hY : 0 < Y) (hp : Y ≤ p) (hq : q = p + 4) (hU : q ≤ Y + Y/8) :
    let u := Y * (Real.log q - Real.log p)
    response u * (1-response u) ≤
      response (32/9) * (1-response (32/9)) *
        Real.exp (-2*((64/27 : ℝ)*(9*Y/8-q)/Y)) := by
  obtain ⟨hl,hu⟩ := relative_coordinates hY hp (by linarith : p ≤ q) hU
  refine gapFour_endpoint_variance hY ?_ ?_ (gapFour_endpoint_coordinate hY hp hq)
  · linarith only [hl,hq]
  · linarith only [hu,hq]

end RiemannResearch.Analysis.TwinMellinWindow

end

#print axioms RiemannResearch.Analysis.TwinMellinWindow.gapFour_endpoint_variance
#print axioms RiemannResearch.Analysis.TwinMellinWindow.gapFour_window_variance

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.gapFour_endpoint_variance,
      ``RiemannResearch.Analysis.TwinMellinWindow.gapFour_window_variance] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
