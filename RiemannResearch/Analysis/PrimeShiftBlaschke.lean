import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-!
# Exact removal of low prime starts at zero log-frequency

Source: user-provided prime-shift question. The finite Blaschke factors
are evaluated on the grid r_p = p/(p+2) of the unsquared zeta Gram.
The rank expansion is a finite telescoping identity. The nonvanishing
of arbitrarily high coefficients is left as a separate arithmetic input.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.PrimeShift

/-- The Möbius factor has its zero at the j-th grid point. -/
def factor (j : ℕ) (r : ℝ) := (r - ratio j) / (1 - ratio j * r)

theorem factor_one (j : ℕ) : factor j 1 = 1 := by
  have h : ratio j < 1 := (div_lt_one (by positivity : 0 < (j:ℝ)+2)).mpr (by linarith)
  rw [factor, mul_one, div_self (sub_pos.mpr h).ne']

theorem factor_grid (j p : ℕ) :
    factor j (ratio p) = ((p:ℝ)-j) / (p+j+2:ℝ) := by
  have h : 0 < 1 - (j:ℝ) / (j+2:ℝ) * ((p:ℝ) / (p+2:ℝ)) := by
    rw [div_mul_div_comm, sub_pos, div_lt_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) j]
  unfold factor ratio
  rw [div_eq_div_iff h.ne' (by positivity)]
  field_simp
  ring

def blade : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, r => blade n r * factor (n+1) r

theorem blade_one (N : ℕ) : blade N 1 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [blade, factor_one, ih, mul_one]

theorem blade_step (n p : ℕ) :
    blade (n+1) (ratio p) =
      blade n (ratio p) * (((p:ℝ)-n-1)/(p+n+3:ℝ)) := by
  rw [blade, factor_grid]
  push_cast
  ring

theorem blade_kills {p N : ℕ} (hp : 0 < p) (hle : p ≤ N) :
    blade N (ratio p) = 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [blade]
    rcases (show p ≤ N ∨ p = N+1 by omega) with h | h
    · rw [ih h, zero_mul]
    · subst p
      simp [factor]

theorem blade_positive {p N : ℕ} (hlt : N < p) : 0 < blade N (ratio p) := by
  induction N with
  | zero => simp [blade]
  | succ N ih =>
    rw [blade, factor_grid]
    exact mul_pos (ih (by omega)) (div_pos (sub_pos.mpr (by exact_mod_cast hlt)) (by positivity))

theorem blade_nonneg {p : ℕ} (hp : 0 < p) (N : ℕ) : 0 ≤ blade N (ratio p) := by
  rcases le_or_gt p N with h | h
  · exact (blade_kills hp h).ge
  · exact (blade_positive h).le

/-- Mellin samples after N factors. At N = 0 these are the original moments. -/
def mode (X N k : ℕ) :=
  ∑ p ∈ starts X, weight p * ratio p ^ k * blade N (ratio p)

theorem mode_zero (X k : ℕ) : mode X 0 k = (response X (-(k:ℂ))).re := by
  rw [mellin, Complex.ofReal_re]
  simp [mode, moment, blade]

theorem mode_nonneg (X N k : ℕ) : 0 ≤ mode X N k := by
  refine sum_nonneg fun p hp => ?_
  exact mul_nonneg (by unfold weight ratio; positivity)
    (blade_nonneg ((mem_starts X p).mp hp).1.1.pos N)

theorem mode_iff (X N k : ℕ) :
    mode X N k ≠ 0 ↔ ∃ p ∈ starts X, N < p := by
  unfold mode
  constructor
  · intro h
    by_contra! he
    apply h
    refine sum_eq_zero fun p hp => ?_
    rw [blade_kills ((mem_starts X p).mp hp).1.1.pos (he p hp), mul_zero]
  · rintro ⟨p,hp,h⟩
    refine ne_of_gt (sum_pos' ?_ ⟨p,hp,?_⟩)
    · intro n hn
      exact mul_nonneg (by unfold weight ratio; positivity)
        (blade_nonneg ((mem_starts X n).mp hn).1.1.pos N)
    · have hn := ((mem_starts X p).mp hp).1.1.pos
      exact mul_pos (by unfold weight ratio; positivity) (blade_positive h)

def coeff (n : ℕ) : ℝ := (2*n+3:ℝ) * ((n:ℝ)^2 + 3*n + 1)

def rest (n p : ℕ) : ℝ :=
  blade n (ratio p) * ((p:ℝ)+n+2) * (p+(n:ℝ)*(n+2))

theorem rest_step (n p : ℕ) :
    rest n p - rest (n+1) p = coeff n * blade n (ratio p) := by
  unfold rest coeff
  rw [blade_step]
  push_cast
  field_simp
  ring

def modeTail (X N : ℕ) := ∑ p ∈ starts X, weight p * rest N p

theorem rank_modes_partial (X N : ℕ) :
    (∑ n ∈ range N, coeff n * mode X n 0) + modeTail X N = ((C X).rank : ℝ) := by
  induction N with
  | zero =>
    rw [rank_commutator, rank_shift, sum_range_zero, zero_add]
    have h : modeTail X 0 = ∑ _p ∈ starts X, (1:ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      have hp' := ((mem_starts X p).mp hp).1.1.pos
      simp [rest, blade, weight]
      field_simp
    simp [h]
  | succ N ih =>
    rw [sum_range_succ, add_assoc]
    refine Eq.trans ?_ ih
    congr 1
    rw [mode, mul_sum, modeTail, modeTail, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [pow_zero]
    linear_combination -(weight p) * rest_step N p

theorem rank_modes (X : ℕ) :
    (∑ n ∈ range X, coeff n * mode X n 0) = ((C X).rank : ℝ) := by
  have h : modeTail X X = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨ht,hx⟩ := (mem_starts X p).mp hp
    simp [rest, blade_kills ht.1.pos (show p ≤ X by omega)]
  simpa only [h, add_zero] using rank_modes_partial X X

theorem modes_dyadic (k : ℕ) :
    (∀ N : ℕ, ∃ X, mode X N k ≠ 0) ↔
      (∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2^j)) := by
  rw [← dyadic_iff, unbounded_iff]
  constructor
  · intro h N
    obtain ⟨X,hX⟩ := h N
    obtain ⟨p,hp,hle⟩ := (mode_iff X N k).mp hX
    exact ⟨p,hle,((mem_starts X p).mp hp).1⟩
  · intro h N
    obtain ⟨p,hp,ht⟩ := h N
    exact ⟨p+2,(mode_iff _ _ _).mpr ⟨p,(mem_starts _ _).mpr ⟨ht,le_rfl⟩,hp⟩⟩

/-- Resolvent between two successive Mellin sample sequences. -/
def buffer (X N k : ℕ) := ∑ p ∈ starts X,
  weight p * ratio p ^ k * blade N (ratio p) / (1 - ratio (N+1) * ratio p)

theorem denom_pos {p : ℕ} (hp : 0 < p) (N : ℕ) :
    0 < 1 - ratio (N+1) * ratio p := by
  obtain ⟨h,h'⟩ := ratio_mem hp
  obtain ⟨a,a'⟩ := ratio_mem (Nat.succ_pos N)
  exact sub_pos.mpr ((mul_lt_of_lt_one_left h a').trans h')

theorem mode_in (X N k : ℕ) :
    mode X N k = buffer X N k - ratio (N+1) * buffer X N (k+1) := by
  rw [mode, buffer, buffer, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := denom_pos ((mem_starts X p).mp hp).1.1.pos N
  rw [pow_succ]
  field_simp

theorem mode_out (X N k : ℕ) :
    mode X (N+1) k = buffer X N (k+1) - ratio (N+1) * buffer X N k := by
  rw [mode, buffer, buffer, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_succ, blade, factor]
  ring

theorem energy_drop (X N K : ℕ) :
    (∑ k ∈ range K, (mode X N k)^2) - (∑ k ∈ range K, (mode X (N+1) k)^2) =
      (1 - ratio (N+1)^2) * (buffer X N 0 ^ 2 - buffer X N K ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, add_sub_add_comm, ih,
      mode_in X N K, mode_out X N K]
    ring

theorem energy_le (X N K : ℕ) :
    (∑ k ∈ range K, (mode X N k)^2) ≤
      ∑ k ∈ range K, (response X (-(k:ℂ))).re^2 := by
  induction N with
  | zero => simp only [mode_zero, le_refl]
  | succ N ih =>
    refine le_trans ?_ ih
    rw [← sub_nonneg, energy_drop]
    have h0 : 0 ≤ buffer X N K := by
      refine sum_nonneg fun p hp => ?_
      have h := ((mem_starts X p).mp hp).1.1.pos
      exact div_nonneg (mul_nonneg (by unfold weight ratio; positivity)
        (blade_nonneg h N)) (denom_pos h N).le
    have h1 : buffer X N K ≤ buffer X N 0 := by
      refine sum_le_sum fun p hp => ?_
      have h := ((mem_starts X p).mp hp).1.1.pos
      obtain ⟨a,b⟩ := ratio_mem h
      rw [pow_zero]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ a.le b.le)
            (by unfold weight; positivity)) (blade_nonneg h N)) (denom_pos h N).le
    obtain ⟨a,b⟩ := ratio_mem (Nat.succ_pos N)
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ a.le b.le))
      (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 2))

/-- A bound on the omitted multiplier, uniform in the entire section. -/
theorem blade_bound {p N : ℕ} (hp : 0 < p) {D : ℝ}
    (hD : (p : ℝ) + N + 2 ≤ D) :
    blade N (ratio p) ≤ Real.exp (-((N:ℝ)*(N+3))/D) := by
  induction N with
  | zero => simp [blade]
  | succ n ih =>
    push_cast at hD
    have hp' : 0 < (p:ℝ) := by positivity
    have hd : 0 < D := by linarith
    have h := ih (by linarith)
    have hf : ((p:ℝ)-n-1) / (p+n+3:ℝ) ≤ Real.exp (-(2*n+4:ℝ)/D) := by
      apply le_trans _ (Real.add_one_le_exp _)
      have he : ((p:ℝ)-n-1) / (p+n+3:ℝ) =
          1 - (2*n+4:ℝ)/(p+n+3:ℝ) := by field_simp; ring
      rw [he, neg_div]
      linarith [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*n+4 by positivity)
        (show (0:ℝ) < p+n+3 by positivity) (show (p:ℝ)+n+3 ≤ D by linarith)]
    rw [blade_step]
    refine (mul_le_mul_of_nonneg_left hf (blade_nonneg hp n)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    push_cast
    apply le_of_eq
    congr 1
    ring

theorem rest_nonneg {p : ℕ} (hp : 0 < p) (N : ℕ) : 0 ≤ weight p * rest N p := by
  have h := blade_nonneg hp N
  unfold rest weight
  positivity

def errorCap (X N : ℕ) : ℝ :=
  2*((N:ℝ)+3) * Real.exp (-((N:ℝ)*(N+3))/((X:ℝ)+N+2))

theorem rest_upper {X p : ℕ} (hp : p ∈ starts X) (N : ℕ) :
    weight p * rest N p ≤ errorCap X N := by
  obtain ⟨ht,hpX⟩ := (mem_starts X p).mp hp
  have h := ht.1.pos
  have h' : 0 < (p:ℝ) := by positivity
  rcases le_or_gt p N with hl | hl
  · rw [rest, blade_kills h hl, zero_mul, zero_mul, mul_zero]
    unfold errorCap
    positivity
  have hn : (N:ℝ) < p := by exact_mod_cast hl
  have hx : (p:ℝ) ≤ X := by exact_mod_cast (show p ≤ X by omega)
  have h1 : ((p:ℝ)+N+2)/(p+2:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : ((p:ℝ)+N*(N+2:ℝ))/p ≤ (N:ℝ)+3 := by
    rw [div_le_iff₀ h']
    nlinarith [mul_le_mul_of_nonneg_right hn.le (show (0:ℝ) ≤ N+2 by positivity)]
  have he : weight p * rest N p =
      (((p:ℝ)+N+2)/(p+2:ℝ) * (((p:ℝ)+N*(N+2:ℝ))/p)) * blade N (ratio p) := by
    unfold weight rest
    field_simp
  rw [he, errorCap]
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
    (blade_bound h (by linarith)) (blade_nonneg h N) (by positivity)

theorem modeTail_bound (X N : ℕ) :
    0 ≤ modeTail X N ∧ modeTail X N ≤ X * errorCap X N := by
  constructor
  · exact sum_nonneg fun p hp => rest_nonneg ((mem_starts X p).mp hp).1.1.pos N
  · have h : (starts X).card ≤ X := by
      refine le_trans (card_le_card (t := range X) ?_) (card_range X).le
      intro p hp
      have hx := ((mem_starts X p).mp hp).2
      exact mem_range.mpr (by omega)
    have g := sum_le_sum (s := starts X) fun _ hp => rest_upper hp N
    rw [sum_const, nsmul_eq_mul] at g
    exact g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (by unfold errorCap; positivity))

theorem rank_resolution {X N : ℕ} (h : X * errorCap X N < 1 / 2) :
    |((C X).rank : ℝ) - ∑ n ∈ range N, coeff n * mode X n 0| < 1 / 2 := by
  obtain ⟨ha,hb⟩ := modeTail_bound X N
  rw [← rank_modes_partial X N, add_sub_cancel_left, abs_of_nonneg ha]
  exact hb.trans_lt h

end RiemannResearch.Analysis.PrimeShift
