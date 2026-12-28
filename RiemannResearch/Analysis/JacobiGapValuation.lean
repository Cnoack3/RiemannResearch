import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Local divisibility and the second difference of a logarithmic height

Source: user's question on Jacobi packets and the arithmetic tensor method.
The comparison of local multiplicity and logarithmic size is motivated by
OpenAI, The extended Riemann hypothesis for Dedekind zeta functions,
11 December 2026, introduction (Vandermonde comparison), openai/math.
This is a separate finite identity. For a pair of odd sites at distance
2k we test k-1, k+1 and twice subtract the test at k. At k=1 the zero
entry belongs to every local kernel.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.JacobiGap

def hit (m d : ℕ) : ℝ := if m ∣ d then 1 else 0

def height (H : ℕ) := ∑ m ∈ Icc 1 H, Λ m

def value (H d : ℕ) := ∑ m ∈ Icc 1 H, Λ m * hit m d

theorem value_zero (H : ℕ) : value H 0 = height H := by
  simp [value,hit,height]

theorem value_pos {H d : ℕ} (hd : 0 < d) (hu : d ≤ H) :
    value H d = Real.log d := by
  have he : (Icc 1 H).filter (fun m => m ∣ d) = d.divisors := by
    ext m
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hd.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd,(Nat.le_of_dvd hd h.1).trans hu⟩,h.1⟩⟩
  simp only [value,hit,mul_ite,mul_one,mul_zero,← sum_filter,he,vonMangoldt_sum]

def diff (m k : ℕ) := hit m (k - 1) + hit m (k + 1) - 2 * hit m k

def charge (H k : ℕ) := ∑ m ∈ Icc 1 H, Λ m * diff m k

theorem charge_eq (H k : ℕ) :
    charge H k = value H (k - 1) + value H (k + 1) - 2 * value H k := by
  unfold charge value
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold diff
  ring

def jumpWeight (H : ℕ) := height H + Real.log 2

theorem charge_one {H : ℕ} (hh : 2 ≤ H) : charge H 1 = jumpWeight H := by
  rw [charge_eq,Nat.sub_self,value_zero,value_pos (by decide : 0 < 1 + 1) hh,
    value_pos (by decide : 0 < 1) (by omega)]
  norm_num [jumpWeight]

def grad (j : ℕ) := Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)
def loss (j : ℕ) := grad j - grad (j + 1)

theorem grad_pos (j : ℕ) : 0 < grad j :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

theorem loss_pos (j : ℕ) : 0 < loss j := by
  have h : ((j : ℝ) + 1) * (j + 1 + 2) < (j + 2 : ℝ) * (j + 1 + 1) := by
    nlinarith
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  unfold loss grad
  push_cast
  linarith

theorem charge_later {H j : ℕ} (hj : j + 3 ≤ H) :
    charge H (j + 2) = -loss j := by
  rw [charge_eq,value_pos (by omega) (by omega),value_pos (by omega) (by omega),
    value_pos (by omega) (by omega),show j + 2 - 1 = j + 1 by omega]
  unfold loss grad
  push_cast
  rw [show (j : ℝ) + 2 + 1 = j + 1 + 2 by ring,
    show (j : ℝ) + 1 + 1 = j + 2 by ring]
  ring

theorem loss_sum (K : ℕ) : (∑ j ∈ range K, loss j) = Real.log 2 - grad K := by
  induction K with
  | zero => simp [grad]
  | succ K ih => rw [sum_range_succ,ih,loss]; ring

/-- Row of the paired local tensor, with mask w(k) for the second site. -/
def localRow (K : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ range (K + 1), w (j + 1) * diff m (j + 1)

def score (H K : ℕ) (w : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 H, Λ m * localRow K w m

def defect (K : ℕ) (w : ℕ → ℝ) :=
  ∑ j ∈ range K, w (j + 2) * loss j

theorem local_global {H K : ℕ} (hh : K + 2 ≤ H) (w : ℕ → ℝ) :
    score H K w + defect K w = w 1 * jumpWeight H := by
  have he : score H K w = ∑ j ∈ range (K + 1), w (j + 1) * charge H (j + 1) := by
    unfold score localRow charge
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,sum_range_succ',show 0 + 1 = 1 by rfl,charge_one (by omega),add_right_comm]
  suffices (∑ j ∈ range K, w (j + 1 + 1) * charge H (j + 1 + 1)) = -defect K w by
    rw [this,neg_add_cancel,zero_add]
  unfold defect
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [charge_later (show j + 3 ≤ H by omega),mul_neg]

theorem defect_bounds {K : ℕ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    0 ≤ defect K w ∧ defect K w < Real.log 2 := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (hw _).1 (loss_pos j).le
  · have h : defect K w ≤ ∑ j ∈ range K, loss j :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (loss_pos j).le (hw _).2
    rw [loss_sum] at h
    exact h.trans_lt (sub_lt_self _ (grad_pos K))

theorem weight_gt {H : ℕ} (hh : 2 ≤ H) : Real.log 2 < jumpWeight H := by
  have h : Λ 2 ≤ height H :=
    single_le_sum (f := fun m : ℕ => Λ m) (fun _ _ => vonMangoldt_nonneg)
      (mem_Icc.mpr ⟨by decide,hh⟩)
  rw [vonMangoldt_apply_prime Nat.prime_two,Nat.cast_ofNat] at h
  exact lt_add_of_pos_left _ ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le h)

theorem row_sign {H K : ℕ} (hh : K + 2 ≤ H) {w : ℕ → ℝ}
    (hw : ∀ j, w j = 0 ∨ w j = 1) :
    0 < score H K w ↔ w 1 = 1 := by
  have he := local_global hh w
  have hd := defect_bounds (K := K) (w := w) (by
    intro j
    rcases hw j with h|h <;> rw [h] <;> norm_num)
  rcases hw 1 with h|h
  · rw [h,zero_mul] at he
    exact iff_of_false (by linarith [hd.1]) (by simp [h])
  · rw [h,one_mul] at he
    exact iff_of_true (by linarith [hd.2,weight_gt (show 2 ≤ H by omega)]) h

/-- A lower bound for the loss at every gap other than two. -/
theorem loss_lower (j : ℕ) : 1 / ((j : ℝ) + 2)^2 ≤ loss j := by
  let y : ℝ := j + 2
  have h1 : 0 < y - 1 := by unfold y; linarith [(Nat.cast_nonneg (α := ℝ) j)]
  have h2 : 0 < y := by linarith
  have h3 : 0 < y + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos h1 h3) (mul_pos h2 h2))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul h1.ne' h3.ne',
    Real.log_mul h2.ne' h2.ne',
    show (y - 1) * (y + 1) / (y * y) - 1 = -(1 / y^2) by field_simp; ring] at h
  unfold loss grad
  push_cast
  rw [show (j : ℝ) + 1 + 2 = y + 1 by unfold y; ring,
    show (j : ℝ) + 1 + 1 = y by unfold y; ring,
    show (j : ℝ) + 1 = y - 1 by unfold y; ring]
  change 1 / y^2 ≤ Real.log y - Real.log (y-1) - (Real.log (y+1) - Real.log y)
  linarith

def inverseEnergy (K : ℕ) (w : ℕ → ℝ) :=
  ∑ j ∈ range (K + 1), w (j + 1) * (1 / ((j : ℝ) + 1)^2)

theorem energy_nonneg {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    0 ≤ inverseEnergy K w :=
  sum_nonneg fun j _ => mul_nonneg (hw _) (by positivity)

theorem energy_le {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    inverseEnergy K w ≤ w 1 + defect K w := by
  unfold inverseEnergy defect
  rw [sum_range_succ',add_comm]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · simp
  · push_cast
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    exact mul_le_mul_of_nonneg_left (loss_lower j) (hw _)

run_cmd do
  for decl in [``value_pos,
      ``charge_one,
      ``charge_later,
      ``local_global,
      ``defect_bounds,
      ``row_sign,
      ``loss_lower,
      ``energy_le] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
