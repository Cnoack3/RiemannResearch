import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.FMZMovingEdgeMass
import RiemannResearch.Analysis.FMZMovingRightLine
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The logarithmic prime windows on the moving right edge

The only prime input is stated on finite sets of conductors with their
actual von Mangoldt weights. The dyadic sum includes exact resonances.
See SignedHorizontalTransferSlopeTwo.md for the short-interval argument
from Montgomery and Vaughan, The large sieve, Theorem 2, equation (1.12).
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.ZeroOrdinate

/-- Required only when exp(u/2) log T exceeds T. The radius may extend
past u, in which case the condition is just a long-range mass estimate. -/
def LogPrimeWindows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ 2 * Real.log T →
    T < Real.exp (u/2) * Real.log T → ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ,
      (∀ k ∈ s, |u - Real.log k| ≤ r) →
        ∑ k ∈ s, (Λ k : ℝ) / k ≤ C * r

theorem edgeCoeff_le_logWeight {c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    edgeCoeff c k ≤ (Λ k : ℝ) / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [edgeCoeff]
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  rw [edgeCoeff,div_eq_mul_inv,← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hc)) ArithmeticFunction.vonMangoldt_nonneg

/-- A radius r costs at most 4C per doubling, including the entire core
at radius 1/T. The condition at zero gap uses the length bound only. -/
theorem finite_edge_layers {T A B u c C : ℝ} (hT : 0 < T) (hAB : |B - A| ≤ 2 * T)
    (hc : 1 ≤ c) (hC : 0 < C)
    (hw : ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ, (∀ k ∈ s, |u - Real.log k| ≤ r) →
      ∑ k ∈ s, (Λ k : ℝ) / k ≤ C * r)
    (n : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, |u - Real.log k| ≤ 2^n/T) :
    ∑ k ∈ s, edgeCoeff c k * ‖finitePhaseKernel A B (u - Real.log k)‖ ≤
      4 * C * (n+1:ℝ) := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero] at hs
    calc
      _ ≤ ∑ k ∈ s, (Λ k : ℝ) / k * (2 * T) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul (edgeCoeff_le_logWeight hc k)
          ((norm_finitePhaseKernel_le_abs_length A B _).trans hAB)
          (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ ≤ C * (1/T) * (2 * T) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw _ le_rfl s hs) (by positivity)
      _ ≤ _ := by push_cast; field_simp; linarith
  | succ n ih =>
    let r : ℝ := 2^n / T
    have hr : 0 < r := by dsimp [r]; positivity
    have hsr : 1/T ≤ r := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hT.le
    let p := fun k : ℕ => |u - Real.log k| ≤ r
    have hnear := ih (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
    have hfar : (∑ k ∈ s.filter (fun k => ¬p k),
        edgeCoeff c k * ‖finitePhaseKernel A B (u - Real.log k)‖) ≤ 4 * C := by
      let t := s.filter (fun k => ¬p k)
      have ht (k) (hk : k ∈ t) : |u - Real.log k| ≤ 2*r := by
        have hh := hs k (Finset.mem_filter.mp hk).1
        rw [pow_succ] at hh
        exact hh.trans_eq (by dsimp [r]; ring)
      have hm := hw (2*r) (hsr.trans (by linarith)) t ht
      calc
        _ ≤ ∑ k ∈ t, (Λ k : ℝ) / k * (2/r) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : r < |u - Real.log k| := lt_of_not_ge (Finset.mem_filter.mp hk).2
          have hh := norm_finitePhaseKernel_le (abs_pos.mp (hr.trans hk')) A B
          exact mul_le_mul (edgeCoeff_le_logWeight hc k)
            (hh.trans (div_le_div_of_nonneg_left (by norm_num) hr hk'.le))
            (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        _ ≤ C * (2*r) * (2/r) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by field_simp; ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    push_cast
    linarith only [hnear,hfar]

/-- Choose the final radius beyond the entire logarithmic frequency band. -/
theorem enough_edge_layers {T : ℝ} (_hT : 1 ≤ Real.log T) (hp : 0 < T) :
    2 * Real.log T ≤ 2 ^ ⌈4 * Real.log T⌉₊ / T := by
  let n := ⌈4 * Real.log T⌉₊
  have hn : 4 * Real.log T ≤ (n:ℝ) := Nat.le_ceil _
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have h₁ : T*T ≤ (2:ℝ)^n := by
    calc
      _ = Real.exp (Real.log T + Real.log T) := by rw [Real.exp_add, Real.exp_log hp]
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by
        linarith only [hn,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)])
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have h₂ : 2 * Real.log T ≤ T := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < T/2 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right h₂ hp.le).trans h₁)

/-- A sharp right-side norm from a short-interval arithmetic estimate.
The part outside the last radius only uses the unconditional total mass. -/
theorem moving_right_of_log_windows {T u A B C : ℝ}
    (hp : 0 < T) (hL : 1 ≤ Real.log T) (hu : 1 ≤ u) (hu' : u ≤ 2 * Real.log T)
    (hAB : |B - A| ≤ 2 * T) (hC : 0 < C)
    (hw : ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ, (∀ k ∈ s, |u - Real.log k| ≤ r) →
      ∑ k ∈ s, (Λ k : ℝ) / k ≤ C * r) :
    ‖movingRightLine (1+1/u) A B u‖ ≤ Real.exp 1 * (24*C+20) * T * Real.log T := by
  let c := 1+1/u
  let n := ⌈4 * Real.log T⌉₊
  let L := Real.log T
  let f := fun k : ℕ => (edgeCoeff c k : ℂ) * finitePhaseKernel A B (u - Real.log k)
  have hu0 : 0 < u := by linarith
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hu0]
  have hl : 0 < L := by dsimp [L]; linarith
  have hn : (n:ℝ)+1 ≤ 6*L := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log T by positivity)
    dsimp [n,L]; linarith
  have hf (k : ℕ) : ‖f k‖ = edgeCoeff c k * ‖finitePhaseKernel A B (u-Real.log k)‖ := by
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeCoeff_nonneg _ _)]
  have hs : Summable f := by
    apply ((summable_edgeCoeff hc).mul_right |B - A|).of_norm_bounded
    intro k
    rw [hf]
    exact mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le_abs_length _ _ _)
      (edgeCoeff_nonneg _ _)
  have hsum : ‖∑' k, f k‖ ≤ (24*C+20)*L := by
    apply (norm_tsum_le_tsum_norm hs.norm).trans
    apply hs.norm.tsum_le_of_sum_le
    intro s
    let p := fun k : ℕ => |u - Real.log k| ≤ 2^n/T
    have hnear := finite_edge_layers hp hAB hc.le hC hw n (s.filter p)
      (fun _ hk => (Finset.mem_filter.mp hk).2)
    have hfar : (∑ k ∈ s.filter (fun k => ¬p k), ‖f k‖) ≤ 20 * L := by
      calc
        _ ≤ ∑ k ∈ s.filter (fun k => ¬p k), edgeCoeff c k * (1/L) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : 2*L < |u-Real.log k| := (enough_edge_layers hL hp).trans_lt
            (lt_of_not_ge (Finset.mem_filter.mp hk).2)
          rw [hf]
          apply mul_le_mul_of_nonneg_left _ (edgeCoeff_nonneg _ _)
          have hd : 0 < |u-Real.log k| := by linarith
          exact (norm_finitePhaseKernel_le (abs_pos.mp hd) A B).trans
            ((div_le_div_iff₀ hd hl).mpr (by linarith))
        _ ≤ (2*u*(1+2*u)) * (1/L) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (((summable_edgeCoeff hc).sum_le_tsum _
            (fun k _ => edgeCoeff_nonneg _ _)).trans (moving_edge_mass_le hu)) (by positivity)
        _ ≤ 20 * L := by
          rw [← mul_div_assoc, mul_one,div_le_iff₀ hl]
          change u ≤ 2 * L at hu'
          change 1 ≤ L at hL
          exact (mul_le_mul (by linarith : 2 * u ≤ 4 * L) (by linarith : 1+2*u ≤ 5*L)
            (by positivity) (by positivity)).trans_eq (by ring)
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    have hns : (∑ k ∈ s.filter p, ‖f k‖) ≤ 4*C*((n:ℝ)+1) := by
      simp_rw [hf]
      exact hnear
    linarith only [hns,hfar,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4*C)]
  have hex : Real.exp (u*(c-1/2)) ≤ Real.exp 1*T := by
    rw [show u*(c-1/2) = 1 + u/2 by dsimp [c]; field_simp; ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr (show u/2 ≤ Real.log T by linarith)).trans_eq (Real.exp_log hp)
  rw [movingRightLine_eq_series hc,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply (mul_le_mul ((div_le_self (Real.exp_pos _).le
    (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi)).trans hex) hsum
      (norm_nonneg _) (by positivity)).trans_eq
  dsimp [L]
  ring

end RiemannResearch.Analysis.ZeroOrdinate
