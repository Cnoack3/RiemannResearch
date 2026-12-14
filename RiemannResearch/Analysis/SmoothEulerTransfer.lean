import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.MangoldtLogWindows
import RiemannResearch.Analysis.FMZMovingRightLine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The prime side of the smooth dyadic transfer

The input kernel bound is the conclusion of two integrations by parts.
On every finite set the contribution of the next annulus decays geometrically.
The final theorem keeps the signed infinite series and the moving-line factor.
-/
noncomputable section
open Filter
open scoped ArithmeticFunction Topology BigOperators
namespace RiemannResearch.Analysis.ZeroOrdinate

/-- Moving Euler side for a kernel W of the logarithmic frequency gap. -/
def smoothEulerSide (u : ℝ) (W : ℝ → ℂ) : ℂ :=
  -((Real.exp (u * (1+1/u-1/2)) / (2*Real.pi) : ℝ) : ℂ) *
    ∑' k : ℕ, (edgeCoeff (1+1/u) k : ℂ) * W (u - Real.log k)

private theorem smooth_layers {T u A C : ℝ} (hp : 0 < T) (hu : 0 < u)
    (hC : 0 < C) (hA : 0 < A) (W : ℝ → ℂ)
    (hW : ∀ v : ℝ, ‖W v‖ ≤ A*T/(1+T*|v|)^2)
    (hw : ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ, (∀ k ∈ s, |u - Real.log k| ≤ r) →
      ∑ k ∈ s, (Λ k : ℝ) / k ≤ C*r)
    (n : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, |u - Real.log k| ≤ 2^n/T) :
    ∑ k ∈ s, edgeCoeff (1+1/u) k * ‖W (u - Real.log k)‖ ≤
      A*C*(5-4/(2:ℝ)^n) := by
  have hc : 1 ≤ 1+1/u := le_add_of_nonneg_right (by positivity)
  induction n generalizing s with
  | zero =>
    simp only [pow_zero] at hs
    calc
      _ ≤ ∑ k ∈ s, (Λ k : ℝ) / k * (A*T) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul (edgeCoeff_le_logWeight hc k)
          ((hW _).trans (div_le_self (by positivity)
            (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))))
          (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ ≤ C * (1/T) * (A*T) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw _ le_rfl s hs) (by positivity)
      _ = _ := by rw [pow_zero]; field_simp; ring
  | succ n ih =>
    let r : ℝ := 2^n/T
    have hr : 0 < r := by dsimp [r]; positivity
    have hsr : 1/T ≤ r := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hp.le
    let p := fun k : ℕ => |u - Real.log k| ≤ r
    have hnear := ih (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
    have hfar : (∑ k ∈ s.filter (fun k => ¬p k),
        edgeCoeff (1+1/u) k * ‖W (u-Real.log k)‖) ≤ A*C*(2/(2:ℝ)^n) := by
      let t := s.filter (fun k => ¬p k)
      have ht (k) (hk : k ∈ t) : |u - Real.log k| ≤ 2*r := by
        have hh := hs k (Finset.mem_filter.mp hk).1
        rw [pow_succ] at hh
        exact hh.trans_eq (by dsimp [r]; ring)
      have hm := hw (2*r) (hsr.trans (by linarith)) t ht
      calc
        _ ≤ ∑ k ∈ t, (Λ k : ℝ) / k * (A*T/((2:ℝ)^n)^2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : (2:ℝ)^n / T < |u-Real.log k| := lt_of_not_ge (Finset.mem_filter.mp hk).2
          have h₂ : (2:ℝ)^n ≤ 1+T*|u-Real.log k| := by
            linarith only [(div_lt_iff₀ hp).mp hk']
          exact mul_le_mul (edgeCoeff_le_logWeight hc k)
            ((hW _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) h₂ 2)))
            (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        _ ≤ C * (2*r) * (A*T/((2:ℝ)^n)^2) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by dsimp [r]; field_simp
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    exact (add_le_add hnear hfar).trans_eq (by rw [pow_succ]; ring)

theorem smoothEulerSide_bound (hΛ : MangoldtShortIntervals) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 2 * Real.log T ≤ u →
      ∀ W : ℝ → ℂ, (∀ v : ℝ, ‖W v‖ ≤ A*T/(1+T*|v|)^2) →
        ‖smoothEulerSide u W‖ ≤ K * Real.exp (u/2) := by
  obtain ⟨C,hC,hw⟩ := high_frequency_prime_windows hΛ
  refine ⟨Real.exp 1*(A*C*5), by positivity, ?_⟩
  filter_upwards [hw,eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with T ht hp hL
  intro u hu W hW
  have hu0 : 0 < u := by linarith
  have hq : T ≤ Real.exp (u/2) :=
    (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  have he : T < Real.exp (u/2) * Real.log T :=
    hq.trans_lt (lt_mul_of_one_lt_right (Real.exp_pos _) hL)
  let f := fun k : ℕ => (edgeCoeff (1+1/u) k:ℂ) * W (u-Real.log k)
  have hf (k) : ‖f k‖ = edgeCoeff (1+1/u) k * ‖W (u-Real.log k)‖ := by
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeCoeff_nonneg _ _)]
  have hc : 1 < 1+1/u := lt_add_of_pos_right _ (by positivity)
  have hs : Summable f := by
    apply ((summable_edgeCoeff hc).mul_right (A*T)).of_norm_bounded
    intro k
    rw [hf]
    exact mul_le_mul_of_nonneg_left ((hW _).trans
      (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))))
      (edgeCoeff_nonneg _ _)
  have hsum : ‖∑' k, f k‖ ≤ A*C*5 := by
    apply (norm_tsum_le_tsum_norm hs.norm).trans
    apply hs.norm.tsum_le_of_sum_le
    intro s
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    obtain ⟨n,hn⟩ := (hpow.eventually_gt_atTop ((∑ k ∈ s, |u-Real.log k|)*T)).exists
    have ht' (k) (hk : k ∈ s) : |u - Real.log k| ≤ 2^n/T := by
      apply (le_div_iff₀ hp).mpr
      exact (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j : ℕ => |u-Real.log j|) (fun _ _ => abs_nonneg _) hk)
        hp.le).trans hn.le
    simp_rw [hf]
    exact (smooth_layers hp hu0 hC hA W hW (ht u he) n s ht').trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  rw [smoothEulerSide,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply (mul_le_mul (div_le_self (Real.exp_pos _).le
    (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi)) hsum
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [show u*(1+1/u-1/2) = 1 + u/2 by field_simp; ring,Real.exp_add]
  ring

/-- The right side fits inside the T log T budget up to the larger
smooth endpoint. There is no assumption about the signs of its terms. -/
theorem smoothEulerSide_extended_band (hΛ : MangoldtShortIntervals) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 2 * Real.log T ≤ u →
      u ≤ 2 * Real.log T + 2 * Real.log (Real.log T) →
      ∀ W : ℝ → ℂ, (∀ v : ℝ, ‖W v‖ ≤ A*T/(1+T*|v|)^2) →
        ‖smoothEulerSide u W‖ ≤ K * T * Real.log T := by
  obtain ⟨K,hK,h⟩ := smoothEulerSide_bound hΛ hA
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro u hl hu W hW
  have he : Real.exp (u/2) ≤ T * Real.log T := by
    apply (Real.exp_le_exp.mpr (by linarith :
      u/2 ≤ Real.log T + Real.log (Real.log T))).trans_eq
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans hT),Real.exp_log (Real.log_pos hT)]
  exact (ht u hl W hW).trans ((mul_le_mul_of_nonneg_left he hK.le).trans_eq (mul_assoc _ _ _).symm)

#print axioms smoothEulerSide_extended_band
#print axioms smoothEulerSide_bound
end RiemannResearch.Analysis.ZeroOrdinate
