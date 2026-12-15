import RiemannResearch.Analysis.ConreyBaluyotSquareRootStrip
import RiemannResearch.Analysis.MicroscopicCrowding
import RiemannResearch.Analysis.MollifiedVerticalDisk
import RiemannResearch.Analysis.ActualSelbergOne
import Mathlib.Tactic

/-!
# Exponential crowding through the full disk range

Normalize the exterior count by k before adding it to the cost.
This pays for the widening exterior pulse without halving the
exponential rate. The vertical propagation estimate controls the rim.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate FZInterval ConreyBaluyot

theorem strip_disk_bound {T C : ℝ} (ht : 8 ≤ T) {k : ℕ} (hk : 2 ≤ k)
    (hr : 12 * ((k:ℝ) / Real.log T) ≤ 1/8) (hC : 1 ≤ C)
    (he : gridEnergy T k 2 ≤ C * T * Real.exp (-(k:ℝ))) :
    IntervalIntegrable (diskCost T k) volume (T/2+1) (T-1) ∧
    (∫ t in T/2+1..T-1, diskCost T k t) ≤ (5*C+1) * T * Real.exp (-(k:ℝ)) := by
  have hl := Real.log_pos (show 1 < T by linarith)
  have ht0 : 0 < T := by linarith
  have hc0 : 0 < C := by linarith
  have hab : T/2+1 ≤ T-1 := by linarith
  have hy : 1 ≤ movingScale T 2 := by
    rw [movingScale, Real.one_le_exp_iff]
    push_cast
    linarith
  obtain ⟨hc,hcirc⟩ := rim_bound ht hk hy hr hC he
  have h0 : ContinuousOn (fun t => ‖err T k 0 t‖^2) (inner T) :=
    ((err_continuous ht k).norm.pow 2).comp (f := fun t => (0,t)) (by fun_prop)
      (fun _ h => ⟨Metric.mem_closedBall_self (by norm_num),h⟩)
  have hi : IntervalIntegrable (fun t => ‖err T k 0 t‖^2) volume (T/2+1) (T-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact h0
  have hj : IntervalIntegrable (rim T k) volume (T/2+1) (T-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc
  unfold diskCost
  refine ⟨(hi.const_mul _).add (hj.const_mul _), ?_⟩
  rw [intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hline := (line_restrict ht k 0 (by simp) rfl).trans he
  apply (add_le_add (mul_le_mul_of_nonneg_left hline (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hcirc (Real.exp_pos _).le)).trans
  rw [← mul_assoc (Real.exp _), ← Real.exp_add]
  have hh : Real.exp (-12290*(k:ℝ) + 12288*k) ≤ Real.exp (-(k:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (C+1)*T by positivity)]

def stripCost (T : ℝ) (k : ℕ) (t : ℝ) :=
  diskCost T k t + (k:ℝ)⁻¹ * exterior T (k / Real.log T) t

theorem stripCost_nonneg (T : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ stripCost T k t :=
  add_nonneg (diskCost_nonneg _ _ _) (mul_nonneg (by positivity) (exterior_nonneg _ _ _))

theorem strip_crowding :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ Real.log T / 96 →
      IntervalIntegrable (stripCost T k) volume (T/2+1) (T-1) ∧
      (∫ t in T/2+1..T-1, stripCost T k t) ≤ D * T * Real.exp (-(k:ℝ)) ∧
      ∀ t ∈ inner T, ∀ h : ℝ, h ≤ k/Real.log T →
        30001*(k:ℝ) < (Ncount t (t+h):ℝ) → 1 ≤ stripCost T k t := by
  obtain ⟨C,H,hC,_,hd⟩ := uniformSelbergDensity_one
  let B := 2 * (128 * Real.pi * 512) + 2704
  have hB : 1 ≤ B := by unfold B; linarith [Real.pi_pos]
  have hb0 := zero_lt_one.trans_le hB
  refine ⟨5*B+1+4*C,by positivity,?_⟩
  filter_upwards [squareRoot_strip_energy, eventually_ge_atTop (8:ℝ),
    eventually_ge_atTop H] with T he ht htH
  intro k hk hb
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha := div_pos hk0 hl
  have hr : 12 * ((k:ℝ) / Real.log T) ≤ 1/8 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith
  obtain ⟨hi, hh⟩ := strip_disk_bound ht hk hr hB (he k hk (by linarith))
  have hj := exterior_integrable T (k/Real.log T)
  have hm : IntervalIntegrable (exterior T (k/Real.log T)) volume (T/2+1) (T-1) :=
    hj.intervalIntegrable
  refine ⟨hi.add (hm.const_mul _),?_,?_⟩
  · have hd' := strictTail_of_selbergDensity T C 1 (k/Real.log T) ht0
      ⟨ha.le, by linarith⟩ (hd T htH)
    rw [show -(1*Real.log T)*((k:ℝ)/Real.log T) = -(k:ℝ) by field_simp] at hd'
    unfold stripCost
    rw [intervalIntegral.integral_add hi (hm.const_mul _), intervalIntegral.integral_const_mul,
      add_mul (5*B+1), add_mul ((5*B+1)*T)]
    refine add_le_add hh ?_
    rw [intervalIntegral.integral_of_le (by linarith : T/2+1 ≤ T-1)]
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hj (Eventually.of_forall (exterior_nonneg _ _))) (by positivity)).trans ?_
    rw [integral_exterior T _ ha.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd'
      (by positivity : 0 ≤ 2*((k:ℝ)/Real.log T))) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans_eq ?_
    field_simp
    <;> ring
  · intro t hit h hwidth hn
    by_contra! hbad
    unfold stripCost at hbad
    have hg := good_disk_count ht hit hk hr (by
      linarith only [hbad, mul_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹)
        (exterior_nonneg T (k/Real.log T) t)])
    have hx : (k:ℝ)⁻¹ * exterior T (k/Real.log T) t < 1 := by
      linarith [diskCost_nonneg T k t]
    rw [inv_mul_lt_iff₀ hk0, mul_one] at hx
    linarith only [window_le_disk_add_exterior ht hit hk hr hwidth, hg, hx, hn]

#print axioms strip_crowding

end RiemannResearch.Analysis.VerticalDisk
