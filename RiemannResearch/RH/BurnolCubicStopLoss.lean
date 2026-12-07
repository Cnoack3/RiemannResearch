import RiemannResearch.RH.BurnolCubicMellinObstruction

/-!
# Squared stop-loss of the cubic Möbius residual

A fixed right zero forces polynomial growth of the squared stop-loss, even at
thresholds proportional to its own Mellin scale. A cofinal bounded stop-loss at
any fixed multiple of the square-root head scale suffices for RH.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

open RiemannResearch.RH.Pareto

/-- Squared excess above a threshold on the physical cubic interior. -/
def interiorStopLoss (N : ℕ) (H : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo N (N ^ 3),
    positiveWeight j * max (|1 - value N j| - H) 0 ^ 2

private theorem cubic_interior_weight_bound (N : ℕ) :
    (∑ j ∈ Finset.Ioo N (N^3), positiveWeight j) ≤ 1 / ((N : ℝ) + 1) := by
  let b := N^3 + (N+1)
  have hsub : Finset.Ioo N (N^3) ⊆ Finset.Ico (N+1) b := by
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hj
    exact Finset.mem_Ico.mpr ⟨hl, hu.trans_le (by dsimp [b]; omega)⟩
  have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => positiveWeight_nonneg j)
  rw [positiveWeight_interval _ _ (Nat.succ_pos _) (by dsimp [b]; omega)] at hm
  simpa using hm.trans (sub_le_self _ (by positivity))

private theorem squared_excess_split (z H t : ℝ) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (1-t) * z^2 ≤ (1-t)*H^2 + t*(max (z-H) 0)^2 := by
  let p := max (z-H) 0
  have hp : 0 ≤ p := le_max_right _ _
  have hzp : z ≤ H+p := by linarith only [show z-H ≤ p from le_max_left _ _]
  have hs := (sq_le_sq₀ hz (add_nonneg hH hp)).mpr hzp
  change t*(1-t)*z^2 ≤ (1-t)*H^2 + t*p^2
  nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ht (sub_nonneg.mpr ht')),
    sq_nonneg ((1-t)*H-t*p)]

/-- The part below the threshold costs at most the total interior mass
times its squared threshold, with a tunable Young inequality. -/
theorem interior_stopLoss_split (N : ℕ) (H t : ℝ) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (1-t) * interior N ≤
      (1-t) * (H^2 / ((N : ℝ)+1)) + t * interiorStopLoss N H := by
  let I := Finset.Ioo N (N^3)
  let p := fun j => max (|1-value N j|-H) 0
  have hsite (j : ℕ) :
      t*(1-t)*loss N j ≤ (1-t)*H^2*positiveWeight j + t*(positiveWeight j*(p j)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (squared_excess_split |1-value N j| H t (abs_nonneg _) hH ht ht')
      (positiveWeight_nonneg j)
    rw [sq_abs] at h
    dsimp only [loss, p]
    linarith only [h]
  have hs := Finset.sum_le_sum (s := I) (fun j _ => hsite j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change t*(1-t)*interior N ≤
    (1-t)*H^2*(∑ j ∈ I, positiveWeight j) + t*interiorStopLoss N H at hs
  have hw := mul_le_mul_of_nonneg_left (cubic_interior_weight_bound N)
    (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg H))
  change (1-t)*H^2*(∑ j ∈ I, positiveWeight j) ≤ _ at hw
  calc
    t*(1-t)*interior N ≤ (1-t)*H^2*(1/((N:ℝ)+1)) + t*interiorStopLoss N H :=
      hs.trans (add_le_add hw le_rfl)
    _ = (1-t)*(H^2/((N:ℝ)+1)) + t*interiorStopLoss N H := by ring

/-- At a fixed fraction of the right zero's amplitude scale, the squared
stop-loss retains the square of the remaining fraction of its Mellin floor. -/
theorem localized_stopLoss_floor {N : ℕ} (hN : 0 < N) {s : ℂ}
    (hs : (1/2 : ℝ) < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    let R := (N : ℝ)+1
    let F := ((2*s.re-1)/‖s‖^2) * R^(2*s.re-1)
    (1-t)^2*F - (1-t)*(16/(N : ℝ)) ≤ interiorStopLoss N (t * Real.sqrt (R*F)) := by
  let R := (N : ℝ)+1
  let F := ((2*s.re-1)/‖s‖^2) * R^(2*s.re-1)
  let H := t*Real.sqrt (R*F)
  have hR : 0 < R := by dsimp [R]; positivity
  have hF : 0 ≤ F := mul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
    (Real.rpow_nonneg hR.le _)
  have hH : 0 ≤ H := mul_nonneg ht.le (Real.sqrt_nonneg _)
  have hscale : H^2/R = t^2*F := by
    dsimp only [H]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR.le hF)]
    field_simp [hR.ne'] <;> ring
  have hf : F-16/(N:ℝ) ≤ interior N := localized_mellin_floor hN hs hs1 hz
  have he := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg ht.le (sub_nonneg.mpr ht'))).trans (interior_stopLoss_split N H t hH ht.le ht')
  change t*(1-t)*(F-16/(N:ℝ)) ≤ (1-t)*(H^2/R)+t*interiorStopLoss N H at he
  rw [hscale] at he
  change (1-t)^2*F-(1-t)*(16/(N:ℝ)) ≤ interiorStopLoss N H
  by_contra! hn
  have hh := mul_lt_mul_of_pos_left hn ht
  linarith only [he, hh]

/-- A bounded stop-loss along arbitrarily large cutoffs suffices at the
square-root amplitude scale. -/
theorem riemannHypothesis_of_cofinal_bounded_stopLoss {B K : ℝ} (hB : 0 ≤ B)
    (h : ∃ᶠ N : ℕ in atTop, interiorStopLoss N (B * Real.sqrt ((N : ℝ)+1)) ≤ K) :
    RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mpr
  intro s hs hright hz
  have hs1 : s ≠ 1 := by intro e; norm_num [e] at hright
  have hdiv := (interior_atTop_of_right_zero hs hs1 hz).eventually
    (eventually_gt_atTop (2*(B^2+K)))
  obtain ⟨N, hrare, hlarge⟩ := (h.and_eventually hdiv).exists
  let R := (N:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hscale : (B*Real.sqrt R)^2/R = B^2 := by
    rw [mul_pow, Real.sq_sqrt hR.le]
    field_simp [hR.ne'] <;> ring
  have hi := interior_stopLoss_split N (B*Real.sqrt R) (1/2)
    (mul_nonneg hB (Real.sqrt_nonneg R)) (by norm_num) (by norm_num)
  change (1/2:ℝ)*(1-1/2)*interior N ≤
    (1-1/2)*((B*Real.sqrt R)^2/R)+(1/2)*interiorStopLoss N (B*Real.sqrt R) at hi
  rw [hscale] at hi
  change interiorStopLoss N (B*Real.sqrt R) ≤ K at hrare
  change 2*(B^2+K) < interior N at hlarge
  linarith only [hi, hrare, hlarge]

#print axioms localized_stopLoss_floor
#print axioms riemannHypothesis_of_cofinal_bounded_stopLoss

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
