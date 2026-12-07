import RiemannResearch.RH.BurnolCubicStopLoss

/-!
# Square-window localization of cubic stop-loss

The physical sites from N² through N³−1 have Pareto mass 1/N²−1/N³.
The uniform defect bound 4N consequently leaves at most 16−16/N in that
part of the cubic stop-loss. Right-zero growth must already occur below N².
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

def stopLossStrip (N a b : ℕ) (H : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico a b, positiveWeight j * (max (|1-value N j|-H) 0)^2

def squareWindowStopLoss (N : ℕ) (H : ℝ) : ℝ :=
  stopLossStrip N (N+1) (N^2) H

theorem interiorStopLoss_eq_prefix_add_tail {N L : ℕ} (hL : N+1 ≤ L)
    (hU : L ≤ N^3) (H : ℝ) :
    interiorStopLoss N H = stopLossStrip N (N+1) L H + stopLossStrip N L (N^3) H := by
  have hi : Finset.Ioo N (N^3) = Finset.Ico (N+1) (N^3) := by
    ext j
    simp only [Finset.mem_Ioo,Finset.mem_Ico]
    omega
  unfold interiorStopLoss stopLossStrip
  rw [hi]
  exact (Finset.sum_Ico_consecutive _ hL hU).symm

/-- The strike-dependent bound retains the exact support mass for any
positive cut point. -/
theorem stopLossStrip_le {N a b : ℕ} (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b) (H : ℝ) :
    stopLossStrip N a b H ≤
      (1/(a:ℝ)-1/(b:ℝ))*(max (4*(N:ℝ)-H) 0)^2 := by
  let M := max (4*(N:ℝ)-H) 0
  have hm : 0 ≤ M := le_max_right _ _
  have hsite (j : ℕ) : max (|1-value N j|-H) 0 ≤ M :=
    max_le_max (sub_le_sub_right (defect_bound hN j) H) le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.Ico a b) (fun j _ =>
    mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (le_max_right _ _) hm).mpr (hsite j)) (positiveWeight_nonneg j))
  rw [← Finset.sum_mul,positiveWeight_interval _ _ ha hab] at hsum
  exact hsum

private theorem square_endpoints {N : ℕ} (hN : 2 ≤ N) : N+1 ≤ N^2 ∧ N^2 ≤ N^3 := by
  have hm := Nat.mul_le_mul_left N hN
  constructor
  · nlinarith only [hm,hN]
  · calc
      N^2 = N^2*1 := by simp
      _ ≤ N^2*N := Nat.mul_le_mul_left _ (by omega)
      _ = N^3 := by ring

theorem square_stopLoss_tail_le {N : ℕ} (hN : 2 ≤ N) {H : ℝ} (hH : 0 ≤ H) :
    stopLossStrip N (N^2) (N^3) H ≤ 16-16/(N:ℝ) := by
  have hn : 0 < N := by omega
  have hnr : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hab := (square_endpoints hN).2
  have hw : 0 ≤ 1/((N^2:ℕ):ℝ)-1/((N^3:ℕ):ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hab))
  have hmax : max (4*(N:ℝ)-H) 0 ≤ 4*(N:ℝ) :=
    max_le (sub_le_self _ hH) (by positivity)
  have hsq := (sq_le_sq₀ (le_max_right _ _) (by positivity : 0 ≤ 4*(N:ℝ))).mpr hmax
  apply ((stopLossStrip_le hn (pow_pos hn 2) hab H).trans
    (mul_le_mul_of_nonneg_left hsq hw)).trans_eq
  push_cast
  field_simp [hnr.ne'] <;> ring

/-- At a right zero, the square window retains the growing part of the
localized Mellin floor. -/
theorem localized_square_stopLoss_floor {N : ℕ} (hN : 2 ≤ N) {s : ℂ}
    (hs : (1/2:ℝ) < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    let R := (N:ℝ)+1
    let F := ((2*s.re-1)/‖s‖^2)*R^(2*s.re-1)
    (1-t)^2*F - 16 + 16*t/(N:ℝ) ≤ squareWindowStopLoss N (t*Real.sqrt (R*F)) := by
  let R := (N:ℝ)+1
  let F := ((2*s.re-1)/‖s‖^2)*R^(2*s.re-1)
  let H := t*Real.sqrt (R*F)
  have h := localized_stopLoss_floor (N := N) (by omega) hs hs1 hz ht ht'
  change (1-t)^2*F-(1-t)*(16/(N:ℝ)) ≤ interiorStopLoss N H at h
  obtain ⟨hl,hu⟩ := square_endpoints hN
  rw [interiorStopLoss_eq_prefix_add_tail hl hu] at h
  have htail := square_stopLoss_tail_le (H := H) hN (mul_nonneg ht.le (Real.sqrt_nonneg _))
  change (1-t)^2*F-16+16*t/(N:ℝ) ≤ stopLossStrip N (N+1) (N^2) H
  calc
    _ = ((1-t)^2*F-(1-t)*(16/(N:ℝ))) - (16-16/(N:ℝ)) := by ring
    _ ≤ _ := (sub_le_iff_le_add).mpr (h.trans (add_le_add le_rfl htail))

/-- It suffices to bound the squared excess on N < j < N² at arbitrarily
large cutoffs and at any fixed square-root strike. -/
theorem riemannHypothesis_of_cofinal_bounded_squareStopLoss {B K : ℝ} (hB : 0 ≤ B)
    (h : ∃ᶠ N : ℕ in atTop, squareWindowStopLoss N (B*Real.sqrt ((N:ℝ)+1)) ≤ K) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_cofinal_bounded_stopLoss (K := K+16) hB
  apply (h.and_eventually (eventually_ge_atTop 2)).mono
  rintro N ⟨hsmall,hN⟩
  let H := B*Real.sqrt ((N:ℝ)+1)
  change stopLossStrip N (N+1) (N^2) H ≤ K at hsmall
  change interiorStopLoss N H ≤ K+16
  obtain ⟨hl,hu⟩ := square_endpoints hN
  rw [interiorStopLoss_eq_prefix_add_tail hl hu]
  have ht := square_stopLoss_tail_le (H := H) hN (mul_nonneg hB (Real.sqrt_nonneg _))
  exact add_le_add hsmall (ht.trans (sub_le_self _ (by positivity)))

#print axioms localized_square_stopLoss_floor
#print axioms riemannHypothesis_of_cofinal_bounded_squareStopLoss
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
