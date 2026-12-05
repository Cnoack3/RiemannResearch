import RiemannResearch.Analysis.SparsePrimeCellMoment
import RiemannResearch.Analysis.SparsePrimeCellPerturbation

/-!
# The untruncated origin mean of the four-prime field

A fifth row avoids all four replacement primes. This controls the negative
part for every sampled zero and allows the favorable occurrence to force
the mean of the centered field itself to infinity.
-/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate

def centeredOrigin (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) : ℝ :=
  (rows T : ℝ) ^ (1/6:ℝ) * (rawOrigin v order T ρ - 2 * Real.sqrt (rows T))

theorem centeredOrigin_eq_evaluation (K : Set (ℝ × ℝ)) (hK : (0,0) ∈ K)
    (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    centeredOrigin v order T ρ = modifiedObservation K v order T ρ ⟨(0,0),hK⟩ := by
  simp [centeredOrigin, modifiedObservation, Cells.endpointField, rawOrigin, left, right]

theorem excess_eq_origin_difference (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) :
    excess v order T ρ = max 0 (centeredOrigin v order T ρ - centeredOrigin .orbit order T ρ) := by
  unfold excess centeredOrigin
  congr 1
  ring

theorem center_eq_on_line (v : View) (order : RowOrder) (T : ℝ) (ρ : ℂ) (hρ : ρ.re=1/2) :
    centeredOrigin v order T ρ = centeredOrigin .orbit order T ρ := by
  have he : @data v order T (ρ.re-1/2) ρ.im (rows T) (mesh T) =
      @data .orbit order T (ρ.re-1/2) ρ.im (rows T) (mesh T) := by
    funext i r
    cases v <;> simp [data, reward, View.amplitude, hρ]
  unfold centeredOrigin rawOrigin
  rw [he]

/-- The fifth physical row has its original prime in every cell. -/
private theorem fifth_row_lower (v : View) (order : RowOrder) (T d γ : ℝ) {n m : ℕ}
    (hn : 5 ≤ n) (hd : |d| ≤ 1) :
    -( ((3*m : ℕ):ℝ) * (2*Real.exp (dimension n m : ℝ)) / Real.sqrt m) ≤
      passage (Cells.row m (@data v order T d γ n m)) 0 1 := by
  let X := @data v order T d γ n m
  let O : Fin n → ℕ → ℝ := fun _ _ => 0
  let j : Fin n := ⟨4,hn⟩
  let i := order.index j
  have hi : order.index i = j := by cases order <;> simp [i, RowOrder.index]
  have ho (t : ℝ) : Cells.row m O i t = 0 := by simp [Cells.row, O]
  have hb := (abs_le.mp (Cells.row_increment_abs_le m X O i 0 1)).1
  rw [ho, ho, sub_self, sub_zero] at hb
  have hs : (∑ r ∈ Finset.range (3*m), |X i r - O i r|) ≤
      ((3*m : ℕ):ℝ) * (2*Real.exp (dimension n m : ℝ)) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (3*m), (2*Real.exp (dimension n m : ℝ)) := by
        apply Finset.sum_le_sum
        intro r hr
        simpa [X, O, data, hi, replacedLog, j] using
          background_reward_abs_le v d γ j (Finset.mem_range.mp hr) hd
      _ = _ := by simp
  have hle := neg_le_neg (div_le_div_of_nonneg_right hs (Real.sqrt_nonneg (m : ℝ)))
  exact (hle.trans hb).trans
    (row_increment_le_passage (Cells.row m X) (Cells.continuous_row m X) 0 1 i)

theorem centeredOrigin_lower (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ v : View, ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
      -T^4 ≤ centeredOrigin v order T ρ := by
  filter_upwards [eventual_dimensions, eventually_ge_atTop (64:ℝ)] with T hdim hT v ρ hρ
  obtain ⟨hn, hm, hnT, hmT, _, heD⟩ := hdim
  let n := rows T
  let m := mesh T
  let D := (dimension n m : ℝ)
  change 5 ≤ n at hn
  change 0 < m at hm
  change (m:ℝ) ≤ T at hmT
  change (n:ℝ) ≤ T at hnT
  change Real.exp D ≤ T at heD
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hs1 : 1 ≤ Real.sqrt (m:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    simpa using (show (1:ℝ) ≤ (m:ℝ) by exact_mod_cast hm)
  have hraw := fifth_row_lower v order T (ρ.re-1/2) ρ.im (n:=n) (m:=m) hn
    ((displacement_lt_half hρ).le.trans (by norm_num))
  have hbg : ((3*m : ℕ):ℝ) * (2*Real.exp D) ≤ 6*T^2 := by
    have h := mul_le_mul hmT heD (Real.exp_pos _).le h0
    push_cast
    nlinarith only [h]
  have hdiv : ((3*m : ℕ):ℝ)*(2*Real.exp D) / Real.sqrt m ≤ 6*T^2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hs1)).mpr
    exact hbg.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 6*T^2))
  have hraw6 : -(6*T^2) ≤ rawOrigin v order T ρ := (neg_le_neg hdiv).trans hraw
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hscale : (n:ℝ)^(1/6:ℝ) ≤ T :=
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (1/6:ℝ) ≤ 1 by norm_num) :
      (n:ℝ)^(1/6:ℝ) ≤ (n:ℝ)).trans hnT
  have hsc0 : 0 ≤ (n:ℝ)^(1/6:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : T ≤ T^2 := by nlinarith only [mul_le_mul_of_nonneg_left h1 h0]
  have hsT : Real.sqrt (n:ℝ) ≤ T := (Real.sqrt_le_iff).mpr ⟨h0, hnT.trans hsq⟩
  have hbelow : -(6*T^2+2*T) ≤ rawOrigin v order T ρ - 2*Real.sqrt (n:ℝ) := by
    linarith only [hraw6, hsT]
  have he := mul_le_mul_of_nonneg_left hbelow hsc0
  have h8 := mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ 6*T^2+2*T)
  have h3 : T^2 ≤ T^3 := pow_le_pow_right₀ h1 (by decide)
  have h4 := mul_le_mul_of_nonneg_right (by linarith : 8 ≤ T) (pow_nonneg h0 3)
  unfold centeredOrigin
  change _ ≤ (n:ℝ)^(1/6:ℝ)*(rawOrigin v order T ρ - 2*Real.sqrt n)
  nlinarith only [he,h8,h3,h4]

/-- The full centered origin mean diverges under failure of RH, including
for the signed view. No uniform integrability or Brownian input is needed. -/
theorem centeredOrigin_mean_tendsto_of_not_RH (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (h : ¬RiemannHypothesis) :
    Tendsto (fun T => prefixMean T (centeredOrigin v order T)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [centeredOrigin_lower order, mean_excess_large v hv order h, eventually_count_pos,
    eventually_ge_atTop (max 64 b)] with T hlow hZ hN hT
  have hd := mean_mono T (f:=excess v order T) (g:=fun ρ => centeredOrigin v order T ρ + T^4)
    (fun ρ hρ => by
      rw [excess_eq_origin_difference]
      apply max_le <;> linarith [hlow v ρ hρ, hlow .orbit ρ hρ])
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mean_add_const T (T^4) _ hn] at hd
  have h64 := (le_max_left 64 b).trans hT
  have hb := (le_max_right 64 b).trans hT
  have h1 : 1 ≤ T := by linarith
  have hp : T ≤ T^4 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide)
  have h2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (T-1)] : 2 ≤ T^2)
    (pow_nonneg (zero_le_one.trans h1) 4)
  nlinarith only [hd, hZ, hb, hp, h2]

/-- Under RH the modified and original origin expectations differ by a
quantity tending to zero. This requires no density hypothesis. -/
theorem centeredOrigin_mean_transfer_of_RH (v : View) (order : RowOrder) (h : RiemannHypothesis) :
    Tendsto (fun T => prefixMean T (centeredOrigin v order T) -
      prefixMean T (fun ρ => field .orbit order (rows T) (mesh T) (ρ.re-1/2) ρ.im 0 0))
      atTop (𝓝 0) := by
  let K : Set (ℝ × ℝ) := {(0,0)}
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact K from isCompact_singleton)
  have hk : (0,0) ∈ K := Set.mem_singleton _
  let z : K := ⟨(0,0),hk⟩
  apply squeeze_zero_norm' _ spikeBudget_tendsto
  filter_upwards [good_modifiedObservation_bound K order, eventually_count_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hobs hN hL
  let f := fun ρ : ℂ => field .orbit order (rows T) (mesh T) (ρ.re-1/2) ρ.im 0 0
  have hcut : 0 ≤ spikeMarkCut T := by unfold spikeMarkCut spikeWidth; positivity
  have hp : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, |centeredOrigin v order T ρ - f ρ| ≤ spikeBudget T := by
    intro ρ hρ
    have ha := zero_line_iff.mpr h T ρ hρ
    have hgood : |ρ.re-1/2| ≤ spikeMarkCut T := by simpa only [ha,sub_self,abs_zero] using hcut
    have hdist := hobs ρ hgood .orbit
    rw [center_eq_on_line v order T ρ ha, centeredOrigin_eq_evaluation K hk .orbit order T ρ]
    rw [← Real.dist_eq]
    change dist ((modifiedObservation K .orbit order T ρ) z) ((observation K .orbit order T ρ) z) ≤ _
    exact (ContinuousMap.dist_apply_le_dist z).trans hdist
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hup := mean_mono T (f:=centeredOrigin v order T) (g:=fun ρ => f ρ + spikeBudget T)
    (fun ρ hρ => by linarith [(abs_le.mp (hp ρ hρ)).2])
  have hlo := mean_mono T (f:=f) (g:=fun ρ => centeredOrigin v order T ρ + spikeBudget T)
    (fun ρ hρ => by linarith [(abs_le.mp (hp ρ hρ)).1])
  rw [mean_add_const T _ f hn] at hup
  rw [mean_add_const T _ _ hn] at hlo
  rw [Real.norm_eq_abs, abs_le]
  change -spikeBudget T ≤ prefixMean T (centeredOrigin v order T)-prefixMean T f ∧
    prefixMean T (centeredOrigin v order T)-prefixMean T f ≤ spikeBudget T
  constructor <;> linarith

/-- For any supplied finite limit of the original unmarked first moment,
the same limit for a marked four-cell first moment is equivalent to RH. -/
theorem centeredOrigin_mean_limit_iff_RH (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (q : ℝ) (horig : Tendsto (fun T => prefixMean T
      (fun ρ => field .orbit order (rows T) (mesh T) (ρ.re-1/2) ρ.im 0 0)) atTop (𝓝 q)) :
    Tendsto (fun T => prefixMean T (centeredOrigin v order T)) atTop (𝓝 q) ↔ RiemannHypothesis := by
  constructor
  · intro ht
    by_contra h
    have he := (centeredOrigin_mean_tendsto_of_not_RH v hv order h).eventually_gt_atTop (q+1)
    obtain ⟨T,ha,hb⟩ := (he.and (ht.eventually_le_const (by linarith : q < q+1))).exists
    exact ha.not_ge hb
  · intro h
    simpa only [sub_add_cancel, zero_add] using (centeredOrigin_mean_transfer_of_RH v order h).add horig

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
