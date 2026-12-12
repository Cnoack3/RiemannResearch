/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.AdjacentIntervalEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingTaper
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ActualMovingAnalyticComparison

/-!
# A finite local arithmetic criterion for the positive moving mean square

Source: the moving energy problem. Use the adjacent interval inequality
only after removing the entire low product polynomial. The diagonal cost
is proved uniformly and the remaining one-sided signed sum is explicit.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate AdjacentInterval

def highIndices (T : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊T⌋₊ ⌊2 * balancedLength T (movingLength T k)⌋₊

def highCoeff (T : ℝ) (k n : ℕ) : ℝ :=
  (taperedCoeff (movingSigma T k) (movingScale T k) (movingLength T k)
    (balancedLength T (movingLength T k)) n).re

def scaledLog (T : ℝ) (n : ℕ) : ℝ := T * Real.log n

/-- Every surviving ordered pair has shift strictly below 16 times
the mollifier length, even at the top of the tapered range. -/
theorem local_shift_bound {T : ℝ} {k m n : ℕ} (ht : 0 < T)
    (hm : m ∈ highIndices T k) (hn : n ∈ highIndices T k)
    (h : |scaledLog T m - scaledLog T n| < 2) :
    |(m : ℝ) - n| < 16 * movingLength T k := by
  let N := movingLength T k
  have hb (j : ℕ) (hj : j ∈ highIndices T k) :
      0 < (j : ℝ) ∧ (j : ℝ) ≤ 8 * T * N := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hj
    have hx : 0 ≤ 2 * balancedLength T N := by unfold balancedLength; positivity
    exact ⟨Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h₁),
      ((Nat.le_floor_iff hx).mp h₂).trans_eq (by unfold balancedLength; ring)⟩
  obtain ⟨hm0,hm'⟩ := hb m hm
  obtain ⟨hn0,hn'⟩ := hb n hn
  have hN : 0 < (N : ℝ) := by
    by_contra! he
    have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8*T) he
    exact (not_lt.mpr hz) (hm0.trans_le hm')
  unfold scaledLog at h
  rw [← mul_sub, abs_mul, abs_of_pos ht] at h
  apply lt_of_le_of_lt (Real.abs_sub_le_mul_abs_log_sub_of_le hm0 hm' hn0 hn')
  change _ < 16 * (N : ℝ)
  linarith only [mul_lt_mul_of_pos_left h hN]

theorem highCoeff_cast (T : ℝ) (k n : ℕ) :
    (highCoeff T k n : ℂ) = taperedCoeff (movingSigma T k) (movingScale T k)
      (movingLength T k) (balancedLength T (movingLength T k)) n := by
  unfold highCoeff taperedCoeff centeredProductCoeff
  split_ifs <;> simp

theorem movingHigh_eq_wave {T : ℝ} {k : ℕ} (ht : 2 ≤ T) (hn : 1 ≤ movingLength T k)
    (t : ℝ) : movingHigh T k t =
      wave (highIndices T k) (scaledLog T) (highCoeff T k) (t / T) := by
  let N := movingLength T k
  let X := balancedLength T N
  let a := taperedCoeff (movingSigma T k) (movingScale T k) N X
  let b := centeredProductCoeff (movingSigma T k) (movingScale T k) N
  let g := fun n : ℕ => exp (I * t * (-Real.log n))
  have ht0 : 0 < T := by linarith
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hx : T ≤ X := by
    exact (show T ≤ 4 * T by linarith).trans
      (le_mul_of_one_le_right (by positivity) hn')
  have hf : ⌊T⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hset : Finset.Icc 1 ⌊2 * X⌋₊ = Finset.Icc 1 ⌊T⌋₊ ∪ Finset.Ioc ⌊T⌋₊ ⌊2 * X⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc 1 ⌊T⌋₊) (Finset.Ioc ⌊T⌋₊ ⌊2 * X⌋₊) :=
    Finset.disjoint_left.mpr fun n h h' =>
      (not_lt.mpr (Finset.mem_Icc.mp h).2) (Finset.mem_Ioc.mp h').1
  have ha : (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, a n * g n) =
      ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, b n * g n := by
    apply Finset.sum_congr rfl
    intro n hm
    have hnx : (n : ℝ) ≤ X := ((Nat.le_floor_iff ht0.le).mp (Finset.mem_Icc.mp hm).2).trans hx
    unfold a b taperedCoeff
    rw [taperWeight_one hnx, Complex.ofReal_one, one_mul]
  change (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, a n * g n) -
    (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, b n * g n) = _
  rw [hset, Finset.sum_union hd, ha, add_sub_cancel_left, wave]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [highCoeff_cast]
  have hg : I * ((t / T : ℝ) : ℂ) * (-scaledLog T n : ℝ) =
      I * t * (-Real.log n) := by
    unfold scaledLog
    push_cast
    have htc : (T : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    field_simp
  rw [hg]

theorem highCoeff_diagonal {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      (∑ n ∈ highIndices T k, highCoeff T k n ^ 2) ≤
        (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingLength_bounds hB, moving_firstPole_bound hB, eventually_gt_atTop (1 : ℝ)]
    with T hlen hp ht
  intro k hk hb
  obtain ⟨hy,hn,_,_⟩ := hlen k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k := lt_add_of_pos_right _
    (by positivity : 0 < (k : ℝ) / Real.log T)
  have h := centeredProductCoeff_hasSum hs (by linarith only [hy] : 0 < movingScale T k) hn
  have hh := (h.summable.sum_le_tsum (highIndices T k) (fun _ _ => sq_nonneg _)).trans_eq
    h.tsum_eq
  have hm := hp k hk hb
  unfold movingFirstPole at hm
  have he : firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1 ≤
      (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hm]
  refine le_trans (Finset.sum_le_sum ?_) (hh.trans he)
  intro n _
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, highCoeff_cast, taperedCoeff, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (taperWeight_abs_le _ _)) 2

/-- No zeta integrals occur here. The ordered sum excludes equality and all
separations of at least 2 / T in log coordinates. -/
def movingLocalPairs (T : ℝ) (k : ℕ) : ℝ :=
  localPairs (highIndices T k) (scaledLog T) (highCoeff T k)

theorem movingHighEnergy_local {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    movingHighEnergy T k ≤ 128 * Real.pi * T *
      (movingLocalPairs T k + 2 * ((8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)))) := by
  filter_upwards [movingLength_bounds hB, highCoeff_diagonal hB, eventually_ge_atTop (2 : ℝ)]
    with T hlen hd ht
  intro k hk hb
  obtain ⟨_, hn, _, _⟩ := hlen k hk hb
  have ht0 : 0 < T := by linarith
  unfold movingHighEnergy
  simp_rw [movingHigh_eq_wave ht hn]
  refine (wave_energy_le _ _ _ ht0).trans ?_
  rw [correlation_split, movingLocalPairs]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd k hk hb) (by norm_num))) (by positivity)

/-- The remaining one-sided local cancellation input for this sufficient route. -/
def MovingLocalPairsUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingLocalPairs T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem MovingLocalPairsUpper.energy {B : ℝ} (hB : 0 < B) (h : MovingLocalPairsUpper B) :
    MovingEnergyUpper B := by
  apply (moving_energy_iff_high hB).mpr
  obtain ⟨K,H,hK,hp⟩ := h
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((movingHighEnergy_local hB).and
    (eventually_gt_atTop (0 : ℝ)))
  refine ⟨128 * Real.pi * (K + 2 * (8 * Real.exp 2 + 8)), max H U, by positivity, ?_⟩
  intro T ht hd k hk hb
  obtain ⟨he, ht0⟩ := hU T ((le_max_right _ _).trans ht)
  have hx := hp T ((le_max_left _ _).trans ht) hd k hk hb
  refine (he k hk hb).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl)
    (by positivity : 0 ≤ 128 * Real.pi * T)).trans_eq
  ring

theorem moving_energy_three_sevenths_of_local (h : MovingLocalPairsUpper (3 / 7)) :
    MovingEnergyUpper (3 / 7) := h.energy (by norm_num)

theorem moving_energy_75_14_of_local (h : MovingLocalPairsUpper (75 / 14)) :
    MovingEnergyUpper (75 / 14) := h.energy (by norm_num)

theorem moving_excess_75_14_of_local (h : MovingLocalPairsUpper (75 / 14)) :
    MovingSlopeTwoExcess (75 / 14) :=
  moving_75_14_of_energy (moving_energy_75_14_of_local h)

theorem rational_FMZ_of_local_pairs (h : MovingLocalPairsUpper (3 / 7)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q :=
  rational_FMZ_of_moving_energy (moving_energy_three_sevenths_of_local h)

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.movingHighEnergy_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingHighEnergy_local

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_three_sevenths_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_three_sevenths_of_local

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_75_14_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_75_14_of_local

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_excess_75_14_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_excess_75_14_of_local

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.rational_FMZ_of_local_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rational_FMZ_of_local_pairs

end RiemannResearch.Analysis.ConreyBaluyot
