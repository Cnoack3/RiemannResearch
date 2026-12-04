import RiemannResearch.Analysis.PurePrimePowerCollision
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation

/-!
# The prime two suffices once physical gaps are bounded

Brent, Platt and Trudgian, *The mean square of the error term in the prime
number theorem*, J. Number Theory 238 (2022), 740–762, Corollary 1,
https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf, give
|N(t) − L(t)| ≤ 0.28 log t for t ≥ 2π. The upper-inclusive count follows by
taking right limits if a midpoint convention is used at zeros.
Platt's first fifteen certified zero ordinates, https://www.lmfdb.org/zeros/zeta/,
supply the finite integer-endpoint counts below. These two published inputs are
explicit propositions. The interval comparison, finite arithmetic, physical gap
bound, and its consequence for the prime-two score are proved here.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PurePrimePowerCollision

open ActualZeroOrdinate PrimeOrbitCosine TwoPrimeCompactCollision

def countMain (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * (Real.log (t / (2 * Real.pi)) - 1) + 7 / 8

/-- Corollary 1 of Brent–Platt–Trudgian, in upper-inclusive count convention. -/
def BrentPlattTrudgianCount : Prop :=
  ∀ t : ℝ, 2 * Real.pi ≤ t →
    |(Ncount 0 t : ℝ) - countMain t| ≤ (7/25) * Real.log t

/-- Integer lower endpoints of the first fifteen ordinate enclosures, indexed from zero. -/
def earlyFloor : Fin 15 → ℕ := ![14,21,25,30,32,37,40,43,48,49,52,56,59,60,65]

/-- Counts at the two integer endpoints of each of Platt's first fifteen bins. -/
def PlattFirstFifteenCounts : Prop :=
  ∀ i : Fin 15, Ncount 0 (earlyFloor i : ℝ) = i.val ∧
    Ncount 0 ((earlyFloor i : ℝ) + 1) = i.val + 1

private theorem main_increment {t : ℝ} (ht : 0 < t) :
    8 / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) ≤ countMain (t+8) - countMain t := by
  let a := 2 * Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have ht8 : 0 < t + 8 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht ht8)
  rw [Real.log_div ht.ne' ht8.ne'] at h
  have hs := mul_le_mul_of_nonneg_right h ht8.le
  simp only [sub_mul,div_mul_cancel₀ _ ht8.ne',one_mul] at hs
  change 8 / a * Real.log (t/a) ≤
    (t+8)/a * (Real.log ((t+8)/a)-1) + 7/8 - (t/a*(Real.log (t/a)-1)+7/8)
  rw [Real.log_div ht.ne' ha.ne', Real.log_div ht8.ne' ha.ne']
  field_simp [ha.ne']
  nlinarith only [hs]

/-- Quantitative lower bound for the count increment on an eight-unit window. -/
theorem eight_unit_count_increment (hb : BrentPlattTrudgianCount) {t : ℝ} (ht : 64 ≤ t) :
    (11/600 : ℝ) * Real.log t ≤ (Ncount 0 (t+8) : ℝ) - (Ncount 0 t : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_d4]
  have h6 : 6 * Real.log 2 ≤ Real.log t := by
    have hz := Real.log_le_log (by norm_num : 0 < (2:ℝ)^6)
      (show (2:ℝ)^6 ≤ t by simpa only [show (2:ℝ)^6 = 64 by norm_num] using ht)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hz
  have hπlog : Real.log (2 * Real.pi) ≤ 3 * Real.log 2 := by
    have hz := Real.log_le_log hπ
      (show 2 * Real.pi ≤ (2:ℝ)^3 by simpa only [show (2:ℝ)^3 = 8 by norm_num] using hπ8)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hz
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hr : Real.log t / 2 ≤ Real.log (t / (2 * Real.pi)) := by
    rw [Real.log_div ht0.ne' hπ.ne']
    linarith
  have hratio : (5/4 : ℝ) ≤ 8 / (2 * Real.pi) := by
    apply (le_div_iff₀ hπ).mpr
    linarith [Real.pi_lt_d4]
  have hmain := (mul_le_mul hratio hr (by linarith : 0 ≤ Real.log t / 2)
    (by positivity : 0 ≤ 8 / (2 * Real.pi))).trans (main_increment ht0)
  have hplus : Real.log (t+8) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlo := (abs_le.mp (hb (t+8) (by linarith))).1
  have hhi := (abs_le.mp (hb t (by linarith))).2
  linarith

private theorem early_enclosure (hl : PlattFirstFifteenCounts) {T : ℝ} (i : Fin 15)
    (hi : i.val < Ncount 0 T) :
    (earlyFloor i : ℝ) < cutoffOrdinate T i.val ∧
      cutoffOrdinate T i.val ≤ (earlyFloor i : ℝ) + 1 := by
  constructor
  · by_contra! h
    have hc := (cutoffOrdinate_le_iff_lt_Ncount hi).mp h
    have hm := Ncount_mono (a := (0:ℝ)) (b := min T (earlyFloor i : ℝ))
      (c := (0:ℝ)) (d := (earlyFloor i : ℝ)) le_rfl (min_le_right _ _)
    have hf := (hl i).1
    omega
  · by_cases hT : T ≤ (earlyFloor i : ℝ) + 1
    · exact (cutoffOrdinate_le T _).trans hT
    · apply (cutoffOrdinate_le_iff_lt_Ncount hi).mpr
      rw [min_eq_right (le_of_not_ge hT), (hl i).2]
      omega

private theorem early_steps : ∀ i : Fin 14, earlyFloor i.succ + 1 ≤ earlyFloor i.castSucc + 8 := by
  decide

/-- Combining the count envelope with the finite prefix bounds every genuine gap. -/
theorem actual_gap_le_eight (hb : BrentPlattTrudgianCount) (hl : PlattFirstFifteenCounts)
    (T : ℝ) {j : ℕ} (hj : j + 1 < Ncount 0 T) : cutoffGap T j ≤ 8 := by
  have hj0 : j < Ncount 0 T := by omega
  by_cases hlow : j < 14
  · let i : Fin 14 := ⟨j,hlow⟩
    have h1 := (early_enclosure hl (T := T) i.castSucc hj0).1
    have h2 := (early_enclosure hl (T := T) i.succ hj).2
    have hstep : (earlyFloor i.succ : ℝ) + 1 ≤ (earlyFloor i.castSucc : ℝ) + 8 := by
      exact_mod_cast early_steps i
    change (earlyFloor i.castSucc : ℝ) < cutoffOrdinate T j at h1
    change cutoffOrdinate T (j+1) ≤ (earlyFloor i.succ : ℝ) + 1 at h2
    unfold cutoffGap
    linarith
  · let t := cutoffOrdinate T j
    have h14 : 14 < Ncount 0 T := by omega
    have hfirst := (early_enclosure hl (T := T) (14 : Fin 15) h14).1
    have h65 : (65:ℝ) < cutoffOrdinate T 14 := by simpa [earlyFloor] using hfirst
    have h64 : 64 ≤ t := by
      have hx := cutoffOrdinate_monotone T (show 14 ≤ j by omega)
      dsimp [t]; linarith
    have htT : t ≤ T := cutoffOrdinate_le _ _
    have hstart := (cutoffOrdinate_le_iff_lt_Ncount (b := t) hj0).mp (le_refl t)
    rw [min_eq_right htT] at hstart
    change cutoffOrdinate T (j+1) - t ≤ 8
    by_cases hcut : T ≤ t+8
    · linarith [cutoffOrdinate_le T (j+1)]
    · have hg := eight_unit_count_increment hb h64
      have hp : 0 < (11/600 : ℝ) * Real.log t := mul_pos (by norm_num) (Real.log_pos (by linarith))
      have hn : Ncount 0 t < Ncount 0 (t+8) := by
        exact_mod_cast (show (Ncount 0 t : ℝ) < (Ncount 0 (t+8) : ℝ) by linarith)
      have hnext : cutoffOrdinate T (j+1) ≤ t+8 := by
        apply (cutoffOrdinate_le_iff_lt_Ncount hj).mpr
        rw [min_eq_right (le_of_not_ge hcut)]
        omega
      linarith

/-- Eight lies strictly before the first positive period of the phase at two. -/
theorem two_nonresonant_of_small_gap {d : ℝ} (hd : 0 < d) (hu : d ≤ 8) :
    unitPhase 2 d ≠ 1 := by
  intro hz
  obtain ⟨k,hk⟩ := (phase_eq_one_iff 2 d).mp hz
  norm_num only [Nat.cast_ofNat] at hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (k : ℝ) := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ 2 * Real.pi)
    linarith [mul_pos hl hd]
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by
    have hki : (0:ℤ) < k := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have hper := mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 2 * Real.pi)
  have hx := mul_le_mul_of_nonneg_left hu hl.le
  linarith [Real.log_two_lt_d9, Real.pi_gt_three]

private theorem firstPrimes_one : firstPrimes 1 = {2} := by
  simp [firstPrimes, Finset.range_one, Nat.nth_prime_zero_eq_two]

theorem two_extraResonances_zero (hb : BrentPlattTrudgianCount) (hl : PlattFirstFifteenCounts)
    (T : ℝ) : extraResonances T 1 = 0 := by
  unfold extraResonances
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hz : cutoffGap T j = 0
  · simp [hz]
  · have hidx := Finset.mem_range.mp hj
    have hn := two_nonresonant_of_small_gap
      (lt_of_le_of_ne (cutoffGap_nonneg T j) (Ne.symm hz)) (actual_gap_le_eight hb hl T (by omega))
    simp [hz,resonantPrimes,firstPrimes_one,hn]

/-- The prime-two chord has a uniform linear lower bound on the entire observed gap range. -/
theorem two_chord_ge_twentieth {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 8) :
    d / 20 ≤ ‖unitPhase 2 d - 1‖ := by
  let x := Real.log 2 * d / 2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcap : x ≤ 4 * Real.log 2 := by
    dsimp [x]; linarith [mul_le_mul_of_nonneg_left hu hlog]
  have hreflect : x/8 ≤ Real.pi - x := by
    linarith [Real.log_two_lt_d9, Real.pi_gt_d4]
  have hsin : 2 / Real.pi * (x/8) ≤ Real.sin x := by
    by_cases hm : x ≤ Real.pi/2
    · exact (mul_le_mul_of_nonneg_left (by linarith : x/8 ≤ x) (by positivity)).trans
        (Real.mul_le_sin hx hm)
    · have h := Real.mul_le_sin (by linarith : 0 ≤ Real.pi-x)
          (by linarith : Real.pi-x ≤ Real.pi/2)
      rw [Real.sin_pi_sub] at h
      exact (mul_le_mul_of_nonneg_left hreflect (by positivity)).trans h
  have hcoef : (1/20:ℝ) ≤ Real.log 2 / (4*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.log_two_gt_d9,Real.pi_lt_d4]
  have hphase : unitPhase 2 d = Complex.exp (Complex.I * ((Real.log 2 * d : ℝ) : ℂ)) := by
    simp only [unitPhase, PrimePhaseTorus.fourier_primePhase, Int.cast_one, one_mul, Nat.cast_ofNat]
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change d/20 ≤ 2 * |Real.sin x|
  calc
    d/20 = (1/20) * d := by ring
    _ ≤ (Real.log 2 / (4*Real.pi)) * d := mul_le_mul_of_nonneg_right hcoef hd
    _ = 2 * (2 / Real.pi * (x/8)) := by dsimp [x]; ring
    _ ≤ 2 * |Real.sin x| := mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by norm_num)

/-- With one prime the only remaining denominators are positive physical gaps. -/
theorem prime_two_reciprocal_gap_bound (hb : BrentPlattTrudgianCount)
    (hl : PlattFirstFifteenCounts) (T : ℝ) {M : ℕ} (hM : 0 < M) :
    averageScore T 1 M - (zeroInteriorGapCount T : ℝ) ≤
      (∑ j ∈ (edges T).filter (fun i => cutoffGap T i ≠ 0), 1600 / (cutoffGap T j)^2) /
        (M : ℝ)^2 := by
  have hcost : inverseChordCost T 1 ≤
      ∑ j ∈ (edges T).filter (fun i => cutoffGap T i ≠ 0), 1600 / (cutoffGap T j)^2 := by
    simp only [inverseChordCost, nonresonantPairs, Finset.sum_filter, pairs, Finset.sum_product,
      firstPrimes_one, Finset.sum_singleton, phaseChord]
    apply Finset.sum_le_sum
    intro j hj
    change (if unitPhase 2 (cutoffGap T j) ≠ 1 then
        4 / ‖unitPhase 2 (cutoffGap T j) - 1‖^2 else 0) ≤
      (if cutoffGap T j ≠ 0 then 1600 / (cutoffGap T j)^2 else 0)
    have hi := Finset.mem_range.mp hj
    have hgap := actual_gap_le_eight hb hl T (j := j) (by omega)
    by_cases hz : cutoffGap T j = 0
    · have he : unitPhase 2 (cutoffGap T j) = 1 :=
        (phase_eq_one_iff 2 _).mpr ⟨0, by simp [hz]⟩
      rw [if_neg (fun h => h he), if_neg (fun h => h hz)]
    · have hd := lt_of_le_of_ne (cutoffGap_nonneg T j) (Ne.symm hz)
      have hn := two_nonresonant_of_small_gap hd hgap
      rw [if_pos hn, if_pos hz]
      have hc : 0 < ‖unitPhase 2 (cutoffGap T j) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      rw [div_le_div_iff₀ (sq_pos_of_pos hc) (sq_pos_of_pos hd)]
      have hlin := two_chord_ge_twentieth hd.le hgap
      have hs : (cutoffGap T j)^2 ≤ (20 * ‖unitPhase 2 (cutoffGap T j)-1‖)^2 := by
        gcongr
        linarith
      nlinarith only [hs]
  have h := score_remainder_cost T 1 hM
  rw [resonanceMass_eq T (by decide : 0 < 1), two_extraResonances_zero hb hl,
    Nat.cast_zero, zero_div, add_zero, Nat.cast_one, div_one] at h
  exact h.trans (div_le_div_of_nonneg_right hcost (sq_nonneg _))

/-- With the two published providers, the width limit already recovers every tie at P=1. -/
theorem prime_two_limit (hb : BrentPlattTrudgianCount) (hl : PlattFirstFifteenCounts) (T : ℝ) :
    Tendsto (fun m : ℕ => averageScore T 1 (m+1)) atTop (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  simpa only [resonanceMass_eq T (by decide : 0 < 1), two_extraResonances_zero hb hl,
    Nat.cast_zero, zero_div, add_zero] using tendsto_averageScore T 1

theorem cofinal_prime_two_iff_global (hb : BrentPlattTrudgianCount) (hl : PlattFirstFifteenCounts) :
    (∃ᶠ T : ℝ in atTop, ∃ M : ℕ, 0 < M ∧ averageScore T 1 M < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← cofinal_pure_prime_iff_global]
  apply Filter.frequently_congr
  filter_upwards with T
  rw [exists_strict_width_iff T (by decide : 0 < 1), exists_strict_iff_no_ties,
    two_extraResonances_zero hb hl]
  simp

end RiemannResearch.Analysis.PurePrimePowerCollision
