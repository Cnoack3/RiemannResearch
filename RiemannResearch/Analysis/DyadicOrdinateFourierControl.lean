import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualOrdinatePathRectangles
import RiemannResearch.Analysis.ActualOrdinatePrimeTests
import RiemannResearch.Analysis.ActualInverseLogFractPairs
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency control for dyadic anchored ordinate paths

After balancing at the root, the cost of changing a frequency depends on
the span to its offset. The two boundary strips in the telescoping identity
control the sum of these spans, including negative offsets and ties.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersHeight MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

private theorem mono_ordinate : Monotone ordinate := by
  intro i j hij
  exact signedOrdinate_monotone (Int.ofNat_le.mpr hij)

/-- Exact two-boundary formula for the absolute displacement at any signed
offset whose earlier endpoint is on the nonnegative side of the label list. -/
theorem offset_span_sum {b : ℕ} (M : ℕ) (r : ℤ) (hr : r.natAbs ≤ b) :
    (∑ j ∈ Finset.range M, |ordinates (b + j) r - ordinates (b + j) 0|) =
    ∑ j ∈ Finset.range r.natAbs,
      (ordinate (b - (-r).toNat + (M + j)) - ordinate (b - (-r).toNat + j)) := by
  let f (j : ℕ) := ordinate (b - (-r).toNat + j)
  rw [← OrdinateLagPhase.lag_gap_sum_identity f M r.natAbs]
  apply Finset.sum_congr rfl
  intro j _
  have hle := mono_ordinate (show b - (-r).toNat + j ≤ b - (-r).toNat + (j + r.natAbs)
    by omega)
  have he (n : ℕ) (s : ℤ) (h : (b : ℤ) + j + s = n) :
      ordinates (b + j) s = ordinate n := by
    rw [ordinates, Nat.cast_add, h]
    rfl
  by_cases h : 0 ≤ r
  · rw [he (b - (-r).toNat + (j + r.natAbs)) r (by omega),
      he (b - (-r).toNat + j) 0 (by omega), abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [he (b - (-r).toNat + j) r (by omega),
      he (b - (-r).toNat + (j + r.natAbs)) 0 (by omega), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]

/-- All signed offsets that fit in the enlarged label range share the same
height bound. The root window itself is unchanged. -/
theorem dyadic_offset_span_le {T : ℝ} (hT : 0 ≤ T) (r : ℤ)
    (hlo : r.natAbs ≤ Ncount 0 T) (hhi : r.natAbs ≤ count (2 * T)) :
    (∑ j ∈ Finset.range (count T),
      |ordinates (Ncount 0 T + j) r - ordinates (Ncount 0 T + j) 0|) ≤
      (r.natAbs : ℝ) * (4 * T) := by
  have h₁ := Ncount_add (a := 0) (b := T) (c := 2*T) hT (by linarith)
  have h₂ := Ncount_add (a := 0) (b := 2*T) (c := 4*T) (by linarith) (by linarith)
  rw [offset_span_sum _ _ hlo]
  calc
    _ ≤ ∑ _j ∈ Finset.range r.natAbs, 4 * T := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hu : Ncount 0 T - (-r).toNat + (count T + j) < Ncount 0 (4*T) := by
        unfold InfiniteDyadicPrimePath.count at hhi ⊢
        rw [show 2 * (2 * T) = 4 * T by ring] at hhi
        omega
      have hp : 0 < ordinate (Ncount 0 T - (-r).toNat + j) := by
        obtain ⟨S, hn, he⟩ := exists_cutoff_ordinate (Ncount 0 T - (-r).toNat + j)
        rw [he]
        exact (cutoffOrdinate_bounds hn).1
      exact (sub_le_self _ hp.le).trans ((ordinate_le_iff_count _ _).mpr hu)
    _ = _ := by simp

/-- Physical frequencies applied to differences from the same root. -/
def displacementFourier (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (u : Fin d → ℝ) : ℂ :=
  fourier ((law (Ncount 0 T) (count T) : Measure Path).map (anchor 1)) r u

theorem displacementFourier_sum {T : ℝ} (hM : 0 < count T) {d : ℕ}
    (r : Fin d → ℤ) (u : Fin d → ℝ) :
    displacementFourier T r u =
      (∑ j ∈ Finset.range (count T), cylinder r u (anchor 1 (ordinates (Ncount 0 T + j)))) /
        (count T : ℂ) := by
  rw [displacementFourier, fourier_anchor, fourier_law_eq_sum hM]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinder anchor
  apply congrArg (OrdinateLagPhase.phase 1)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

/-- At fixed physical frequencies the perturbation cost is weighted by
the absolute offset. In particular it vanishes at the root. -/
theorem displacementFourier_bound {T : ℝ} (hT : 0 ≤ T) (hM : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (hr : ∀ i, (r i).natAbs ≤ Ncount 0 T ∧
      (r i).natAbs ≤ count (2 * T)) (u v : Fin d → ℝ) :
    ‖displacementFourier T r u - displacementFourier T r v‖ ≤
      (∑ i, |u i - v i| * ((r i).natAbs : ℝ)) * (4 * T / (count T : ℝ)) := by
  have hrow (x : Path) : ‖cylinder r u (anchor 1 x) - cylinder r v (anchor 1 x)‖ ≤
      ∑ i, |u i - v i| * |x (r i) - x 0| := by
    calc
      _ ≤ |(∑ i, u i * (x (r i) - x 0)) - ∑ i, v i * (x (r i) - x 0)| := by
        simpa only [cylinder, anchor, abs_one, one_mul] using
          OrdinateLagPhase.phase_norm_sub_le 1 (∑ i, u i * (x (r i) - x 0))
            (∑ i, v i * (x (r i) - x 0))
      _ = |∑ i, (u i - v i) * (x (r i) - x 0)| := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      _ ≤ _ := by simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i => (u i - v i) * (x (r i) - x 0)) Finset.univ
  rw [displacementFourier_sum hM, displacementFourier_sum hM, ← sub_div,
    ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply ((_root_.norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => hrow (ordinates (Ncount 0 T + j)))).trans
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (dyadic_offset_span_le hT (r i) (hr i).1 (hr i).2) (abs_nonneg _)

theorem eventually_offsets_fit {d : ℕ} (r : Fin d → ℤ) :
    ∀ᶠ T : ℝ in atTop, ∀ i, (r i).natAbs ≤ Ncount 0 T ∧ (r i).natAbs ≤ count (2 * T) := by
  have ht : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_atTop.2 fun x => (eventually_ge_atTop (x / 2)).mono fun T h => by linarith
  exact eventually_all.mpr fun i =>
    (prefixCount_atTop.eventually_ge_atTop (r i).natAbs).and
      ((count_atTop.comp ht).eventually_ge_atTop (r i).natAbs)

private theorem count_ratio :
    Tendsto (fun T : ℝ => (count T : ℝ) / Ncount 0 T) atTop (𝓝 1) := by
  have h := (count_dilate_ratio 2 (by norm_num)).sub_const 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_ge_atTop (0 : ℝ)] with T hn hT
  have hc := Ncount_add (a := 0) (b := T) (c := 2*T) hT (by linarith)
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [InfiniteDyadicPrimePath.count_eq_difference hT, Nat.cast_sub (by omega), sub_div,
    div_self hN]

theorem dyadic_height_per_root :
    Tendsto (fun T : ℝ => 4 * T / (count T : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_height_div_count.div count_ratio one_ne_zero).const_mul 4
  simp only [zero_div, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hn
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only [Pi.div_apply]
  field_simp

theorem dyadic_frequency_cost :
    Tendsto (fun T : ℝ => unfoldingScale T * (4 * T / (count T : ℝ))) atTop (𝓝 4) := by
  have h := (tendsto_count_div_mainTerm.mul count_ratio).inv₀ (by norm_num)
  have hh := h.const_mul 4
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_count_pos, count_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with T hn hm ht
  have hT : 0 < T := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hM : 0 < (count T : ℝ) := by exact_mod_cast hm
  dsimp only [Pi.mul_apply, unfoldingScale]
  field_simp [Real.pi_ne_zero]

/-- Fourier transform of the actual anchored, unfolded dyadic law. -/
def dyadicFourier (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  displacementFourier T r (fun i => unfoldingScale T * ξ i)

theorem dyadicFourier_eq {d : ℕ} (T : ℝ) (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    dyadicFourier T r ξ =
      fourier ((law (Ncount 0 T) (count T) : Measure Path).map
        (anchor (unfoldingScale T))) r ξ := by
  rw [dyadicFourier, displacementFourier, fourier_anchor, fourier_anchor]
  simp only [one_mul, Finset.mul_sum]

theorem eventually_dyadicFourier_lipschitz {d : ℕ} (r : Fin d → ℤ) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ η : Fin d → ℝ,
      dist (dyadicFourier T r ξ) (dyadicFourier T r η) ≤
        (5 * ∑ i, ((r i).natAbs : ℝ)) * dist ξ η := by
  filter_upwards [eventually_offsets_fit r, eventually_gt_atTop (1 : ℝ),
    count_atTop.eventually_gt_atTop 0,
    dyadic_frequency_cost.eventually_lt_const (show (4 : ℝ) < 5 by norm_num)]
      with T hr ht hm hc ξ η
  have ht' := zero_lt_one.trans ht
  have hS : 0 ≤ unfoldingScale T := div_nonneg (Real.log_nonneg ht.le) (by positivity)
  rw [dist_eq_norm]
  apply (displacementFourier_bound ht'.le hm r hr
    (fun i => unfoldingScale T * ξ i) (fun i => unfoldingScale T * η i)).trans
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  have he : (∑ i, unfoldingScale T * |ξ i - η i| * ((r i).natAbs : ℝ)) ≤
      unfoldingScale T * dist ξ η * ∑ i, ((r i).natAbs : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : |ξ i - η i| ≤ dist ξ η := by simpa only [Real.dist_eq] using dist_le_pi_dist ξ η i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hS) (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4 * T / (count T : ℝ))).trans
  calc
    _ = (unfoldingScale T * (4 * T / (count T : ℝ))) *
        (∑ i, ((r i).natAbs : ℝ)) * dist ξ η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.le (by positivity)) dist_nonneg

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.offset_span_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms offset_span_sum

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.displacementFourier_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms displacementFourier_bound

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.eventually_dyadicFourier_lipschitz'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_dyadicFourier_lipschitz

end RiemannResearch.Analysis.ActualOrdinatePath
