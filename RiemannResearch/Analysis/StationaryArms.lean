import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.StationarySupport
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.NormNum

/-!
# Transfer of rectangular error sums to both measurements

The pair kernel is the normalized correction. It can depend on the cutoff,
and is fixed while the lag varies. The original measurements are recovered
by setting it to zero. All diagonal entries are retained in the identities.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.SharpStationary
open TwinPowerTransfer StationaryTwinAnchors GrowingStationary SelectedRecovery ZeroOrdinate

def mass (V W : Finset ℕ) (e : ℕ → ℕ → ℂ) : ℝ :=
  ∑ n ∈ V, ∑ m ∈ W, ‖e n m‖

def correctedMeasured (X : ℕ) (h T : ℝ) (g : ℕ → ℕ → ℂ) : ℂ :=
  measured X h T - ∑ n ∈ row X, ∑ m ∈ starts X, phase (Real.log n) h * g n m

def correctedPaired (X : ℕ) (h T : ℝ) (g : ℕ → ℕ → ℂ) : ℂ :=
  paired X h T - ∑ n ∈ powers X, ∑ m ∈ powers X,
    SquareCubeMass.coeff (countGate X) h n m * g n m

def CorrectedClose (X : ℕ) (T : ℝ) (g : ℕ → ℕ → ℂ) (B : ℝ) : Prop := ∀ h : ℝ,
  ‖correctedMeasured X h T g - modes X h‖ ≤ B ∧
  ‖correctedPaired X h T g - modes X h‖ ≤ B

def Corrected (X : ℕ) (T : ℝ) (g : ℕ → ℕ → ℂ) : Prop :=
  round (correctedMeasured X 0 T g).re = (TwinDelta.delta X : ℤ) ∧
  round (correctedPaired X 0 T g).re = (TwinDelta.delta X : ℤ)

theorem CorrectedClose.correct {X : ℕ} {T B : ℝ} {g : ℕ → ℕ → ℂ}
    (he : CorrectedClose X T g B) (hb : B < 1 / 2) : Corrected X T g := by
  obtain ⟨ha, hc⟩ := he 0
  rw [modes_zero] at ha hc
  exact ⟨round_of_close (ha.trans_lt hb), round_of_close (hc.trans_lt hb)⟩

theorem CorrectedClose.mono {X : ℕ} {T B D : ℝ} {g : ℕ → ℕ → ℂ}
    (he : CorrectedClose X T g B) (hb : B ≤ D) : CorrectedClose X T g D :=
  fun h => ⟨(he h).1.trans hb, (he h).2.trans hb⟩

theorem paired_error_expansion {X : ℕ} (hx : 3 ≤ X) (h T : ℝ) :
    paired X h T - modes X h =
      ∑ n ∈ powers X, ∑ m ∈ powers X, SquareCubeMass.coeff (countGate X) h n m * err T n m := by
  rw [paired, ← paired_diagonal hx, mixed_error_expansion]
  simp only [powers, Finset.sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : Λ n = 0
  · simp [hn, SquareCubeMass.coeff, SquareCubeMass.amp]
  rw [if_pos hn]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : Λ m = 0
  · simp [hm, SquareCubeMass.coeff, SquareCubeMass.amp]
  rw [if_pos hm]

theorem corrected_measured_expansion {X : ℕ} (hx : 3 ≤ X) (h T : ℝ) (g : ℕ → ℕ → ℂ) :
    correctedMeasured X h T g - modes X h =
      ∑ n ∈ row X, ∑ m ∈ starts X, phase (Real.log n) h * (err T n m - g n m) := by
  rw [correctedMeasured, sub_right_comm, stationary_error_expansion hx]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem corrected_paired_expansion {X : ℕ} (hx : 3 ≤ X) (h T : ℝ) (g : ℕ → ℕ → ℂ) :
    correctedPaired X h T g - modes X h =
      ∑ n ∈ powers X, ∑ m ∈ powers X,
        SquareCubeMass.coeff (countGate X) h n m * (err T n m - g n m) := by
  rw [correctedPaired, sub_right_comm, paired_error_expansion hx]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem norm_le_twice_mass {V W : Finset ℕ} (a e : ℕ → ℕ → ℂ)
    (ha : ∀ n ∈ V, ∀ m ∈ W, ‖a n m‖ ≤ 2) :
    ‖∑ n ∈ V, ∑ m ∈ W, a n m * e n m‖ ≤ 2 * mass V W e := by
  simp only [mass, Finset.mul_sum]
  refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun n hn =>
    (_root_.norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha n hn m hm) (norm_nonneg _)

theorem both_corrected {X : ℕ} {T B : ℝ} (hx : 3 ≤ X) (g : ℕ → ℕ → ℂ)
    (ha : mass (row X) (starts X) (fun n m => err T n m - g n m) ≤ B)
    (hb : mass (powers X) (powers X) (fun n m => err T n m - g n m) ≤ B) :
    CorrectedClose X T g (2 * B) := by
  intro h
  rw [corrected_measured_expansion hx, corrected_paired_expansion hx]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
    apply norm_le_twice_mass (fun n _ => phase (Real.log n) h) (fun n m => err T n m - g n m)
    intro n _ m _
    rw [phase_norm]
    norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
    exact norm_le_twice_mass (SquareCubeMass.coeff (countGate X) h) (fun n m => err T n m - g n m)
      (fun n hn m hm => countGate_coeff_le hx (mem_filter.mp hn).1 (mem_filter.mp hm).1 h)

theorem both_close {X : ℕ} {T B : ℝ} (hx : 3 ≤ X)
    (ha : mass (row X) (starts X) (err T) ≤ B)
    (hb : mass (powers X) (powers X) (err T) ≤ B) : Close X T (2 * B) := by
  have hc := both_corrected (T := T) (B := B) hx (fun _ _ => 0)
    (by simpa only [sub_zero] using ha) (by simpa only [sub_zero] using hb)
  intro h
  simpa [correctedMeasured, correctedPaired] using hc h

end RiemannResearch.Analysis.SharpStationary
