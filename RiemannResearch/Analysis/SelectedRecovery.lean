import RiemannResearch.Analysis.SelectedStationary
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Selected real heights for the two stationary signals

A common signed single-frequency integral and rectangular support
bounds suffice. The two heights are chosen separately.
-/
noncomputable section
open Filter Finset MeasureTheory Zeta23 ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.SelectedRecovery
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer StationaryTwinAnchors
open SquareCubeMass GrowingStationary SelectedStationary

def size (X : ℕ) : ℝ := (X : ℝ) / Real.log X
def corner (n m : ℕ) : ℝ := 2 * ((min n m : ℕ) : ℝ) - ((max n m : ℕ) : ℝ)
def powers (X : ℕ) := (block X).filter (fun n => Λ n ≠ 0)

structure SupportBounds (A : ℝ) (X : ℕ) (V W : Finset ℕ) : Prop where
  card : (V.card : ℝ) * W.card ≤ A * (size X)^2
  gap : (∑ n ∈ V, ∑ m ∈ W, 1 / |(n : ℝ) - m|) ≤ A * size X
  edge : (∑ n ∈ V, ∑ m ∈ W, 1 / corner n m) ≤ A * size X

def IntegralBound (A : ℝ) (X : ℕ) (U : ℝ) : Prop :=
  ∀ n ∈ block X, ∀ m ∈ block X, n ≠ m →
    |∫ T in U..(2 * U), (ordinateSum T (Real.log n - Real.log m)).re| ≤
      A * U * (Real.log U + X / |(n : ℝ) - m| + X / corner n m)

/-- A real coefficient array on a rectangle, with the exact diagonal removed. -/
structure Arm (X : ℕ) (V W : Finset ℕ) (f : ℂ → ℂ) (c : ℕ → ℕ → ℝ) : Prop where
  left : V ⊆ block X
  right : W ⊆ block X
  coeff_le : ∀ n ∈ V, ∀ m ∈ W, |c n m| ≤ 2
  signal_le : ∀ z : ℂ, ‖f z‖ ≤ 2 * ((V.card : ℝ) * W.card)
  expansion : ∀ T : ℝ, average T f - (TwinDelta.delta X : ℂ) =
    ∑ n ∈ V, ∑ m ∈ W, (c n m : ℂ) * err T n m

def firstSignal (X : ℕ) (z : ℂ) : ℂ := signal X 0 z.im
def secondSignal (X : ℕ) (z : ℂ) : ℂ := mixed X (countGate X) 0 z.im

theorem first_arm {X : ℕ} (hx : 3 ≤ X) :
    Arm X (row X) (starts X) (firstSignal X) (fun _ _ => 1) := by
  refine ⟨filter_subset _ _, filter_subset _ _, by intros; norm_num, ?_, ?_⟩
  · intro z
    have hs : ‖secondArm X (z.im + 0)‖ ≤ ((row X).card : ℝ) := by
      unfold secondArm
      refine (_root_.norm_sum_le _ _).trans ?_
      simp
    have hf : ‖firstArm X z.im‖ ≤ ((starts X).card : ℝ) := by
      unfold firstArm
      refine (_root_.norm_sum_le _ _).trans ?_
      simp
    rw [firstSignal, signal, norm_mul, norm_star]
    refine (mul_le_mul hs hf (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro T
    change measured X 0 T - _ = _
    rw [← modes_zero X, stationary_error_expansion hx]
    simp [phase]

/-- The coefficient of the full gate, including both amplitudes. -/
def gateCoeff (X n m : ℕ) : ℝ :=
  if (n^3 + 2 * m^2).Coprime (full X) then
    Real.sqrt (Λ n) * Real.sqrt (Λ m) / max 1 (Real.log ((n^3 : ℕ) : ℝ) / 3)
  else 0

theorem gateCoeff_cast (X n m : ℕ) :
    countGate X (n^3) (m^2) * amp n * amp m = (gateCoeff X n m : ℂ) := by
  unfold countGate gate amp gateCoeff
  split_ifs <;> push_cast <;> ring

theorem gateCoeff_bound {X : ℕ} (hx : 3 ≤ X) {n m : ℕ}
    (hn : n ∈ block X) (hm : m ∈ block X) : |gateCoeff X n m| ≤ 2 := by
  have hx3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hn0 : (X:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hm0 : (X:ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
  have hm2 : (m:ℝ) ≤ 2 * X := by exact_mod_cast (mem_Ioc.mp hm).2
  have hlog : Real.log (m:ℝ) ≤ 2 * Real.log n := by
    have hbase : (m:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by linarith : (0:ℝ) < m) hbase
  have hl : Real.log ((n^3 : ℕ) : ℝ) / 3 = Real.log n := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  unfold gateCoeff
  split
  · have hp : 0 < max 1 (Real.log n) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [hl, abs_of_nonneg (by positivity), div_le_iff₀ hp]
    have ha : 0 ≤ Λ n := vonMangoldt_nonneg
    have hb : 0 ≤ Λ m := vonMangoldt_nonneg
    nlinarith [sq_nonneg (Real.sqrt (Λ n) - Real.sqrt (Λ m)),
      Real.sq_sqrt ha, Real.sq_sqrt hb, vonMangoldt_le_log (n := n),
      vonMangoldt_le_log (n := m), le_max_right (1:ℝ) (Real.log n),
      le_max_left (1:ℝ) (Real.log n)]
  · norm_num

private theorem restrict_powers (X : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ block X, ∑ m ∈ block X, countGate X (n^3) (m^2) * amp n * amp m * F n m) =
      ∑ n ∈ powers X, ∑ m ∈ powers X, (gateCoeff X n m : ℂ) * F n m := by
  unfold powers
  simp only [Finset.sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : Λ n = 0
  · simp [hn, amp]
  rw [if_pos hn]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : Λ m = 0
  · simp [hm, amp]
  rw [if_pos hm, gateCoeff_cast]

theorem second_arm {X : ℕ} (hx : 3 ≤ X) :
    Arm X (powers X) (powers X) (secondSignal X) (gateCoeff X) := by
  have hsub : powers X ⊆ block X := filter_subset _ _
  refine ⟨hsub, hsub, fun _ hn _ hm => gateCoeff_bound hx (hsub hn) (hsub hm), ?_, ?_⟩
  · intro z
    unfold secondSignal mixed
    rw [restrict_powers X (fun n m => phase (Real.log ((n:ℝ)^3) / 3) (z.im + 0) *
      star (phase (Real.log ((m:ℝ)^2) / 2) z.im))]
    calc
      _ ≤ ∑ _n ∈ powers X, ∑ _m ∈ powers X, (2 : ℝ) := by
        refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun n hn =>
          (_root_.norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_))
        simpa only [norm_mul, norm_star, phase_norm, mul_one, Complex.norm_real,
          Real.norm_eq_abs] using gateCoeff_bound hx (hsub hn) (hsub hm)
      _ = _ := by simp only [sum_const, nsmul_eq_mul] <;> ring
  · intro T
    change sample X (countGate X) 0 T - _ = _
    rw [← countGate_at_zero hx, mixed_error_expansion]
    simpa only [coeff, phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one] using restrict_powers X (err T)

def off (T : ℝ) (n m : ℕ) : ℝ :=
  if n = m then 0 else (ordinateSum T (Real.log n - Real.log m)).re

theorem off_identity {T : ℝ} (hN : 0 < Ncount 0 T) (c : ℝ) (n m : ℕ) :
    (Ncount 0 T : ℝ) * ((c : ℂ) * err T n m).re = c * off T n m := by
  by_cases h : n = m
  · subst m
    simp [err_diag hN, off]
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (Ncount 0 T : ℂ) * ((c : ℂ) * err T n m) =
      (c : ℂ) * ordinateSum T (Real.log n - Real.log m) := by
    rw [err, if_neg h, sub_zero, mul_left_comm, mul_div_cancel₀ _ hn]
  rw [off, if_neg h]
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re he

theorem off_integrable {U : ℝ} (hu : 0 ≤ U) (hN : 0 < Ncount 0 U) (n m : ℕ) :
    IntervalIntegrable (fun t => off t n m) volume U (2 * U) := by
  by_cases h : n = m
  · simp only [off, h, if_true]
    exact intervalIntegrable_const
  let g := fun z : ℂ => phase (Real.log n - Real.log m) z.im
  apply (weighted_integrable g 0 hu hN).congr
  intro t ht
  rw [Set.uIoc_of_le (show U ≤ 2 * U by linarith)] at ht
  have hp := hN.trans_le (Ncount_mono (a := 0) le_rfl ht.1.le)
  dsimp only
  rw [weighted_error g 0 hp, off, if_neg h, ordinateSum, ActualZeroOrdinate.sum, Complex.re_sum]
  simp [g, Complex.mul_re]

/-- Signed real zero sum with multiplicities, at each individual cutoff. -/
theorem Arm.pointwise {X : ℕ} {V W : Finset ℕ} {f : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
    (s : Arm X V W f c) {T : ℝ} (hN : 0 < Ncount 0 T) :
    (Ncount 0 T : ℝ) * ((average T f).re - TwinDelta.delta X) =
      ∑ n ∈ V, ∑ m ∈ W, c n m * off T n m := by
  have h := congrArg Complex.re (s.expansion T)
  simp only [Complex.sub_re, Complex.natCast_re, Complex.re_sum] at h
  rw [h]
  simp only [Finset.mul_sum, off_identity hN]

/-- Integrate the signed identity before estimating its summands. -/
theorem Arm.integral {X : ℕ} {V W : Finset ℕ} {f : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
    (s : Arm X V W f c) {U : ℝ} (hu : 0 ≤ U) (hN : 0 < Ncount 0 U) :
    (∫ T in U..(2 * U), (Ncount 0 T : ℝ) * ((average T f).re - TwinDelta.delta X)) =
      ∑ n ∈ V, ∑ m ∈ W, c n m * (∫ T in U..(2 * U), off T n m) := by
  have hi (n m : ℕ) : IntervalIntegrable (fun T => c n m * off T n m) volume U (2 * U) :=
    (off_integrable hu hN n m).const_mul _
  calc
    _ = ∫ T in U..(2 * U), ∑ n ∈ V, ∑ m ∈ W, c n m * off T n m := by
      apply intervalIntegral.integral_congr
      intro T hT
      rw [Set.uIcc_of_le (show U ≤ 2 * U by linarith)] at hT
      exact s.pointwise (hN.trans_le (Ncount_mono le_rfl hT.1))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun m _ => hi n m)]
        simp only [intervalIntegral.integral_const_mul]
      · intro n _
        apply (IntervalIntegrable.sum W (fun m _ => hi n m)).congr
        intro t _
        rw [Finset.sum_apply]

private theorem corner_pos {X n m : ℕ} (hn : n ∈ block X) (hm : m ∈ block X) :
    0 < corner n m := by
  have h₁ := mem_Ioc.mp hn
  have h₂ := mem_Ioc.mp hm
  unfold corner
  rw [sub_pos]
  exact_mod_cast (show max n m < 2 * min n m by omega)

private def cost (X : ℕ) (U : ℝ) (n m : ℕ) : ℝ :=
  Real.log U + X * (1 / |(n : ℝ) - m| + 1 / corner n m)

private theorem cost_sum {X : ℕ} {V W : Finset ℕ} {A U : ℝ}
    (hx : 3 ≤ X) (hU : (X : ℝ) ≤ U) (hA : 1 ≤ A) (hb : SupportBounds A X V W) :
    (∑ n ∈ V, ∑ m ∈ W, cost X U n m) ≤ 3 * A * (size X)^2 * Real.log U := by
  have hx1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg (hx1.le.trans hU)
  have hlogX := Real.log_pos hx1
  have hgeom : (X : ℝ) * size X ≤ (size X)^2 * Real.log U := by
    calc
      _ = (size X)^2 * Real.log X := by unfold size; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hU) (sq_nonneg _)
  calc
    _ = (V.card : ℝ) * W.card * Real.log U + X *
        ((∑ n ∈ V, ∑ m ∈ W, 1 / |(n : ℝ) - m|) + (∑ n ∈ V, ∑ m ∈ W, 1 / corner n m)) := by
      simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ A * (size X)^2 * Real.log U + X * (A * size X + A * size X) :=
      add_le_add (mul_le_mul_of_nonneg_right hb.card hlogU)
        (mul_le_mul_of_nonneg_left (add_le_add hb.gap hb.edge) (Nat.cast_nonneg _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ A by linarith)]

theorem Arm.integral_bound {X : ℕ} {V W : Finset ℕ} {f : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
    (s : Arm X V W f c) {A U : ℝ} (hA : 1 ≤ A) (hx : 3 ≤ X) (hU : (X : ℝ) ≤ U)
    (hN : 0 < Ncount 0 U) (hb : SupportBounds A X V W) (hi : IntegralBound A X U) :
    |∫ T in U..(2 * U), (Ncount 0 T : ℝ) * ((average T f).re - TwinDelta.delta X)| ≤
      (6 * A^2) * (size X)^2 * U * Real.log U := by
  have hU1 : 1 ≤ U := (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)).trans hU
  have hu : 0 ≤ U := zero_le_one.trans hU1
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hl := Real.log_nonneg hU1
  rw [s.integral hu hN]
  calc
    _ ≤ ∑ n ∈ V, ∑ m ∈ W, (2 * A * U) * cost X U n m := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_))
      rw [abs_mul]
      have h : |∫ T in U..(2 * U), off T n m| ≤ A * U * cost X U n m := by
        by_cases he : n = m
        · have hp := corner_pos (s.left hn) (s.right hm)
          simp only [off, if_pos he, intervalIntegral.integral_zero, abs_zero]
          unfold cost
          positivity
        · simp only [off, if_neg he]
          exact (hi n (s.left hn) m (s.right hm) he).trans_eq (by unfold cost; ring)
      calc
        _ ≤ 2 * (A * U * cost X U n m) :=
          mul_le_mul (s.coeff_le n hn m hm) h (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    _ = 2 * A * U * (∑ n ∈ V, ∑ m ∈ W, cost X U n m) := by
      simp only [Finset.mul_sum]
    _ ≤ 2 * A * U * (3 * A * (size X)^2 * Real.log U) :=
      mul_le_mul_of_nonneg_left (cost_sum hx hU hA hb) (by positivity)
    _ = _ := by ring

theorem size_bounds {X : ℕ} (hx : 3 ≤ X) :
    1 ≤ (size X)^2 ∧ (X : ℝ) ≤ 4 * (size X)^2 := by
  have hx1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0 : ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hs : 1 ≤ size X := by
    rw [size, one_le_div hlog]
    linarith [Real.log_le_sub_one_of_pos hx0]
  refine ⟨by nlinarith, ?_⟩
  have hroot := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  rw [Real.log_sqrt hx0.le] at hroot
  have hsq : Real.log X ^ 2 ≤ 4 * (X : ℝ) := by
    have hl : Real.log X ≤ 2 * Real.sqrt X := by linarith
    nlinarith [pow_le_pow_left₀ hlog.le hl 2, Real.sq_sqrt hx0.le]
  rw [size, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < Real.log X^2)]
  linarith only [mul_le_mul_of_nonneg_left hsq hx0.le]

theorem select_both (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (U : ℝ), 3 ≤ X → (X : ℝ) ≤ U →
      C * (size X)^2 ≤ U → 0 < Ncount 0 U →
      SupportBounds A X (row X) (starts X) →
      SupportBounds A X (powers X) (powers X) →
      IntegralBound A X U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) := by
  have ha : 0 < A := by linarith
  obtain ⟨C, hC, hc⟩ := select_at_scale (6 * A^2) (by positivity)
  refine ⟨C, by nlinarith [mul_le_mul_of_nonneg_left hA ha.le], ?_⟩
  intro X U hx hU hscale hN h₁ h₂ hi
  have apply_arm {V W : Finset ℕ} {f : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
      (s : Arm X V W f c) (hb : SupportBounds A X V W) :
      ∃ t ∈ Set.Icc U (2 * U), round (average t f).re = (TwinDelta.delta X : ℤ) := by
    refine hc _ U (size_bounds hx).1 hscale f (TwinDelta.delta X) ?_
      (s.integral_bound hA hx hU hN hb hi)
    intro z _
    calc
      _ ≤ _ := s.signal_le z
      _ ≤ 2 * (A * (size X)^2) := mul_le_mul_of_nonneg_left hb.card (by norm_num)
      _ = (2 * A) * (size X)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hA ha.le] : 2 * A ≤ 6 * A^2) (sq_nonneg _)
  exact ⟨apply_arm (first_arm hx) h₁, apply_arm (second_arm hx) h₂⟩

theorem eventually_both (A : ℝ) (hA : 1 ≤ A)
    (ha : ∀ᶠ X : ℕ in atTop, SupportBounds A X (row X) (starts X) ∧
      SupportBounds A X (powers X) (powers X))
    (hi : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound A X U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) := by
  obtain ⟨C, hC, hc⟩ := select_both A hA
  refine ⟨max 4 C, hC.trans (le_max_right _ _), ?_⟩
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually eventually_count_pos
  filter_upwards [ha, hi, hn, eventually_ge_atTop (3:ℕ)] with X hs hh hN hx
  intro U hU
  have hu : (X : ℝ) ≤ U :=
    (size_bounds hx).2.trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ C) (sq_nonneg _)).trans hU)
  have hcU : C * (size X)^2 ≤ U :=
    (mul_le_mul_of_nonneg_right (le_max_right 4 _) (sq_nonneg _)).trans hU
  exact hc X U hx hu hcU (hN.trans_le (Ncount_mono le_rfl hu)) hs.1 hs.2
    (hh U ((le_mul_of_one_le_left (sq_nonneg _) hC).trans hcU))

end RiemannResearch.Analysis.SelectedRecovery
