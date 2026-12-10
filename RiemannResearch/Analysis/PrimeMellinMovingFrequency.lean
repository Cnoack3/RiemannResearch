import RiemannResearch.Analysis.CoshTaylorRemainder
import RiemannResearch.Analysis.PrimeMellinReflectedCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving frequencies in reflected Mellin windows

At a fixed ordinate, the quadratic coefficient of the complete reflected jump
counts horizontal displacements with analytic multiplicity. A squared window
reading therefore has a fourth-order frequency normalization.

The reflected finite-cutoff identity and the physical window convention come
from `PrimeMellinReflectedCutoff` and `PrimeMellinSlidingEnergy`. The Taylor
comparison uses the positive even series in `CoshTaylorRemainder`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeMellinMovingFrequency
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps PrimeMellinWindowEnergy
open PrimeMellinSlidingEnergy PrimeMellinSlidingCutoff

/-- Multiplicity-weighted second horizontal moment at one actual ordinate. -/
def fiberSecondMoment (t : ℝ) : ℝ :=
  ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2

/-- The complete positive part of the cosh series after its quadratic term. -/
def fiberTaylorTail (t u : ℝ) : ℝ :=
  ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℝ) *
    Real.coshTaylorRemainder 1 (u * (ρ.re - 1 / 2))

private theorem fiberSecondMoment_nonneg (t : ℝ) : 0 ≤ fiberSecondMoment t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem fiberTaylorTail_nonneg (t u : ℝ) : 0 ≤ fiberTaylorTail t u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.coshTaylorRemainder_nonneg _ _)

/-- The signed jump recovers the entire fiber, including the exact Taylor remainder. -/
theorem jumpExcess_quadratic_remainder {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (t u : ℝ) :
    jumpExcess A u t = (u ^ 2 / 2) * fiberSecondMoment t + fiberTaylorTail t u := by
  classical
  rw [jumpExcess, prime_jump_excess_eq hA hb, fiberSecondMoment, fiberTaylorTail,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [singleCharge, coshDefect, Real.coshTaylorRemainder_one]
  ring

private theorem fiberTaylorTail_le (t u : ℝ) (hu : |u| ≤ 1) :
    fiberTaylorTail t u ≤ u ^ 4 * fiberTaylorTail t 1 := by
  classical
  unfold fiberTaylorTail
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  let x := ρ.re - 1 / 2
  have he : Real.coshTaylorRemainder 1 (u * x) =
      Real.coshTaylorRemainder 1 (|u| * x) := by
    rw [← Real.coshTaylorRemainder_abs 1 (u * x),
      ← Real.coshTaylorRemainder_abs 1 (|u| * x)]
    simp only [abs_mul, abs_abs]
  have hp : |u| ^ 4 = u ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hr := Real.coshTaylorRemainder_mul_le 1 |u| x (abs_nonneg u) hu
  change Real.coshTaylorRemainder 1 (|u| * x) ≤ |u| ^ 4 * _ at hr
  rw [← he, hp] at hr
  simpa only [x, one_mul, mul_left_comm] using
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (zeroMult ρ) : (0 : ℝ) ≤ _)

/-- Frequency-normalized jump at a single height. Its limit is the second moment. -/
def normalizedJump (A u t : ℝ) : ℝ := 2 * jumpExcess A u t / u ^ 2

private theorem normalizedJump_sub {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (t : ℝ) :
    normalizedJump A u t - fiberSecondMoment t = 2 * fiberTaylorTail t u / u ^ 2 := by
  rw [normalizedJump, jumpExcess_quadratic_remainder hA hb]
  field_simp [hu]
  ring

theorem fiberSecondMoment_le_normalizedJump {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (t : ℝ) : fiberSecondMoment t ≤ normalizedJump A u t := by
  apply sub_nonneg.mp
  rw [normalizedJump_sub hA hb hu]
  exact div_nonneg (mul_nonneg (by norm_num) (fiberTaylorTail_nonneg _ _)) (sq_nonneg _)

theorem normalizedJump_sub_le {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (hu' : |u| ≤ 1) (t : ℝ) :
    normalizedJump A u t - fiberSecondMoment t ≤ 2 * u ^ 2 * fiberTaylorTail t 1 := by
  rw [normalizedJump_sub hA hb hu]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hu)).mpr
  nlinarith only [fiberTaylorTail_le t u hu']

theorem normalizedJump_tendsto {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ)
    (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ i in l, u i ≠ 0) :
    Tendsto (fun i => normalizedJump A (u i) t) l (𝓝 (fiberSecondMoment t)) := by
  have hsmall : ∀ᶠ i in l, |u i| ≤ 1 := by
    have ha : Tendsto (fun i => |u i|) l (𝓝 0) := by simpa using hu.abs
    exact (ha.eventually_lt_const zero_lt_one).mono fun _ h => h.le
  have hbound : Tendsto (fun i => 2 * (u i) ^ 2 * fiberTaylorTail t 1) l (𝓝 0) := by
    simpa using (((hu.pow 2).const_mul 2).mul_const (fiberTaylorTail t 1))
  have hd : Tendsto (fun i => normalizedJump A (u i) t - fiberSecondMoment t) l (𝓝 0) :=
    squeeze_zero'
      (hn.mono fun _ h => sub_nonneg.mpr (fiberSecondMoment_le_normalizedJump hA hb h t))
      ((hn.and hsmall).mono fun _ h => normalizedJump_sub_le hA hb h.1 h.2 t) hbound
  simpa using hd.add_const (fiberSecondMoment t)

/-- Normalization for a squared reflected window reading at a nonzero frequency. -/
def normalizedReflectedEnergy (X : ℕ) (A T u h : ℝ) : ℝ :=
  4 * reflectedFiniteEnergy X A T u h / u ^ 4

/-- All zero occurrences with a common ordinate are combined before squaring. -/
def horizontalDiagonal (T : ℝ) : ℝ :=
  ∑ t ∈ windowHeights 0 T, fiberSecondMoment t ^ 2

private theorem normalizedReflectedEnergy_eq {A T u h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hAT : A ≤ T) (hu : u ≠ 0) (hh : 0 < h) (X : ℕ) :
    normalizedReflectedEnergy X A T u h =
      slidingEnergy (windowHeights 0 T) (normalizedJump A u) h := by
  classical
  rw [normalizedReflectedEnergy, reflectedFiniteEnergy_eq hA hb hAT hh.le,
    slidingEnergy_eq _ _ hh, slidingEnergy_eq _ _ hh]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold normalizedJump
  field_simp [hu]
  ring

/-- Excess over the quadratic approximation at the edge of the critical strip
and unit frequency. -/
def stripError : ℝ := 8 * (Real.cosh (1 / 2) - 1) - 1

private theorem fiberTaylorTail_one_le (t : ℝ) :
    2 * fiberTaylorTail t 1 ≤ stripError * fiberSecondMoment t := by
  classical
  unfold fiberTaylorTail fiberSecondMoment
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  have hd := displacement_lt_half (Finset.mem_filter.mp hρ).1
  have hs : (ρ.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_abs (ρ.re - 1 / 2), abs_nonneg (ρ.re - 1 / 2)]
  have hc := Real.cosh_mul_sub_one_le_sharp 1 (ρ.re - 1 / 2) hs
  simp only [abs_one, one_mul] at hc
  have he : 2 * Real.coshTaylorRemainder 1 (1 * (ρ.re - 1 / 2)) ≤
      stripError * (ρ.re - 1 / 2) ^ 2 := by
    rw [Real.coshTaylorRemainder_one, one_mul, stripError]
    nlinarith only [hc]
  calc
    _ = (zeroMult ρ : ℝ) * (2 * Real.coshTaylorRemainder 1 (1 * (ρ.re - 1 / 2))) := by ring
    _ ≤ (zeroMult ρ : ℝ) * (stripError * (ρ.re - 1 / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem scaled_slidingEnergy_le (s : Finset ℝ) (a b : ℝ → ℝ) (c : ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hab : ∀ x ∈ s, a x ≤ c * b x) {h : ℝ} (hh : 0 < h) :
    slidingEnergy s a h ≤ c ^ 2 * slidingEnergy s b h := by
  classical
  rw [slidingEnergy_eq _ _ hh, slidingEnergy_eq _ _ hh]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  calc
    _ ≤ ((c * b x) * (c * b y)) * max (1 - |x - y| / h) 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hab x hx) (hab y hy)
        (ha y hy) ((ha x hx).trans (hab x hx))) (le_max_right _ _)
    _ = _ := by ring

/-- The relative calibration error is uniform in height, width and prime cutoff.
Both sides include every overlap between distinct observed heights. -/
theorem normalizedReflectedEnergy_comparison {A T u h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hAT : A ≤ T) (hh : 0 < h) (hu : u ≠ 0) (hs : |u| ≤ 1) (X : ℕ) :
    let Q := slidingEnergy (windowHeights 0 T) fiberSecondMoment h
    Q ≤ normalizedReflectedEnergy X A T u h ∧
      normalizedReflectedEnergy X A T u h ≤ (1 + stripError * u ^ 2) ^ 2 * Q := by
  dsimp only
  rw [normalizedReflectedEnergy_eq hA hb hAT hu hh]
  constructor
  · simpa only [one_pow, one_mul] using
      scaled_slidingEnergy_le (windowHeights 0 T) fiberSecondMoment (normalizedJump A u) 1
        (fun t _ => fiberSecondMoment_nonneg t)
        (fun t _ => (fiberSecondMoment_le_normalizedJump hA hb hu t).trans_eq (one_mul _).symm) hh
  · apply scaled_slidingEnergy_le _ _ _ _ _ _ hh
    · exact fun t _ => (fiberSecondMoment_nonneg t).trans
        (fiberSecondMoment_le_normalizedJump hA hb hu t)
    · intro t _
      have he := normalizedJump_sub_le hA hb hu hs t
      have hc := mul_le_mul_of_nonneg_left (fiberTaylorTail_one_le t) (sq_nonneg u)
      nlinarith only [he, hc]

theorem horizontalDiagonal_le_normalizedEnergy {A T u h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hAT : A ≤ T) (hu : u ≠ 0) (hh : 0 < h) (X : ℕ) :
    horizontalDiagonal T ≤ normalizedReflectedEnergy X A T u h := by
  rw [normalizedReflectedEnergy_eq hA hb hAT hu hh, horizontalDiagonal]
  calc
    _ ≤ ∑ t ∈ windowHeights 0 T, normalizedJump A u t ^ 2 :=
      Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (fiberSecondMoment_nonneg t)
        (fiberSecondMoment_le_normalizedJump hA hb hu t) 2
    _ ≤ _ := diagonal_le_slidingEnergy _ _ (fun t _ =>
      (fiberSecondMoment_nonneg t).trans (fiberSecondMoment_le_normalizedJump hA hb hu t)) hh

private theorem overlap_tendsto {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hlim : Tendsto h l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < h i) (x y : ℝ) :
    Tendsto (fun i => max (1 - |x - y| / h i) 0) l (𝓝 (if x = y then 1 else 0)) := by
  classical
  by_cases he : x = y
  · subst y
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
  · rw [if_neg he]
    apply tendsto_const_nhds.congr'
    filter_upwards [hp, hlim.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr he))]
      with i hi hgap
    exact (max_eq_right (sub_nonpos.mpr ((one_le_div hi).mpr hgap.le))).symm

/-- On any fixed height interval, sending both the nonzero frequency and the
positive physical width to zero recovers the squared fiber moments.
The finite prime cutoff may vary with both parameters. -/
theorem normalizedReflectedEnergy_tendsto {ι : Type*} {l : Filter ι} {A T : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hAT : A ≤ T) (X : ι → ℕ) {u h : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ i in l, u i ≠ 0)
    (hh : Tendsto h l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < h i) :
    Tendsto (fun i => normalizedReflectedEnergy (X i) A T (u i) (h i)) l
      (𝓝 (horizontalDiagonal T)) := by
  classical
  let s := windowHeights 0 T
  have hs : Tendsto (fun i => ∑ x ∈ s, ∑ y ∈ s,
      normalizedJump A (u i) x * normalizedJump A (u i) y *
        max (1 - |x - y| / h i) 0) l
      (𝓝 (∑ x ∈ s, ∑ y ∈ s, fiberSecondMoment x * fiberSecondMoment y *
        (if x = y then 1 else 0))) := by
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetSum
    intro y _
    exact ((normalizedJump_tendsto hA hb x hu hn).mul
      (normalizedJump_tendsto hA hb y hu hn)).mul (overlap_tendsto hh hp x y)
  have hd : (∑ x ∈ s, ∑ y ∈ s, fiberSecondMoment x * fiberSecondMoment y *
      (if x = y then 1 else 0)) = horizontalDiagonal T := by
    unfold horizontalDiagonal
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_eq_single x]
    · simp [pow_two]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hx'
      exact (hx' hx).elim
  rw [hd] at hs
  apply hs.congr'
  filter_upwards [hn, hp] with i hi hw
  rw [normalizedReflectedEnergy_eq hA hb hAT hi hw, slidingEnergy_eq _ _ hw]

/-- The greatest lower bound over frequency and physical width is an exact
multiplicity-sensitive horizontal statistic at the given height cutoff. -/
theorem horizontalDiagonal_isGLB {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (X : ℕ) :
    IsGLB {e : ℝ | ∃ u h : ℝ, u ≠ 0 ∧ 0 < h ∧ e = normalizedReflectedEnergy X A T u h}
      (horizontalDiagonal T) := by
  constructor
  · rintro e ⟨u, h, hu, hh, rfl⟩
    exact horizontalDiagonal_le_normalizedEnergy hA hb hAT hu hh X
  · intro b hbound
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hlim := normalizedReflectedEnergy_tendsto hA hb hAT (fun _ : ℕ => X)
      hr (Eventually.of_forall fun n => (hp n).ne') hr (Eventually.of_forall hp)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      (fun n => hbound ⟨r n, r n, (hp n).ne', hp n, rfl⟩)

/-- At arbitrary moving nonzero frequencies, fourth-order normalization
preserves a uniform floor for every fixed off-line zero. -/
theorem cofinal_normalizedReflectedEnergy_iff_RH {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (X : ℕ → ℕ) {T u h : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hAT : ∀ n, A ≤ T n) (hu : ∀ n, u n ≠ 0) (hh : ∀ n, 0 < h n) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      normalizedReflectedEnergy (X n) A (T n) (u n) (h n) < ε) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro hs
    apply (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp
    intro B ρ hρ
    by_contra hoff
    let q := (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2
    have hq : 0 < q := mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hoff))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hT) B)
    obtain ⟨n, hn, he⟩ := hs _ (sq_pos_of_pos hq) N
    have hr := cutoff_subset_of_le (hN n hn) hρ
    have hz := mem_cutoff.mp hρ
    have hf : ρ ∈ ordinateFiber ρ.im :=
      Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz.1, hz.2.1, le_rfl⟩, rfl⟩
    have hw : ρ.im ∈ windowHeights 0 (T n) :=
      Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hr, hz.2.1.le⟩, rfl⟩
    have hle : q ≤ fiberSecondMoment ρ.im :=
      Finset.single_le_sum (f := fun z : ℂ => (zeroMult z : ℝ) * (z.re - 1 / 2) ^ 2)
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hf
    have hd : fiberSecondMoment ρ.im ^ 2 ≤ horizontalDiagonal (T n) :=
      Finset.single_le_sum (fun x _ => sq_nonneg (fiberSecondMoment x)) hw
    exact (not_lt_of_ge (((pow_le_pow_left₀ hq.le hle 2).trans hd).trans
      (horizontalDiagonal_le_normalizedEnergy hA hb (hAT n) (hu n) (hh n) (X n)))) he
  · intro hr ε hε N
    have hz (x : ℝ) : jumpExcess A (u N) x = 0 :=
      sub_eq_zero.mpr ((all_one_prime_jumps_iff_RH hA hb (hu N)).mpr hr x)
    refine ⟨N, le_rfl, ?_⟩
    simp [normalizedReflectedEnergy, reflectedFiniteEnergy_eq hA hb (hAT N) (hh N).le,
      slidingEnergy_eq _ _ (hh N), hz, hε]

private theorem jumpExcess_le_frequency_sq {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : |u| ≤ 1) (t : ℝ) : jumpExcess A u t ≤ u ^ 2 * jumpExcess A 1 t := by
  have h2 : u ^ 2 ≤ 1 := by
    nlinarith only [sq_abs u, mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
  have h4 : u ^ 4 ≤ u ^ 2 := by
    calc
      u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := one_mul _
  rw [jumpExcess_quadratic_remainder hA hb t u, jumpExcess_quadratic_remainder hA hb t 1]
  nlinarith only [fiberTaylorTail_le t u hu,
    mul_le_mul_of_nonneg_right h4 (fiberTaylorTail_nonneg t 1)]

/-- The small-frequency fourth-power upper bound is uniform in both the
height cutoff and the physical width, with the same window measured at frequency one. -/
theorem reflectedFiniteEnergy_le_frequency_fourth {A T u h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hAT : A ≤ T) (hh : 0 < h) (hu : |u| ≤ 1) (X : ℕ) :
    reflectedFiniteEnergy X A T u h ≤ u ^ 4 * reflectedFiniteEnergy X A T 1 h := by
  rw [reflectedFiniteEnergy_eq hA hb hAT hh.le X u, reflectedFiniteEnergy_eq hA hb hAT hh.le X 1]
  have hs := scaled_slidingEnergy_le (windowHeights 0 T) (jumpExcess A u) (jumpExcess A 1) (u ^ 2)
    (fun t _ => jumpExcess_nonneg hA hb u t) (fun t _ => jumpExcess_le_frequency_sq hA hb hu t) hh
  simpa only [← pow_mul] using hs

private theorem subcritical_energy_bound {A T u h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 < h) (hu : 0 < u) (hu' : u ≤ 1) (X : ℕ) (p : ℝ) :
    reflectedFiniteEnergy X A T u h / u ^ p ≤
      u ^ ((4 : ℝ) - p) * reflectedFiniteEnergy X A T 1 h := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hu p)).mpr
  have hp : u ^ ((4 : ℝ) - p) * u ^ p = u ^ (4 : ℕ) := by
    rw [← Real.rpow_add hu, sub_add_cancel]
    norm_num
  calc
    _ ≤ u ^ (4 : ℕ) * reflectedFiniteEnergy X A T 1 h :=
      reflectedFiniteEnergy_le_frequency_fourth hA hb hAT hh
        (by simpa [abs_of_pos hu] using hu') X
    _ = _ := by rw [← hp]; ring

/-- Every smaller real exponent allows arbitrarily small readings by frequency
selection alone. Both tolerances are prescribed separately at every height. -/
theorem exists_subcritical_frequency_schedule {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (p : ℝ) (hp : p < 4) (X : ℕ → ℕ) {T h : ℕ → ℝ} (hAT : ∀ n, A ≤ T n)
    (hh : ∀ n, 0 < h n) (δ ε : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n) :
    ∃ u : ℕ → ℝ, ∀ n, 0 < u n ∧ u n < δ n ∧
      reflectedFiniteEnergy (X n) A (T n) (u n) (h n) / (u n) ^ p < ε n := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrp (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hexp : 0 < (4 : ℝ) - p := sub_pos.mpr hp
  have hc : Continuous fun x : ℝ => x ^ ((4 : ℝ) - p) := by
    fun_prop (disch := linarith)
  have hpow : Tendsto (fun k => (r k) ^ ((4 : ℝ) - p)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hexp.ne'] using (hc.tendsto 0).comp hr
  have pick (n : ℕ) : ∃ v : ℝ, 0 < v ∧ v < δ n ∧
      reflectedFiniteEnergy (X n) A (T n) v (h n) / v ^ p < ε n := by
    have hlim : Tendsto (fun k => r k ^ ((4 : ℝ) - p) *
        reflectedFiniteEnergy (X n) A (T n) 1 (h n)) atTop (𝓝 0) := by
      simpa using hpow.mul_const (reflectedFiniteEnergy (X n) A (T n) 1 (h n))
    obtain ⟨k, hk, hd, he⟩ := ((hr.eventually_lt_const zero_lt_one).and
      ((hr.eventually_lt_const (hδ n)).and (hlim.eventually_lt_const (hε n)))).exists
    exact ⟨r k, hrp k, hd, (subcritical_energy_bound hA hb (hAT n) (hh n)
      (hrp k) hk.le (X n) p).trans_lt he⟩
  choose u hu using pick
  exact ⟨u, hu⟩

/-- info: 'RiemannResearch.Analysis.PrimeMellinMovingFrequency.normalizedReflectedEnergy_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedReflectedEnergy_comparison

/-- info: 'RiemannResearch.Analysis.PrimeMellinMovingFrequency.normalizedReflectedEnergy_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedReflectedEnergy_tendsto

/-- info: 'RiemannResearch.Analysis.PrimeMellinMovingFrequency.horizontalDiagonal_isGLB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalDiagonal_isGLB

/-- info: 'RiemannResearch.Analysis.PrimeMellinMovingFrequency.cofinal_normalizedReflectedEnergy_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_normalizedReflectedEnergy_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimeMellinMovingFrequency.exists_subcritical_frequency_schedule' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_subcritical_frequency_schedule

end RiemannResearch.Analysis.PrimeMellinMovingFrequency
