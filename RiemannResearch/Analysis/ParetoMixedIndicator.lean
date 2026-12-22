import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.ParetoMixedFixedDegree
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroTriangularIntegral
import RiemannResearch.Analysis.CumulativeFejerCriterion
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Equal-ordinate indicator and the strict signed prime margin

Source: user-provided question about the limit in the mixed prime-ordinate
sum. The product index is independent of the number of points in a Palm
determinant. We compare the two inverse Fourier readings only after
subtracting their common integer collision count. No simplicity input.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMixed
open PrimeMultiplicity ActualZeroOrdinate ActualZeroCollisionCertificate
open OrdinateCollisionCertificate

/-- Spectral factor in each individual term of the mixed sum. -/
def K (k : ℕ) (d : ℝ) := window k d * kernel 1 d

theorem K_bounds (k : ℕ) (d : ℝ) : 0 ≤ K k d ∧ K k d ≤ rate d ^ (k+1) := by
  have aux (a : ℝ) (h : 0 < a) (hu : a ≤ 2) : kernel a d ≤ rate d := by
    rw [kernel, rate, div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : a^2 ≤ 4 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg d)]
  have hq : 0 ≤ rate d := by unfold rate; positivity
  induction k with
  | zero =>
    simpa only [K, window, one_mul, zero_add, pow_one] using
      And.intro (kernel_nonneg 1 d) (aux 1 zero_lt_one (by norm_num))
  | succ k ih =>
    have hw := width_bounds (k+1)
    have he : K (k+1) d = K k d * kernel (width (k+1)) d := by
      unfold K
      rw [window]
      ring
    rw [he, pow_succ _ (k+1)]
    exact ⟨mul_nonneg ih.1 (kernel_nonneg _ _),
      mul_le_mul ih.2 (aux _ (zero_lt_one.trans hw.1) hw.2)
        (kernel_nonneg _ _) (pow_nonneg hq _)⟩

@[simp] theorem K_zero (k : ℕ) : K k 0 = 1 := by
  have h : window k 0 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hp := zero_lt_one.trans (width_bounds (k+1)).1
      simp [window, ih, kernel, hp.ne']
  simp [K, h, kernel]

theorem K_limit (d : ℝ) :
    Tendsto (fun k => K k d) atTop (𝓝 (if d = 0 then 1 else 0)) := by
  by_cases hd : d = 0
  · simp [hd]
  rw [if_neg hd]
  have hp : 0 ≤ rate d := by unfold rate; positivity
  have hq : rate d < 1 := by
    rw [rate, div_lt_one (by positivity)]
    linarith [sq_pos_of_ne_zero hd]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const (rate d)
  rw [zero_mul] at h
  exact squeeze_zero (fun k => (K_bounds k d).1)
    (fun k => by simpa only [pow_succ] using (K_bounds k d).2) h

/-- Strictly positive exactly when the original signed test passes. -/
def margin (k : ℕ) (T : ℝ) :=
  M k T - (A k T - (Ncount 0 T : ℝ) - 2)

theorem margin_exact (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    margin k T = 2 - (E T : ℝ) - G k T := by
  rw [margin, signed_split rh]
  ring

/-- Fixed height first. A single double zero leaves limiting margin zero. -/
theorem margin_limit (rh : RiemannHypothesis) (T : ℝ) :
    Tendsto (fun k => margin k T) atTop (𝓝 (2 - (E T : ℝ))) := by
  simpa only [margin_exact rh, sub_zero] using
    (G_limit rh T).const_sub (2 - (E T : ℝ))

theorem obstruction (rh : RiemannHypothesis) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (hm : 2 ≤ zeroMult z) (k : ℕ) : margin k T ≤ 0 := by
  have h : 2 ≤ E T := two_le_multiplicityExcess _ _ hz hm
  have hr : (2:ℝ) ≤ E T := by exact_mod_cast h
  rw [margin_exact rh]
  linarith [G_nonneg k T]

/-- Checkable sufficient resolution condition without using E in the test. -/
def Resolves (T : ℝ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Separated T δ ∧ rate δ ^ k * D 0 T < 1

theorem eventually_resolves (T : ℝ) : ∀ᶠ k : ℕ in atTop, Resolves T k := by
  obtain ⟨δ,hd,hs⟩ := separation_exists T
  obtain ⟨hp,hq⟩ := rate_bounds hd
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).mul_const (D 0 T)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with k hk
  exact ⟨δ,hd,hs,hk⟩

theorem resolved_error (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hk : Resolves T k) : 0 ≤ G k T ∧ G k T < 1 := by
  obtain ⟨δ,hd,hs,hq⟩ := hk
  exact ⟨G_nonneg k T,(G_bound rh hs hd k).trans_lt hq⟩

theorem resolved_floor (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hk : Resolves T k) : ⌊D k T⌋₊ = E T := by
  rw [D_eq rh]
  obtain ⟨h₀,h₁⟩ := resolved_error rh hk
  exact Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (E T : ℝ) + G k T) |>.mpr
    ⟨le_add_of_nonneg_right h₀, by linarith only [h₁]⟩

/-- The sign of the resolved margin has a gap. -/
theorem resolved_dichotomy (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hk : Resolves T k) :
    (E T = 0 ∧ 1 < margin k T) ∨ (2 ≤ E T ∧ margin k T ≤ 0) := by
  obtain ⟨h₀,h₁⟩ := resolved_error rh hk
  have he : Even (E T) := multiplicityExcess_even _ _
  obtain ⟨n,hn⟩ := he
  rcases eq_or_ne (E T) 0 with h | h
  · left
    refine ⟨h,?_⟩
    rw [margin_exact rh, h, Nat.cast_zero]
    linarith
  · have hm : 2 ≤ E T := by omega
    have hr : (2:ℝ) ≤ E T := by exact_mod_cast hm
    right
    refine ⟨hm,?_⟩
    rw [margin_exact rh]
    linarith

theorem strict_iff_resolved (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hk : Resolves T k) : Pass k T ↔ E T = 0 := by
  rw [Pass, ← sub_pos]
  change 0 < margin k T ↔ _
  rcases resolved_dichotomy rh hk with h|h
  · exact iff_of_true (by linarith [h.2]) h.1
  · exact iff_of_false (not_lt.mpr h.2) (by omega)

/-- The bandwidth in the sine transform can grow independently of the
divided-difference index. Both readings retain every equal-height tie. -/
theorem sine_mixed_limit (rh : RiemannHypothesis) (T : ℝ)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) :
    Tendsto (fun k => actualTriangularEnergy T (R k) - (A k T - M k T))
      atTop (𝓝 0) := by
  have h := ((actualTriangularEnergy_tendsto_actualCollision T).comp hr).sub
    (energy_limit rh T)
  simpa only [Function.comp_apply, sub_self, energy_eq] using h

/-- Finite comparison of both inverse Fourier tests with the same atom. -/
theorem sine_mixed_floor (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hk : Resolves T k) :
    ∀ᶠ R : ℝ in atTop, ⌊actualTriangularEnergy T R⌋₊ = Ncount 0 T + ⌊D k T⌋₊ := by
  rw [resolved_floor rh hk, ← diagonal rh]
  have hh : (actualCollision T : ℝ) < (actualCollision T : ℝ) + 1 := by linarith
  filter_upwards [(actualTriangularEnergy_tendsto_actualCollision T).eventually_lt_const hh,
      eventually_gt_atTop (0 : ℝ)] with R hu hr
  have hl : (actualCollision T : ℝ) ≤ actualTriangularEnergy T R := by
    rw [actualTriangularEnergy_eq_finiteBandEnergy T hr]
    exact collision_le_sincEnergy (copyOrdinate T) _
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr ⟨hl,hu⟩

/-- Resolution can be chosen before asking the signed lower-bound question. -/
theorem schedule_iff (rh : RiemannHypothesis) (k : ℝ → ℕ)
    (hk : ∀ T, Resolves T (k T)) :
    (∃ᶠ T : ℝ in atTop, Pass (k T) T) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← cofinal_iff rh]
  constructor
  · exact fun h => h.mono (fun T ht => ⟨k T, ht⟩)
  · intro h
    refine h.mono fun T ht => (strict_iff_resolved rh (hk T)).mpr ?_
    have hu := (cutoff_iff rh T).mp ht
    rw [diagonal rh] at hu
    obtain ⟨n,hn⟩ : Even (E T) := multiplicityExcess_even _ _
    omega

/-- Any sequence of passing indices must eventually exceed each fixed
index as the cutoff increases. -/
theorem must_grow (rh : RiemannHypothesis) (b : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ k ≤ b, ¬ Pass k T := by
  induction b with
  | zero =>
    filter_upwards [eventually_reverse rh 0] with T h k hk
    have he : k = 0 := by omega
    subst k
    exact not_lt_of_ge h.le
  | succ b ih =>
    filter_upwards [ih, eventually_reverse rh (b+1)] with T h h' k hk
    by_cases he : k = b+1
    · subst k
      exact not_lt_of_ge h'.le
    exact h k (by omega)

/-- info: 'RiemannResearch.Analysis.ParetoMixed.K_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms K_limit

/-- info: 'RiemannResearch.Analysis.ParetoMixed.margin_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms margin_limit

/-- info: 'RiemannResearch.Analysis.ParetoMixed.strict_iff_resolved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_iff_resolved

/-- info: 'RiemannResearch.Analysis.ParetoMixed.sine_mixed_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_mixed_floor

/-- info: 'RiemannResearch.Analysis.ParetoMixed.schedule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_iff

/-- info: 'RiemannResearch.Analysis.ParetoMixed.must_grow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms must_grow

end RiemannResearch.Analysis.ParetoMixed
