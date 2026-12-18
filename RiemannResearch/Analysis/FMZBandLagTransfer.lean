import RiemannResearch.Analysis.FMZCenteredBands
import RiemannResearch.Analysis.FMZSparseLag
import RiemannResearch.Analysis.FMZBandReconstruction
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Actual RH band transfer and the lag-two endpoint

Source: user-provided refinement of commit
541a944830d595694a35ce4fe0152ca1f4927a9f. Existing RH reading_bound and band_error
supply the actual zero estimates. The asymptotic conclusions list their rate
hypotheses. Sharper limiting applications use the existing sieved reading in FMZSievedLagRecovery.
-/



set_option autoImplicit false

noncomputable section
open Finset MeasureTheory Zeta23
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

/-- Compare arbitrary frequency-dependent balanced bands with their exact
common prefix. Only the squared band error enters. -/
theorem actual_prefix_complex (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D : ℝ) (K : ℕ),
      1 ≤ X → 1 < D → 0 < K → K * D ≤ X ^ 2 →
      ∀ s : Finset ℕ, (∀ n ∈ s, 1 < n ∧ (n : ℝ) ≤ X) →
      ∀ w : AddCircle (1 : ℝ) → Fin K → Fin K → ℝ,
      (∀ x, Balanced (fun _ : Fin K => (K : ℝ)⁻¹) (w x)) →
      ∀ F : AddCircle (1 : ℝ) → ℂ, Integrable F μ →
      (∀ x, ‖F x‖ ≤
        |cross (w x) (fun j => wave s (bandRead (fun i => i * D) D j) x)
          - ‖wave s (reading (K * D)) x‖ ^ 2|) →
      ‖∫ x, F x ∂μ‖ ≤ s.card * (2 * C * X * Real.log X / D) ^ 2 := by
  obtain ⟨C, hC, h⟩ := band_error rh
  refine ⟨C, hC, ?_⟩
  intro X D K hX hD hK hH s hs w hw F hi hf
  have hD0 : 0 < D := by linarith
  apply centered_complex_error_le_card s _ w hw _ primeBit _
    (wave_center K D s) F hi hf
  intro j n hn
  have ha : (j.val : ℝ) * D = 0 ∨ 1 < (j.val : ℝ) * D := by
    by_cases hj : j.val = 0
    · exact Or.inl (by simp [hj])
    · right
      exact hD.trans_le (le_mul_of_one_le_left hD0.le
        (by exact_mod_cast Nat.pos_of_ne_zero hj))
  have ht : (j.val : ℝ) * D + D ≤ X ^ 2 := by
    have hj : (j.val : ℝ) + 1 ≤ K := by exact_mod_cast j.isLt
    have hm := mul_le_mul_of_nonneg_right hj hD0.le
    nlinarith
  have he := h X (j.val * D) D hX ha hD ht n (hs n hn).1 (hs n hn).2
  simpa [bandRead, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using he

/-- A sparse lag-two estimate for the actual masked prefix. The prime-count
factor is explicit and no asymptotic prime-counting theorem is assumed. -/
theorem actual_sparse_pairMoment (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H : ℝ),
      1 ≤ X → 1 < H → H ≤ (X : ℝ) ^ 2 →
      ∀ I : Finset ℕ, (∀ n ∈ I, 1 < n ∧ n + 2 ≤ X) →
      |pairMoment (reading H) I - (twinCount I : ℝ)| ≤
        2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) *
          (C * X * Real.log X / H) +
        (X : ℝ) * (C * X * Real.log X / H) ^ 2 := by
  obtain ⟨C, hC, h⟩ := reading_bound rh
  refine ⟨C, hC, ?_⟩
  intro X H hX hH hsq I hI
  have hH0 : 0 < H := by linarith
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX'
  apply sparse_pairMoment_error (reading H) I X (by positivity) hI
  have he (n : ℕ) (hn : 1 < n) (hnX : n ≤ X) :
      |reading H n - primeBit n| ≤ C * X * Real.log X / H := by
    have hb := h X H (.inr hH) hsq hX' n hn (Nat.cast_le.mpr hnX)
    rw [← mul_sub, abs_mul, abs_of_pos hH0] at hb
    exact (le_div_iff₀ hH0).mpr (by simpa only [mul_comm] using hb)
  intro n hn
  exact ⟨he n (hI n hn).1 (by have := (hI n hn).2; omega),
    he (n + 2) (by omega) (hI n hn).2⟩

end RiemannResearch.Analysis.FMZBands




noncomputable section
open Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling

variable {α : Type*} {l : Filter α}

/-- Compose the already proved sparse estimate with a balanced-to-prefix
coefficient error. `z` can be the real part of a complex Fourier coefficient.
The coefficient identification is supplied in `hband`. -/
theorem sparse_lag_budget
    (z : α → ℝ) (I : α → Finset ℕ) (S : α → ℕ → ℝ)
    (V P N ε : α → ℝ)
    (hε : ∀ᶠ t in l, 0 ≤ ε t)
    (hread : ∀ᶠ t in l, ∀ n ∈ I t,
      |S t n - primeBit n| ≤ ε t ∧
      |S t (n + 2) - primeBit (n + 2)| ≤ ε t)
    (hband : ∀ᶠ t in l, |z t - pairMoment (S t) (I t)| ≤ V t)
    (hmass : ∀ᶠ t in l,
      (∑ n ∈ I t, (primeBit n + primeBit (n + 2))) ≤ 2 * P t)
    (hcard : ∀ᶠ t in l, ((I t).card : ℝ) ≤ N t) :
    ∀ᶠ t in l, |z t - (twinCount (I t) : ℝ)| ≤
      V t + 2 * (P t * ε t) + N t * (ε t) ^ 2 := by
  filter_upwards [hε, hread, hband, hmass, hcard] with t he hr hb hm hc
  have hs := sparseError (S t) (I t) hr
  have htri : |z t - (twinCount (I t) : ℝ)| ≤
      |z t - pairMoment (S t) (I t)| +
      |pairMoment (S t) (I t) - (twinCount (I t) : ℝ)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (z t - pairMoment (S t) (I t))
        (pairMoment (S t) (I t) - (twinCount (I t) : ℝ))
  have hlin := mul_le_mul_of_nonneg_left hm he
  have hquad := mul_le_mul_of_nonneg_right hc (sq_nonneg (ε t))
  nlinarith

/-- The absolute error tends to zero when its three explicit budgets do.
No RH or prime-counting assumption is hidden in this abstract implication. -/
theorem lag_error_tendsto_zero
    (z : α → ℝ) (count : α → ℕ) (V P N ε : α → ℝ)
    (hbound : ∀ᶠ t in l, |z t - (count t : ℝ)| ≤
      V t + 2 * (P t * ε t) + N t * (ε t) ^ 2)
    (hV : Tendsto V l (𝓝 0))
    (hP : Tendsto (fun t => P t * ε t) l (𝓝 0))
    (hQ : Tendsto (fun t => N t * (ε t) ^ 2) l (𝓝 0)) :
    Tendsto (fun t => z t - (count t : ℝ)) l (𝓝 0) := by
  have hbudget : Tendsto
      (fun t => V t + 2 * (P t * ε t) + N t * (ε t) ^ 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_add, add_zero] using
      (hV.add (hP.const_mul 2)).add hQ
  refine squeeze_zero_norm' ?_ hbudget
  simpa only [Real.norm_eq_abs] using hbound

theorem lag_eventually_half
    {z : α → ℝ} {count : α → ℕ}
    (h : Tendsto (fun t => z t - (count t : ℝ)) l (𝓝 0)) :
    ∀ᶠ t in l, |z t - (count t : ℝ)| < 1 / 2 := by
  have ha : Tendsto (fun t => |z t - (count t : ℝ)|) l (𝓝 0) := by
    simpa only [abs_zero] using h.abs
  exact ha.eventually_lt_const (by norm_num)

/-- An integer lying strictly within one half is unique. This avoids reliance
on the convention chosen by a rounding API at half-integer ties. -/
theorem int_eq_of_half_near
    {x : ℝ} {m n : ℤ}
    (hm : |x - (m : ℝ)| < 1 / 2)
    (hn : |x - (n : ℝ)| < 1 / 2) : m = n := by
  obtain ⟨hm₁, hm₂⟩ := abs_lt.mp hm
  obtain ⟨hn₁, hn₂⟩ := abs_lt.mp hn
  have hmn : (m : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm : (n : ℝ) < (m : ℝ) + 1 := by linarith
  have hmn' : m < n + 1 := by exact_mod_cast hmn
  have hnm' : n < m + 1 := by exact_mod_cast hnm
  omega

/-- Eventual exact recovery as the unique integer in the open half interval.
The recovered integer is explicitly the supplied finite count. -/
theorem lag_eventually_integer_recovery
    {z : α → ℝ} {count : α → ℕ}
    (h : Tendsto (fun t => z t - (count t : ℝ)) l (𝓝 0)) :
    ∀ᶠ t in l, ∀ k : ℤ,
      |z t - (k : ℝ)| < 1 / 2 ↔ k = (count t : ℤ) := by
  filter_upwards [lag_eventually_half h] with t ht k
  constructor
  · intro hk
    exact int_eq_of_half_near hk (by simpa only [Int.cast_natCast] using ht)
  · rintro rfl
    simpa only [Int.cast_natCast] using ht

/-- The existing prime-specific half-threshold criterion applies to any
candidate-start family once the absolute reconstruction error vanishes. -/
theorem lag_eventually_positive_iff
    {z : α → ℝ} {I : α → Finset ℕ}
    (h : Tendsto (fun t => z t - (twinCount (I t) : ℝ)) l (𝓝 0)) :
    ∀ᶠ t in l, 1 / 2 < z t ↔
      ∃ p ∈ I t, p.Prime ∧ (p + 2).Prime := by
  filter_upwards [lag_eventually_half h] with t ht
  exact half_iff ht

/-- A bounded absolute transfer already preserves cofinal unboundedness.
This result does not require the stronger error-to-zero conclusion. -/
theorem cofinal_unbounded_iff_of_bounded_error
    {u v : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, |u n - v n| ≤ B) :
    (∀ A : ℝ, ∀ M : ℕ, ∃ n ≥ M, A < u n) ↔
      (∀ A : ℝ, ∀ M : ℕ, ∃ n ≥ M, A < v n) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  constructor
  · intro hu A M
    obtain ⟨n, hn, hA⟩ := hu (A + B) (max M M₀)
    have hb := abs_le.mp (hM₀ n ((le_max_right M M₀).trans hn))
    refine ⟨n, (le_max_left M M₀).trans hn, ?_⟩
    linarith
  · intro hv A M
    obtain ⟨n, hn, hA⟩ := hv (A + B) (max M M₀)
    have hb := abs_le.mp (hM₀ n ((le_max_right M M₀).trans hn))
    refine ⟨n, (le_max_left M M₀).trans hn, ?_⟩
    linarith

/-- Existing dyadic prime-word machinery turns eventual half accuracy into
the exact remaining signed lower-bound obligation for infinitely many twins. -/
theorem twins_iff_dyadic_lag
    {z : ℕ → ℝ}
    (h : Tendsto (fun j => z j - (twinCount (dyadic j) : ℝ)) atTop (𝓝 0)) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1 / 2 < z j := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (lag_eventually_half h)
  exact twins_iff_moments (M := M) hM

end RiemannResearch.Analysis.FMZBands

noncomputable section
open Finset MeasureTheory Zeta23
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

def bandField (X : ℕ) (D : ℝ) (K : ℕ)
    (w : AddCircle (1 : ℝ) → Fin K → Fin K → ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  cross (w x) (fun j => wave (Icc 2 X) (bandRead (fun i => i * D) D j) x)

def bandLagTwo (X : ℕ) (D : ℝ) (K : ℕ)
    (w : AddCircle (1 : ℝ) → Fin K → Fin K → ℝ) : ℂ :=
  fourierCoeff (fun x => (bandField X D K w x : ℂ)) 2

/-- The complete complex lag-two coefficient is controlled, even when the
chosen coupling is not an even function of frequency. -/
theorem actual_prefix_lag_two (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (D : ℝ) (K : ℕ),
      1 ≤ X → 1 < D → 0 < K → K * D ≤ (X : ℝ) ^ 2 →
      ∀ w : AddCircle (1 : ℝ) → Fin K → Fin K → ℝ,
      (∀ x, Balanced (fun _ : Fin K => (K : ℝ)⁻¹) (w x)) →
      Integrable (fun x => fourier (-2) x * (bandField X D K w x : ℂ)) μ →
      ‖bandLagTwo X D K w -
        ((pairMoment (reading (K * D)) (Icc 2 (X - 2)) : ℝ) : ℂ)‖ ≤
        (X : ℝ) * (2 * C * X * Real.log X / D) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := actual_prefix_complex rh
  refine ⟨C, hC, ?_⟩
  intro X D K hX hD hK hH w hw hi
  let V (x : AddCircle (1 : ℝ)) : ℝ := ‖wave (Icc 2 X) (reading (K * D)) x‖ ^ 2
  have hv : Integrable (fun x => fourier (-2) x * (V x : ℂ)) μ :=
    (show Continuous (fun x => fourier (-2) x * (V x : ℂ)) by
      have hV : Continuous V := (continuous_wave (Icc 2 X) (reading (K * D))).norm.pow 2
      exact (show Continuous (fun x : AddCircle (1 : ℝ) => fourier (-2) x) by fun_prop).mul
        (Complex.continuous_ofReal.comp hV)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  let F (x : AddCircle (1 : ℝ)) : ℂ :=
    fourier (-2) x * ((bandField X D K w x - V x : ℝ) : ℂ)
  have hF : Integrable F μ := by
    simp only [F, Complex.ofReal_sub, mul_sub]
    exact hi.sub hv
  have hcoeff : fourierCoeff (fun x => (V x : ℂ)) 2 =
      ((pairMoment (reading (K * D)) (Icc 2 (X - 2)) : ℝ) : ℂ) := by
    simpa [V, pairMoment] using fourierCoeff_wave_Icc_norm_sq X 2 (reading (K * D))
  have herr := hc X D K (by exact_mod_cast hX) hD hK hH (Icc 2 X)
    (fun n hn => ⟨by have := (mem_Icc.mp hn).1; omega,
      Nat.cast_le.mpr (mem_Icc.mp hn).2⟩) w hw F hF
    (fun x => by
      simpa only [F, bandField, V, fourier_mul_real_norm] using
        (le_rfl : |bandField X D K w x - V x| ≤ |bandField X D K w x - V x|))
  have hcard : (Icc 2 X).card ≤ X := by
    have hs : Icc 2 X ⊆ Ioc 0 X := by
      intro n hn
      exact mem_Ioc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩
    simpa using card_le_card hs
  rw [bandLagTwo, ← hcoeff, fourierCoeff_real_sub _ _ 2 hi hv]
  exact herr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _))

/-- Compose a complex band-to-prefix bound with the sparse prime error. -/
theorem lag_two_total_error (z : ℂ) (S : ℕ → ℝ) (I : Finset ℕ) (X : ℕ)
    {V ε : ℝ} (hε : 0 ≤ ε)
    (hI : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ X)
    (hS : ∀ n ∈ I, |S n - primeBit n| ≤ ε ∧
      |S (n + 2) - primeBit (n + 2)| ≤ ε)
    (hz : ‖z - ((pairMoment S I : ℝ) : ℂ)‖ ≤ V) :
    ‖z - ((twinCount I : ℝ) : ℂ)‖ ≤
      V + 2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) * ε + (X : ℝ) * ε ^ 2 := by
  have hs := sparse_pairMoment_error S I X hε hI hS
  have hc : ‖((pairMoment S I : ℝ) : ℂ) - ((twinCount I : ℝ) : ℂ)‖ ≤
      2 * (((Icc 2 X).filter Nat.Prime).card : ℝ) * ε + (X : ℝ) * ε ^ 2 := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hs
  have ht : ‖z - ((twinCount I : ℝ) : ℂ)‖ ≤
      ‖z - ((pairMoment S I : ℝ) : ℂ)‖ +
        ‖((pairMoment S I : ℝ) : ℂ) - ((twinCount I : ℝ) : ℂ)‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (z - ((pairMoment S I : ℝ) : ℂ))
        (((pairMoment S I : ℝ) : ℂ) - ((twinCount I : ℝ) : ℂ))
  linarith

end RiemannResearch.Analysis.FMZBands
