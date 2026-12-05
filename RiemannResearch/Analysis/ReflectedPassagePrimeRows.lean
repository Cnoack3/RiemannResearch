import RiemannResearch.Analysis.ReflectedPassageOrigin
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Four positive-phase row candidates near the top prime

For a fixed positive ordinate γ, compare four rows starting at fractions
exp(−a/γ) of the array, where a = π/2, π, 3π/2, 2π. Both endpoints of
each row have log prime displacement tending to −a/γ relative to the first
omitted prime. This uses the nth-prime asymptotic from the local port of
[PrimeNumberTheoremAnd, Consequences](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/a5154676af9aa3095150ee410cdda80555aa0642/PrimeNumberTheoremAnd/Consequences.lean).
Monotonicity controls every intermediate cell. At least one of the four
target cosines is at least 2/3, leaving a uniform margin above 1/2 for the
chosen row. The threshold in n can depend on γ. No uniformity in the
ordinate is required for detecting one fixed exceptional zero.
-/

noncomputable section
open Filter Asymptotics
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

open ActualInfinitePrimeTorus

private def pval (k : ℕ) : ℝ := ((orderedPrime k : ℕ) : ℝ)

private theorem pval_pos (k : ℕ) : 0 < pval k := by
  unfold pval
  exact_mod_cast (orderedPrime k).property.pos

private theorem pval_mono : Monotone pval := by
  intro k l hkl
  unfold pval
  exact_mod_cast orderedPrime_strictMono.monotone hkl

private theorem log_pval_mono : Monotone (fun k => Real.log (pval k)) := fun k _ h =>
  Real.log_le_log (pval_pos k) (pval_mono h)

private theorem pval_factor :
    Tendsto (fun k : ℕ => pval k / ((k : ℝ) * Real.log k)) atTop (𝓝 1) := by
  have hp : ∀ᶠ k : ℕ in atTop, (k : ℝ) * Real.log k ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
    have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
    exact (mul_pos (zero_lt_one.trans hk') (Real.log_pos hk')).ne'
  exact (isEquivalent_iff_tendsto_one hp).mp
    RiemannResearch.NumberTheory.PrimeNumberTheorem.nth_prime_asymp

/-- Two diverging index sequences with a positive limiting ratio give the same
limiting ratio of the corresponding primes. We state this in logarithmic
coordinates for use in the phase calculation. -/
private theorem log_prime_shift_of_ratio {u v : ℕ → ℕ} {c : ℝ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) (hc : 0 < c)
    (hr : Tendsto (fun n => (u n : ℝ) / (v n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (pval (u n)) - Real.log (pval (v n))) atTop
      (𝓝 (Real.log c)) := by
  have hu' : ∀ᶠ n in atTop, 1 < (u n : ℝ) := by
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    exact_mod_cast hn
  have hv' : ∀ᶠ n in atTop, 1 < (v n : ℝ) := by
    filter_upwards [hv.eventually_gt_atTop 1] with n hn
    exact_mod_cast hn
  have hvlog : Tendsto (fun n => Real.log (v n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hv)
  have hluv : Tendsto (fun n => Real.log (u n : ℝ) / Real.log (v n : ℝ)) atTop (𝓝 1) := by
    have ht := ((hr.log hc.ne').div_atTop hvlog).add_const 1
    simp only [zero_add] at ht
    apply ht.congr'
    filter_upwards [hu', hv'] with n hun hvn
    have hu0 := (zero_lt_one.trans hun).ne'
    have hv0 := (zero_lt_one.trans hvn).ne'
    have hvlog0 := (Real.log_pos hvn).ne'
    rw [Real.log_div hu0 hv0, sub_div, div_self hvlog0, sub_add_cancel]
  have hp : Tendsto (fun n => pval (u n) / pval (v n)) atTop (𝓝 c) := by
    have ht := (((pval_factor.comp hu).div (pval_factor.comp hv) one_ne_zero).mul hr).mul hluv
    simp only [div_one, one_mul, mul_one] at ht
    apply ht.congr'
    filter_upwards [hu', hv'] with n hun hvn
    have hu0 := (zero_lt_one.trans hun).ne'
    have hv0 := (zero_lt_one.trans hvn).ne'
    have hl0 := (Real.log_pos hun).ne'
    have hl1 := (Real.log_pos hvn).ne'
    have hp0 := (pval_pos (v n)).ne'
    change ((pval (u n) / ((u n : ℝ) * Real.log (u n))) /
      (pval (v n) / ((v n : ℝ) * Real.log (v n)))) *
      ((u n : ℝ) / v n) * (Real.log (u n) / Real.log (v n)) = _
    field_simp <;> ring
  apply (hp.log hc.ne').congr'
  filter_upwards with n
  exact Real.log_div (pval_pos _).ne' (pval_pos _).ne'

private theorem multiple_width_diverges {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => f n * (3 * n^3)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hf.eventually_ge_atTop a, eventually_gt_atTop (0 : ℕ)] with n ha hn
  have hw : 0 < 3 * n^3 := by positivity
  calc
    a ≤ f n := ha
    _ = f n * 1 := (mul_one _).symm
    _ ≤ f n * (3 * n^3) := Nat.mul_le_mul_left _ hw

/-- The reference prime is the first omitted prime at zero-based index 3n⁴. -/
theorem reflectedTopLog_tendsto_atTop :
    Tendsto (fun n : ℕ => logCell (n^3) n 0) atTop atTop := by
  have hi : Tendsto (fun n : ℕ => n * (3 * n^3)) atTop atTop :=
    multiple_width_diverges tendsto_id
  have hp : Tendsto (fun n => (orderedPrime (n * (3 * n^3)) : ℕ)) atTop atTop :=
    orderedPrime_strictMono.tendsto_atTop.comp hi
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)

private theorem row_log_shift (c : ℝ) (hc : 0 < c) (b : ℕ) :
    Tendsto (fun n : ℕ => logCell (n^3) (⌊c * (n : ℝ)⌋₊ + b) 0 - logCell (n^3) n 0)
      atTop (𝓝 (Real.log c)) := by
  let j := fun n : ℕ => ⌊c * (n : ℝ)⌋₊ + b
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [(tendsto_nat_floor_mul_atTop c hc).eventually_ge_atTop a] with n hn
    dsimp [j]
    omega
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := (tendsto_nat_floor_mul_div_atTop hc.le).comp hnat
  have hb : Tendsto (fun n : ℕ => (b : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hl : Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (𝓝 c) := by
    simpa only [Function.comp_def, j, Nat.cast_add, add_div, add_zero] using hh.add hb
  have hratio : Tendsto (fun n : ℕ => ((j n * (3 * n^3) : ℕ) : ℝ) /
      ((n * (3 * n^3) : ℕ) : ℝ)) atTop (𝓝 c) := by
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hw : ((3 * n^3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul (j n), Nat.cast_mul n]
    field_simp <;> ring
  exact log_prime_shift_of_ratio (multiple_width_diverges hj)
    (multiple_width_diverges tendsto_id) hc hratio

private theorem logCell_interval (m j r : ℕ) (hr : r < 3 * m) :
    logCell m j 0 ≤ logCell m j r ∧ logCell m j r ≤ logCell m (j+1) 0 := by
  constructor
  · exact log_pval_mono (Nat.le_add_right _ _)
  · apply log_pval_mono
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A row at a fixed candidate fraction covers the target phase up to a
vanishing phase error. Both first and last cells use the same bounds. -/
private theorem angle_row (γ a : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha' : a ≤ 2 * Real.pi) :
    ∀ᶠ n : ℕ in atTop, (2/3 : ℝ) ≤ Real.cos (γ * logCell (n^3) n 0 - a) →
      ∃ j : Fin n, ∀ r < 3 * n^3,
        logCell (n^3) n 0 - (2 * Real.pi + 1) / γ ≤ logCell (n^3) j r ∧
          (1/2 : ℝ) ≤ Real.cos (γ * logCell (n^3) j r) := by
  let c := Real.exp (-a / γ)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hγ)
  have hlim (b : ℕ) : Tendsto (fun n : ℕ =>
      γ * (logCell (n^3) (⌊c * (n : ℝ)⌋₊ + b) 0 - logCell (n^3) n 0)) atTop (𝓝 (-a)) := by
    have h := (row_log_shift c hc b).const_mul γ
    have he : γ * Real.log c = -a := by
      unfold c
      rw [Real.log_exp]
      field_simp
    rwa [he] at h
  have hlo := (hlim 0).eventually (eventually_gt_nhds (show -a - 1/6 < -a by linarith))
  have hhi := (hlim 1).eventually (eventually_lt_nhds (show -a < -a + 1/6 by linarith))
  filter_upwards [hlo, hhi, eventually_gt_atTop (0 : ℕ)] with n hl hh hn htarget
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let j := ⌊c * (n : ℝ)⌋₊
  have hj : j < n := (Nat.floor_lt (mul_nonneg hc.le hn'.le)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc1 hn')
  refine ⟨⟨j, hj⟩, ?_⟩
  intro r hr
  change -a - 1/6 < γ * (logCell (n^3) j 0 - logCell (n^3) n 0) at hl
  change γ * (logCell (n^3) (j+1) 0 - logCell (n^3) n 0) < -a + 1/6 at hh
  rw [mul_sub] at hl hh
  obtain ⟨hl',hh'⟩ := logCell_interval (n^3) j r hr
  have h₁ := mul_le_mul_of_nonneg_left hl' hγ.le
  have h₂ := mul_le_mul_of_nonneg_left hh' hγ.le
  have herr : |γ * logCell (n^3) j r - (γ * logCell (n^3) n 0 - a)| ≤ 1/6 := by
    rw [abs_le]
    constructor <;> linarith only [hl, hh, h₁, h₂]
  have hamp := (Real.abs_cos_sub_cos_le _ _).trans herr
  change logCell (n^3) n 0 - (2 * Real.pi + 1) / γ ≤ logCell (n^3) j r ∧
    (1/2 : ℝ) ≤ Real.cos (γ * logCell (n^3) j r)
  constructor
  · have hb : logCell (n^3) n 0 - logCell (n^3) j r ≤ (2 * Real.pi + 1) / γ := by
      apply (le_div_iff₀ hγ).mpr
      rw [mul_comm, mul_sub]
      linarith only [hl, h₁, ha']
    linarith only [hb]
  · linarith only [(abs_le.mp hamp).1, htarget]

private theorem four_angles (x : ℝ) :
    (2/3 : ℝ) ≤ Real.cos (x - Real.pi / 2) ∨
    (2/3 : ℝ) ≤ Real.cos (x - Real.pi) ∨
    (2/3 : ℝ) ≤ Real.cos (x - (Real.pi / 2 + Real.pi)) ∨
    (2/3 : ℝ) ≤ Real.cos (x - 2 * Real.pi) := by
  rw [show x - (Real.pi / 2 + Real.pi) = (x - Real.pi / 2) - Real.pi by ring]
  simp only [Real.cos_sub_pi, Real.cos_sub_pi_div_two, Real.cos_sub_two_pi]
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hs := mul_pos (show 0 < 2/3 - Real.sin x by linarith)
    (show 0 < 2/3 + Real.sin x by linarith)
  have hc := mul_pos (show 0 < 2/3 - Real.cos x by linarith)
    (show 0 < 2/3 + Real.cos x by linarith)
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Some whole row lies within a bounded log-distance of the top of the
prime array and has cosine at least 1/2 on every cell. -/
theorem reflectedRowVisibility_top (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, ∀ r < 3 * n^3,
      logCell (n^3) n 0 - (2 * Real.pi + 1) / γ ≤ logCell (n^3) j r ∧
        (1/2 : ℝ) ≤ Real.cos (γ * logCell (n^3) j r) := by
  have hp := Real.pi_pos
  filter_upwards [angle_row γ (Real.pi/2) hγ (by linarith) (by linarith),
    angle_row γ Real.pi hγ hp (by linarith),
    angle_row γ (Real.pi/2+Real.pi) hγ (by linarith) (by linarith),
    angle_row γ (2*Real.pi) hγ (by linarith) le_rfl] with n ha hb hc hd
  rcases four_angles (γ * logCell (n^3) n 0) with h | h | h | h
  · exact ha h
  · exact hb h
  · exact hc h
  · exact hd h

theorem reflectedRowVisibility : ReflectedRowVisibility := by
  intro γ hγ L
  filter_upwards [reflectedRowVisibility_top γ hγ,
    reflectedTopLog_tendsto_atTop.eventually_ge_atTop (L + (2 * Real.pi + 1) / γ)] with n hr ht
  obtain ⟨j,hj⟩ := hr
  refine ⟨j, fun r h => ?_⟩
  obtain ⟨h₁,h₂⟩ := hj r h
  exact ⟨by linarith,h₂⟩

/-- Fixed positive ordinates have a reflected endpoint signal on the
power scale determined by their horizontal distance from the line. The
implicit factor is independent of n and explicit in the ordinate and mark. -/
theorem reflectedOrigin_eventual_lower (order : RowOrder) (d γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (|d| * (logCell (n^3) n 0 - (2 * Real.pi + 1) / γ)) / 4 ≤
      reflectedOrigin order n (n^3) d γ := by
  filter_upwards [reflectedRowVisibility_top γ hγ, eventually_gt_atTop (0 : ℕ)] with n h hn
  obtain ⟨j, hj⟩ := h
  exact reflectedOrigin_visible_row order (by positivity) d γ _ j hj

/-- Boundedness on arbitrarily large cumulative zero prefixes for the
single real origin endpoint is equivalent to RH. The row selection follows
from the prime number theorem. No stochastic coupling enters this argument. -/
theorem cofinalReflectedOriginBound_iff_RH (order : RowOrder) :
    CofinalReflectedOriginBound order ↔ RiemannHypothesis :=
  cofinalReflectedOriginBound_iff_RH_of_visibility reflectedRowVisibility order

#print axioms reflectedRowVisibility_top
#print axioms reflectedRowVisibility
#print axioms cofinalReflectedOriginBound_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
