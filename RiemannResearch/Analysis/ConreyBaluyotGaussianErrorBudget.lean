/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualConreyBaluyotDensity

/-!
# Baluyot's aggregate Gaussian error and the one-log density slope

Source: S. A. C. Baluyot, *On the Zeros of Riemann's Zeta-function*
(University of Rochester, 2017), §3.6, (3.6.2)–(3.6.10),
https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=150 .
The analytic source below is the upper side of (3.6.2), restricted to exactly
the centers and coupled evaluation lines consumed by the actual dyadic transfer.
The finite-cutoff parameter ε and the power loss ν are kept distinct. The
source statement does not assert that they can be chosen independently.
-/

noncomputable section

open Filter Set

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- The three terms in the upper side of Baluyot (3.6.2), before the two
off-diagonal errors are absorbed into the diagonal scale. -/
def BaluyotGaussianErrorUpper (θ ε δ ν η : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ σ : ℝ,
    1 / 2 + 1 / Real.log (T ^ θ) ≤ σ → σ ≤ 1 / 2 + η →
    ∀ u ∈ Icc (T - T ^ (1 - δ) * Real.log T) (2 * T + T ^ (1 - δ) * Real.log T),
      mollifiedGaussianMoment σ (T ^ θ) ε σ (T ^ (1 - δ)) u ≤
        1 + C * ((T ^ θ) ^ (1 - 2 * σ) +
          T ^ (-(1/2 : ℝ) + 7 * δ / 2 + ν) * (T ^ θ) ^ (7/8 : ℝ) +
          T ^ (-(1 : ℝ) + 7 * δ / 2 + ν) * (T ^ θ) ^ (7/4 : ℝ))

/-- At every positive width loss the padded center range is eventually inside
the source range of (3.6.2). All centers are comparable to T and are at least
Δ log T, simultaneously in the growing cutoff and the coupled line. -/
theorem eventually_baluyot_padded_centers {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in Filter.atTop, ∀ u ∈ Icc (T - T ^ (1 - δ) * Real.log T)
      (2 * T + T ^ (1 - δ) * Real.log T),
      T ^ (1 - δ) * Real.log T ≤ u ∧ u ∈ Icc (T / 2) (5 * T / 2) := by
  let q := δ / 2
  have hq : 0 < q := by dsimp [q]; positivity
  filter_upwards [(tendsto_rpow_atTop hq).eventually_ge_atTop (2 / q),
    Filter.eventually_gt_atTop (1 : ℝ)] with T hsize hT
  intro u hu
  have hTp := zero_lt_one.trans hT
  have hlog : Real.log T ≤ T ^ q / q := by
    apply (le_div_iff₀ hq).2
    rw [Real.rpow_def_of_pos hTp]
    linarith only [Real.add_one_le_exp (Real.log T * q)]
  have he : 2 * Real.log T ≤ T ^ δ := calc
    _ ≤ 2 * (T ^ q / q) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (2 / q) * T ^ q := by ring
    _ ≤ T ^ q * T ^ q := mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hTp.le _)
    _ = T ^ δ := by rw [← Real.rpow_add hTp, show q + q = δ by dsimp [q]; ring]
  have hpad : T ^ (1 - δ) * (2 * Real.log T) ≤ T := calc
    _ ≤ T ^ (1 - δ) * T ^ δ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hTp.le _)
    _ = T := by rw [← Real.rpow_add hTp, sub_add_cancel, Real.rpow_one]
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc] at hpad
  exact ⟨by linarith only [hu.1, hpad],
    by linarith only [hu.1, hpad], by linarith only [hu.2, hpad]⟩

/-- At length exponent θ ≤ 4/7, the first off-diagonal exponent already
dominates the second. Absorption at the right edge of the strip is therefore
equivalent to one non-strict linear budget. -/
theorem baluyot_offDiagonal_exponents_iff {θ δ ν η : ℝ} (hθ : θ ≤ 4 / 7) :
    (-(1/2 : ℝ) + 7 * δ / 2 + ν + θ * (7/8) ≤ -(2 * θ) * η ∧
     -1 + 7 * δ / 2 + ν + θ * (7/4) ≤ -(2 * θ) * η) ↔
      7 * δ / 2 + ν + 2 * θ * η ≤ 1 / 2 - 7 * θ / 8 := by
  constructor
  · rintro ⟨h, _⟩
    linarith only [h]
  · intro h
    constructor <;> linarith only [h, hθ]

/-- Exact power savings s₁, s₂ required for the two off-diagonal majorants
to fit the diagonal at σ = 1/2+η. In (3.6.2), B = 7δ/2+ν. The source
estimate is stated for y ≤ T^(8/13). The power comparison itself holds
at every length, so it also quantifies the estimates needed at length T. -/
theorem baluyot_saved_error_powers_iff {T : ℝ} (hT : 1 < T) (θ B η s₁ s₂ : ℝ) :
    (T ^ (-(1 / 2 : ℝ) + B - s₁) * (T ^ θ) ^ (7 / 8 : ℝ) ≤ (T ^ θ) ^ (-2 * η) ∧
      T ^ (-(1 : ℝ) + B - s₂) * (T ^ θ) ^ (7 / 4 : ℝ) ≤ (T ^ θ) ^ (-2 * η)) ↔
      B + 2 * θ * η + 7 * θ / 8 - 1 / 2 ≤ s₁ ∧
      B + 2 * θ * η + 7 * θ / 4 - 1 ≤ s₂ := by
  have hTp := zero_lt_one.trans hT
  have combine (a c : ℝ) : T ^ a * (T ^ θ) ^ c = T ^ (a + θ * c) := by
    rw [← Real.rpow_mul hTp.le, ← Real.rpow_add hTp]
  have hpow (x y : ℝ) : T ^ x ≤ T ^ y ↔ x ≤ y :=
    ⟨fun hh => le_of_not_gt (fun hxy => hh.not_gt (Real.rpow_lt_rpow_of_exponent_lt hT hxy)),
      Real.rpow_le_rpow_of_exponent_le hT.le⟩
  rw [combine, combine, ← Real.rpow_mul hTp.le, hpow, hpow]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

/-- Feasibility of a positive Gaussian width loss and positive power loss
is exactly the strict length range of the aggregate error. -/
theorem baluyot_error_budget_feasible_iff {θ : ℝ} (hθ : 0 < θ) :
    (∃ δ ν : ℝ, 0 < δ ∧ δ < 1 / 3 ∧ 0 < ν ∧
      7 * δ / 2 + ν < 1 / 2 - 7 * θ / 8) ↔ θ < 4 / 7 := by
  constructor
  · rintro ⟨δ, ν, hδ, _, hν, h⟩
    linarith only [hδ, hν, h]
  · intro h
    let m : ℝ := 1 / 2 - 7 * θ / 8
    have hm : 0 < m := by dsimp [m]; linarith only [h]
    have hm' : m < 1 / 2 := by dsimp [m]; linarith only [hθ]
    refine ⟨m / 14, m / 4, by positivity, by linarith only [hm'], by positivity, ?_⟩
    change 7 * (m / 14) / 2 + m / 4 < m
    linarith only [hm]

/-- An explicit bound for the full three-term error before taking any large
height threshold. The factor three applies even at equality in the exponent
budget and for all thresholds up to the specified right edge. -/
theorem baluyot_threeTerm_error_le {T σ θ δ ν η : ℝ}
    (hT1 : 1 ≤ T) (hθ : 0 ≤ θ) (hθ' : θ ≤ 4 / 7) (hσhi : σ ≤ 1 / 2 + η)
    (hbudget : 7 * δ / 2 + ν + 2 * θ * η ≤ 1 / 2 - 7 * θ / 8) :
    (T ^ θ) ^ (1 - 2 * σ) +
      T ^ (-(1/2 : ℝ) + 7 * δ / 2 + ν) * (T ^ θ) ^ (7/8 : ℝ) +
      T ^ (-(1 : ℝ) + 7 * δ / 2 + ν) * (T ^ θ) ^ (7/4 : ℝ) ≤
      3 * T ^ (-(2 * θ) * (σ - 1 / 2)) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have ⟨h₁, h₂⟩ := (baluyot_offDiagonal_exponents_iff hθ').2 hbudget
  have hstrip := mul_le_mul_of_nonneg_left
    (show σ - 1 / 2 ≤ η by linarith only [hσhi]) (show 0 ≤ 2 * θ by positivity)
  let p := -(2 * θ) * (σ - 1 / 2)
  have hp₁ : -(1/2 : ℝ) + 7 * δ / 2 + ν + θ * (7/8) ≤ p := by
    dsimp [p]; linarith only [h₁, hstrip]
  have hp₂ : -(1 : ℝ) + 7 * δ / 2 + ν + θ * (7/4) ≤ p := by
    dsimp [p]; linarith only [h₂, hstrip]
  have diagonal : (T ^ θ) ^ (1 - 2 * σ) = T ^ p := by
    rw [← Real.rpow_mul hT0.le]
    congr 1
    dsimp [p]
    ring
  have off (a c : ℝ) : T ^ a * (T ^ θ) ^ c = T ^ (a + θ * c) := by
    rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
  rw [diagonal, off, off]
  calc
    _ ≤ T ^ p + T ^ p + T ^ p :=
      add_le_add (add_le_add (le_refl _) (Real.rpow_le_rpow_of_exponent_le hT1 hp₁))
        (Real.rpow_le_rpow_of_exponent_le hT1 hp₂)
    _ = _ := by dsimp [p]; ring

/-- On a specified positive strip the two errors can be absorbed even when
the larger exponent equals the diagonal exponent at the upper edge. -/
theorem BaluyotGaussianErrorUpper.gaussian {θ ε δ ν η : ℝ}
    (h : BaluyotGaussianErrorUpper θ ε δ ν η)
    (hθ : 0 < θ) (hθ' : θ ≤ 4 / 7) (hη : 0 < η)
    (hbudget : 7 * δ / 2 + ν + 2 * θ * η ≤ 1 / 2 - 7 * θ / 8) :
    UniformGaussianMollifiedMoment θ ε δ := by
  obtain ⟨C, H, hC, hH, hraw⟩ := h
  refine ⟨η, 3 * C, H, hη, by positivity, hH, ?_⟩
  intro T hT σ hσlo hσhi u hu
  have hT1 : 1 ≤ T := hH.le.trans hT
  apply (hraw T hT σ hσlo hσhi u hu).trans
  calc
    _ ≤ 1 + C * (3 * T ^ (-(2 * θ) * (σ - 1 / 2))) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (baluyot_threeTerm_error_le hT1 hθ.le hθ' hσhi hbudget) hC)
    _ = _ := by ring

/-- Positive exponent slack permits restriction of an arbitrary positive
source strip. The conclusion uses the exact finite mollifier of the source. -/
theorem BaluyotGaussianErrorUpper.dyadic {θ ε δ ν η : ℝ}
    (h : BaluyotGaussianErrorUpper θ ε δ ν η)
    (hθ : 0 < θ) (hθ' : θ ≤ 4 / 7) (hη : 0 < η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hslack : 7 * δ / 2 + ν < 1 / 2 - 7 * θ / 8) :
    UniformDyadicMollifiedMoment θ ε := by
  let m := 1 / 2 - 7 * θ / 8 - (7 * δ / 2 + ν)
  let η' := min η (m / (2 * θ))
  have hm : 0 < m := by dsimp [m]; linarith only [hslack]
  have hden : 0 < 2 * θ := by positivity
  have hpos : 0 < η' := lt_min hη (div_pos hm hden)
  have hsmall : η' ≤ η := min_le_left _ _
  have hbudget : 2 * θ * η' ≤ m := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  have h' : BaluyotGaussianErrorUpper θ ε δ ν η' := by
    obtain ⟨C, H, hC, hH, hraw⟩ := h
    exact ⟨C, H, hC, hH, fun T hT σ hlo hhi => hraw T hT σ hlo
      (hhi.trans (add_le_add (le_refl _) hsmall))⟩
  apply uniformDyadicMollifiedMoment_of_gaussian hθ hδ hδ'
  apply h'.gaussian hθ hθ' hpos
  dsimp [m] at hbudget
  linarith only [hbudget]

/-- The aggregate error at a single admissible length gives a global
multiplicity-weighted one-logarithm count with slope exactly twice that length. -/
theorem uniformSelbergDensity_of_baluyotGaussianError {θ ε δ ν η : ℝ}
    (h : BaluyotGaussianErrorUpper θ ε δ ν η)
    (hθ : 0 < θ) (hθ' : θ ≤ 4 / 7) (hε : 0 ≤ ε) (hη : 0 < η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hslack : 7 * δ / 2 + ν < 1 / 2 - 7 * θ / 8) :
    UniformSelbergDensity (2 * θ) :=
  uniformSelbergDensity_of_dyadicMollifiedMoment_and_ingham hθ (by linarith only [hθ'])
    hε (h.dyadic hθ hθ' hη hδ hδ' hslack) inghamDensityBound

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_baluyotGaussianError' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_baluyotGaussianError

end RiemannResearch.Analysis.ConreyBaluyot
