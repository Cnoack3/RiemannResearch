import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Coupled mollifier moments only on the shrinking Ingham transition strip

With upper block height `T`, the physical moment has length `T / 2` and
mollifier length `(T / 2)^θ`.  The upper moment bound is required only at
displacements between a fixed strike and a multiple of `log (log T)` on
the `log T` scale.  The remaining estimates use unconditional Ingham and
the checked prescribed-line Littlewood inequality.  Baluyot's dissertation,
Theorem 1.2.2 and Section 3.6, gives the moment on a larger fixed strip
for suitable cutoff parameters and fixed `0 < θ < 4 / 7`.
https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320
-/

noncomputable section
open Set Filter
open scoped Topology

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- The height in the transition inequalities is the upper height of the
physical block.  Both ends of the transition window are strict. -/
def TransitionDyadicMollifiedMoment (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
    A < (σ - 1 / 2) * Real.log T →
    (4 / 3 - 2 * θ) * ((σ - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) →
    mollifiedSecondMoment σ ((T / 2) ^ θ) ε σ (T / 2) T ≤
      T / 2 + C * (T / 2) ^ (1 - 2 * θ * (σ - 1 / 2))

/-- All fixed lower cutoffs are admissible.  The upper transition coefficient
is exactly the one in the dyadic log-excess criterion. -/
theorem uniformSelbergDensity_of_transitionDyadicMollifiedMoment
    {θ ε A : ℝ} (hθ : 0 < θ) (hθhi : θ < 2 / 3) (hε : 0 ≤ ε)
    (hm : TransitionDyadicMollifiedMoment θ ε A) :
    UniformSelbergDensity (2 * θ) := by
  obtain ⟨η, B, H₀, hη, _, hB, hH₀, hW⟩ :=
    exists_uniform_dyadic_logExcess_of_prescribed_line_moment hε hθ
  obtain ⟨C, H₁, hC, hH₁, hm⟩ := hm
  have hgap : 0 < 4 / 3 - 2 * θ := by linarith only [hθhi]
  have hlim : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  obtain ⟨H₂, htail⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (show 0 < (4 / 3 - 2 * θ) * η / 2 by positivity))
  let H := max (max H₀ H₁) H₂
  have hH0 : H₀ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hH1 : H₁ ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH2 : H₂ ≤ H := le_max_right _ _
  let A' := max A (2 / θ)
  apply (uniformSelbergDensity_iff_dyadic_transition_logExcess A'
    ((show 0 ≤ 2 / θ by positivity).trans (le_max_right _ _)) (by positivity)
    (by linarith only [hθhi])).2
  refine ⟨C / (4 * Real.pi) + 3 * B, H, by positivity, hH₁.trans_le hH1, ?_⟩
  intro T hT σ hσ hlo hhi
  let S := T / 2
  have hS0 : H₀ ≤ S := by dsimp [S]; linarith only [hT, hH0]
  have hS2 : 2 ≤ S := hH₀.trans hS0
  have hs : 0 < S := by linarith only [hS2]
  have hST : S ≤ T := by dsimp [S] at hS2 ⊢; linarith only [hS2]
  have h2S : 2 * S = T := by dsimp [S]; ring
  have ht := hs.trans_le hST
  have hL : 0 < Real.log T := Real.log_pos (by linarith only [hST, hS2])
  have hLS : 0 < Real.log S := Real.log_pos (by linarith only [hS2])
  have hsmall := htail T (show H₂ ≤ T by linarith only [hH2, hH₁, hH1, hT])
  change Real.log (Real.log T) / Real.log T < (4 / 3 - 2 * θ) * η / 2 at hsmall
  have hsmall' := (div_lt_iff₀ hL).mp hsmall
  have hbound : (σ - 1 / 2) * Real.log T < η * Real.log T := by
    apply (mul_lt_mul_iff_right₀ hgap).mp
    linarith only [hhi, hsmall']
  have hση : σ ≤ 1 / 2 + η := by
    linarith only [(mul_lt_mul_iff_left₀ hL).mp hbound]
  have hlogs : Real.log T ≤ 2 * Real.log S := by
    rw [← h2S, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hS2]
  have hleft : 1 / Real.log (S ^ θ) ≤ (2 / θ) / Real.log T := by
    rw [Real.log_rpow hs]
    apply (div_le_div_iff₀ (mul_pos hθ hLS) hL).2
    calc
      _ = Real.log T := one_mul _
      _ ≤ 2 * Real.log S := hlogs
      _ = _ := by field_simp
  have hlow := (div_lt_iff₀ hL).2 ((le_max_right A (2 / θ)).trans_lt hlo)
  have hσlo : 1 / 2 + 1 / Real.log (S ^ θ) ≤ σ := by linarith only [hleft, hlow]
  let p := 1 - 2 * θ * (σ - 1 / 2)
  have hp : 1 / 3 ≤ p := by
    dsimp [p]
    have h := mul_le_mul_of_nonneg_left
      (show σ - 1 / 2 ≤ 1 / 2 by linarith only [hσ.2]) (show 0 ≤ 2 * θ by positivity)
    linarith only [h, hθhi]
  have hcost : Real.log T ≤ 3 * T ^ p := by
    rw [Real.rpow_def_of_pos ht]
    have h := Real.add_one_le_exp (Real.log T * p)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hp) hL.le]
  have hmoment := hm T (by linarith only [hH1, hT]) σ hσ
    ((le_max_left _ _).trans_lt hlo) hhi
  have hweighted := hW S σ hS0 hσlo hση (C * S ^ p) (by simpa only [h2S] using hmoment)
  rw [h2S] at hweighted
  have hpow : T ^ p = T * Real.exp (-((2 * θ) * Real.log T) * (σ - 1 / 2)) := by
    dsimp [p]
    rw [show 1 - 2 * θ * (σ - 1 / 2) = 1 + (-(2 * θ) * (σ - 1 / 2)) by ring,
      Real.rpow_add ht, Real.rpow_one, Real.rpow_def_of_pos ht]
    congr 2
    ring
  calc
    _ ≤ (C * S ^ p) / (4 * Real.pi) + B * Real.log S := hweighted
    _ ≤ (C * T ^ p) / (4 * Real.pi) + B * (3 * T ^ p) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hST ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hp)) hC)
        (by positivity))
        (mul_le_mul_of_nonneg_left ((Real.log_le_log hs hST).trans hcost) hB)
    _ = _ := by rw [hpow]; ring

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_transitionDyadicMollifiedMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_transitionDyadicMollifiedMoment

end RiemannResearch.Analysis.ConreyBaluyot
